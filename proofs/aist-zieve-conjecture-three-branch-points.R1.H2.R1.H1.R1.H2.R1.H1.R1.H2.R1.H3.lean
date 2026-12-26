import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (card_add card_cons card_eq_one card_replicate coe_add coe_card coe_eq_coe cons_add cons_erase cons_ne_zero cons_swap count_add dvd_gcd eq_replicate erase_comm exists_mem_of_ne_zero gcd_dvd le_sum_of_mem mem_add mem_erase_of_ne mem_map_of_mem mem_of_mem_erase pair_comm replicate_one replicate_zero singleton_add sum_add sum_coe)
open List (append_assoc append_nil cons_append count_append exists_cons_of_ne_nil exists_mem_of_ne_nil filter_append filter_eq_nil_iff filter_eq_self getElem_drop getElem_mem getElem_of_mem getElem_take length_append length_cons length_eq_zero_iff length_replicate map_append map_congr_left map_map mem_append mem_append_left mem_append_right mem_of_mem_drop mem_of_mem_take pairwise_cons pairwise_iff_getElem pairwise_map perm_append_comm perm_middle sum_append take_append_drop)
open Finset (card_bij card_image_of_injective card_product card_univ mem_image mem_product mem_union mem_univ)
open Subgroup (closure_induction subset_closure)

private lemma _aS {α β : Type*} [DecidableEq β]
   (s : Multiset α) (f : α → β) (k : β) :
   (s.map f).count k=(s.filter (fun a => f a=k)).card:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   by_cases h : f a=k
   · simp [h,ih]
   · simp [h,Ne.symm h,ih]

private lemma _aI {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s,g ∣ x) :
   (s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum * g=s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha : g ∣ a:=hdvd a (Multiset.mem_cons_self _ _);have ht:=ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx));refine ⟨?_,?_⟩
   · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
   · simp only [Multiset.map_cons,Multiset.sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]

private lemma _X {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmin⟩
     by_cases ham : a≤ m
     · refine ⟨a,Multiset.mem_cons_self _ _,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans ham (hmin y hyt)
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmin y hyt

private lemma _W {s : Multiset ℕ} (hs : s≠ 0) :
   ∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using Multiset.induction_on with
 | empty => exact absurd rfl hs
 | cons a t ih =>
   by_cases ht : t=0
   · subst ht;exact ⟨a,by simp,fun y hy => by simp at hy;omega⟩
   · rcases ih ht with ⟨m,hm,hmax⟩
     by_cases hma : m≤ a
     · refine ⟨a,Multiset.mem_cons_self _ _,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · exact le_rfl
       · exact le_trans (hmax y hyt) hma
     · refine ⟨m,Multiset.mem_cons_of_mem hm,fun y hy => ?_⟩;rcases Multiset.mem_cons.mp hy with rfl | hyt
       · omega
       · exact hmax y hyt

private lemma _e {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s,m≤ x) :
   s.card * m≤ s.sum:=by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   have ha:=h a (Multiset.mem_cons_self _ _);have ht:=ih (fun x hx => h x (Multiset.mem_cons_of_mem hx));simp only [card_cons,Multiset.sum_cons,Nat.add_mul,one_mul];omega

private lemma _Q {s : Multiset ℕ} (hs : s≠ 0) (hpos : ∀ x ∈ s,0 < x) :
   0 < s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have hg0 : s.gcd=0:=by omega
 have hx0 : x=0:=by
   have:=gcd_dvd hx;rw [hg0] at this;exact zero_dvd_iff.mp this
 exact (hpos x hx).ne' hx0

private lemma _at {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
   (hb2 : 2≤ b.card) (hc2 : 2≤ c.card)
   (hbsum : b.sum=d) (hcsum : c.sum=d) (hle : b.card+c.card - 1≤ d)
   (hxb : ∀ y ∈ b,x≤ y) (hxc : ∀ y ∈ c,x≤ y) :
   x≤ d+2 - (b.card+c.card):=by
 have h1 : b.card * x≤ d:=hbsum ▸ _e hxb;have h2 : c.card * x≤ d:=hcsum ▸ _e hxc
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

private lemma _O {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)

private lemma _bx {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s≠ 0:=by
 rintro rfl;simp at h

private lemma _ch {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
   a ∈ s.erase b:=by
 by_cases hab : a=b
 · subst hab;exact hb
 · exact (mem_erase_of_ne hab).mpr ha

private lemma _C {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g≤ x :=
 Nat.le_of_dvd hx hdvd

private lemma _aq {α : Type*} (a : α) (l : List α) :
   ((a :: l : List α) : Multiset α)=a::ₘ(l : Multiset α):=rfl

private lemma _aa (M : Multiset ℕ) :
   M.sum % 2=(M.filter Odd).card % 2:=by
 induction M using Multiset.induction_on with
 | empty => simp
 | cons a t ih =>
   simp only [Multiset.sum_cons,Multiset.filter_cons]
   by_cases ha : Odd a
   · simp only [ha,ite_true,card_add,Multiset.card_singleton];rcases ha with ⟨k,rfl⟩;omega
   · simp only [ha,ite_false,zero_add]
     have hev : a % 2=0:=by
       rcases Nat.even_or_odd a with ⟨k,hk⟩ | ho
       · omega
       · exact absurd ho ha
     omega

private lemma _b0 {m : Multiset ℕ} {k : ℕ}
   (h : ∀ x ∈ m,x=k) : m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h

private lemma _a7 {m : Multiset ℕ}
   (hpos : ∀ x ∈ m,0 < x) (hle3 : ∀ x ∈ m,x≤ 3) :
   m.card=m.count 1+m.count 2+m.count 3 ∧
   m.sum=m.count 1+2 * m.count 2+3 * m.count 3:=by
 induction m using Multiset.induction_on with
 | empty => simp
 | cons x s ih =>
   have hxpos : 0 < x:=hpos x (Multiset.mem_cons_self _ _);have hxle : x≤ 3:=hle3 x (Multiset.mem_cons_self _ _)
   have ⟨hcard,hsum⟩:=ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
     (fun y hy => hle3 y (Multiset.mem_cons_of_mem hy))
   have hx123 : x=1∨x=2∨x=3:=by omega
   rcases hx123 with rfl | rfl | rfl <;>
     simp <;> omega

private lemma _bN {m : Multiset ℕ}
   (hpos : ∀ x ∈ m,0 < x) (hle2 : ∀ x ∈ m,x≤ 2) :
   m.card=m.count 1+m.count 2 ∧
   m.sum=m.count 1+2 * m.count 2:=by
 have ⟨hc,hs⟩:=_a7 hpos (fun x hx => le_trans (hle2 x hx) (by omega))
 have hc3 : m.count 3=0:=Multiset.count_eq_zero.mpr (fun h => by have:=hle2 3 h;omega)
 omega

private lemma _a2 {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) : L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [length_cons,List.sum_cons]
   have ha:=hpos a (by simp)
   have ht:=ih (fun x hx => hpos x (by simp [hx]))
   omega

private noncomputable def _E {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   Finset α := by
 classical
 exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
 (_E p a).card

private lemma _l {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
   x ∈ _E p a↔p.SameCycle a x:=by
 classical
 simp [_E]

private lemma _cg {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   a ∈ _E p a :=
 _l.mpr (SameCycle.refl p a)

private lemma _bD {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : _E p a=_E p b:=by
 ext x
 simp only [_l];exact ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

private lemma _bd {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (_E p a) (_E p b):=by
 rw [Finset.disjoint_left];intro x ha hb;exact h ((_l.mp ha).trans (_l.mp hb).symm)

private lemma _be {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a=a) : _E p a={a}:=by
 ext x
 simp only [_l,Finset.mem_singleton];exact ⟨fun hx => (hx.eq_of_left h).symm,fun hx => hx ▸ SameCycle.refl p a⟩

private lemma _ap {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : _E p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_l,mem_support_cycleOf_iff];exact ⟨fun hx => ⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩ => hx⟩

private lemma _bC {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   0 < oL p a :=
 Finset.card_pos.mpr ⟨a,_cg p a⟩

private lemma _H {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
   oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have hcyc : (p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2 : 2≤ (p.cycleOf a).support.card:=hcyc.two_le_card_support;rw [← _ap hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_be h]

private lemma _al {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a : α} (h : p a≠ a) : oL p a=(p.cycleOf a).support.card:=by
 simp [oL,_ap h]

private lemma _d {α : Type*} [Fintype α] [DecidableEq α]
   {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a=oL p b:=by
 simp [oL,_bD h]

private lemma _au {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum≤ d:=by
 rw [sum_cycleType];simpa using Finset.card_le_univ p.support

private lemma _x {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x)=x :=
 p.apply_symm_apply x

private lemma _T {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x)=x :=
 p.symm_apply_apply x

private lemma _M {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
   (hk : (p ^ k) a=b) : p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩

private lemma _ae {α : Type*} (p : Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩ => ⟨-k,by simpa [zpow_neg] using hk⟩⟩

private lemma _u {α : Type*} [Fintype α] [DecidableEq α]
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
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_T p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have hnb : p ((p ^ n) u)≠ b:=by
       intro h;have:=congrArg (fun z => p⁻¹ z) h;rw [_T p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne hna hnb
 have hqa : ∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) a=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1 : (p ^ (k+1)) a=a:=by rw [pow_succ',Perm.mul_apply,h,_x p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) a=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
     · intro h;apply hab
       have h1 : (p ^ (k+1)) a=b:=by rw [pow_succ',Perm.mul_apply,h,_x p]
       exact _M h1
   exact _M (by rw [hstep a n hr,hn])
 have hqab : q.SameCycle a b:=by
   have hp : p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1 : q.SameCycle a (p⁻¹ a):=hqa (p⁻¹ a) hp
   have h2 : q (p⁻¹ a)=b:=by
     change swap a b (p (p⁻¹ a))=b;rw [_x p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have hqb : ∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have hex : ∃ n : ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find hex;have hn : (p ^ n) b=y:=Nat.find_spec hex
   have hr : ∀ k < n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply hab
       have h1 : (p ^ (k+1)) b=a:=by rw [pow_succ',Perm.mul_apply,h,_x p]
       exact (_M h1).symm
     · intro h
       have h1 : (p ^ (k+1)) b=b:=by rw [pow_succ',Perm.mul_apply,h,_x p]
       have hlt : n - (k+1) < n:=by omega
       have h2 : (p ^ (n - (k+1))) b=y:=by
         have h3 : (p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by
           rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min hex hlt h2
   exact _M (by rw [hstep b n hr,hn])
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

private lemma _R {α : Type*} [Fintype α] [DecidableEq α]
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
     rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih];exact hfix _ (_M rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [hpow n] at hn;exact _M hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _M (by rw [hpow n,hn])

private lemma _y {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ a))=x;rw [hk,_x p]
 rw [h1]
 have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
   (_u p hab (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b * p).SameCycle a (p⁻¹ x) :=
   ⟨fun h => hpa.trans h,fun h => hpa.symm.trans h⟩
 rw [h2,_u p hab (p⁻¹ x)];simp [sameCycle_symm_apply_right]

private lemma _as {α : Type*} [Fintype α] [DecidableEq α]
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
     refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b * p) ^ k) (p⁻¹ x))=y;rw [hk,_x p]
 rw [h1];have ha' : ¬ p.SameCycle a (p⁻¹ x):=fun h => ha (sameCycle_symm_apply_right.mp h);have hb' : ¬ p.SameCycle b (p⁻¹ x):=fun h => hb (sameCycle_symm_apply_right.mp h);rw [_R p ha' hb']
 exact ⟨fun h => by
     have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
     simpa using this,
   fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma _az {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (swap a b * p) a=oL p a+oL p b:=by
 have horb : _E (swap a b * p) a=_E p a ∪ _E p b:=by
   ext x
   simp only [_l,mem_union];exact _u p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bd hab)]

private lemma _K {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
   oL (p * swap a b) a=oL p a+oL p b:=by
 have horb : _E (p * swap a b) a=_E p a ∪ _E p b:=by
   ext x
   simp only [_l,mem_union];exact _y p hab x
 simp only [oL,horb,Finset.card_union_of_disjoint (_bd hab)]

private lemma _a4 {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (swap a b * p) x=oL p x:=by
 have horb : _E (swap a b * p) x=_E p x:=by
   ext y
   simp only [_l];exact _R p ha hb
 simp [oL,horb]

private lemma _L {α : Type*} [Fintype α] [DecidableEq α]
   (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
   oL (p * swap a b) x=oL p x:=by
 have horb : _E (p * swap a b) x=_E p x:=by
   ext y
   simp only [_l];exact _as p ha hb
 simp [oL,horb]

private def _i {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i => (p i).succ)
 invFun:=Fin.cases 0 (fun i => (p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i => by simp)
 right_inv:=Fin.cases rfl (fun i => by simp)

private lemma _s {m : ℕ} (p : Perm (Fin m)) : _i p 0=0:=rfl

private lemma _m {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   _i p i.succ=(p i).succ:=rfl

private lemma _bY {m : ℕ} : _i (1 : Perm (Fin m))=1:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _bk {m : ℕ} (p q : Perm (Fin m)) : _i (p * q)=_i p * _i q:=by
 ext x;exact Fin.cases rfl (fun _ => rfl) x

private lemma _cp {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
   _i (p ^ k)=(_i p) ^ k:=by
 induction k with
 | zero => exact _bY
 | succ k ih => rw [pow_succ,pow_succ,_bk,ih]

private lemma _h {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
   (_i p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _cp,_m] at hk;exact _M (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _M (by rw [← _cp,_m,hk])

private lemma _a {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   ¬ (_i p).SameCycle i.succ 0:=by
 intro h;have:=h.symm.eq_of_left (_s p);exact Fin.succ_ne_zero i this.symm

private lemma _Z {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
   (_i p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv : (_i p)⁻¹ = _i p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_s]
   · rw [Perm.inv_eq_iff_eq];simp [_m]
 have hpow : ∀ n : ℤ,(_i p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero => simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,Perm.mul_apply,ih,
       _m,zpow_add,zpow_one,Perm.mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,ih,
       hinv,_m,zpow_add,zpow_neg_one,Perm.mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [hpow,hk]

private lemma _v {m : ℕ} (p : Perm (Fin m)) : oL (_i p) 0=1 :=
 (_H (_i p) 0).mpr (_s p)

private lemma _p {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
   oL (_i p) i.succ=oL p i:=by
 have hbij : _E (_i p) i.succ=(_E p i).image Fin.succ:=by
   ext x
   refine Fin.cases ?_ (fun j => ?_) x
   · simp [_l,_a]
   · simp only [_l,mem_image,_h,Fin.succ_inj];exact ⟨fun h => ⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩ => hkj ▸ hk⟩
 simp only [oL,hbij,card_image_of_injective _ (Fin.succ_injective m)]

private lemma _ci {m : ℕ} (p : Perm (Fin m)) :
   (_i p).cycleType=p.cycleType:=by
 let f : Fin m ≃ {x : Fin (m+1) // x≠ 0} :=
   { toFun:=fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
     invFun:=fun x => x.1.pred x.2
     left_inv:=fun i => Fin.pred_succ i
     right_inv:=fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h : _i p=p.extendDomain f:=by
   apply Equiv.ext;intro x
   refine Fin.cases ?_ (fun i => ?_) x
   · rw [_s]
     symm
     exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0 : Fin (m+1))) (by simp)
   · rw [_m]
     symm
     exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]

private lemma _b {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (_i p * swap u.succ (0 : Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t : Perm (Fin (m+1)):=swap u.succ 0;let q : Perm (Fin (m+1)):=_i p * t
 have hq0 : q 0=(p u).succ:=by simp [q,t,_m]
 have hqu : q u.succ=0:=by simp [q,t,_s]
 have hqne : ∀ i : Fin m,i≠ u→ q i.succ=(p i).succ:=by
   intro i hi;have hne : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i),_m]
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
       have hs:=hstep (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_x] at hs;exact ih.trans hs.symm
   have:=hpow k
   rwa [hk] at this

private lemma _j {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
   (swap u.succ (0 : Fin (m+1)) * _i p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have hinv_eq : (swap u.succ (0 : Fin (m+1)) * _i p)⁻¹ = _i p⁻¹ * swap u.succ 0:=by
   rw [mul_inv_rev,swap_inv]
   congr 1
 rw [← _ae,hinv_eq,_b,_ae]

private lemma _aL {d : ℕ} (p q : Perm (Fin d)) :
   fullCycleType (q * p * q⁻¹)=fullCycleType p:=by
 simp [fullCycleType]

private lemma _ac {d : ℕ} (p : Perm (Fin d)) :
   fullCycleType p⁻¹ = fullCycleType p:=by
 simp [fullCycleType]

private lemma _U {d d' : ℕ} (h : d=d') {a b c : Multiset ℕ}
   (hr : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d'),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 subst h;exact hr

private lemma _z {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z=1) :
   Transitive x y z ↔ ∀ i j : Fin d,∃ g ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),g i=j:=by
 have heq : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) =
     Subgroup.closure ({y,z} : Set (Perm (Fin d))):=by
   apply le_antisymm
   · rw [Subgroup.closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · have hx : u=(y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
       rw [hx]
       exact Subgroup.inv_mem _ (Subgroup.mul_mem _
         (subset_closure (by simp)) (subset_closure (by simp)))
     · exact subset_closure (by simp)
     · exact subset_closure (by simp)
   · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl | rfl <;> simp)
 change (∀ i j : Fin d,∃ g ∈ Subgroup.closure ({x,y,z} : Set (Perm (Fin d))),g i=j)↔_;rw [heq]

private lemma _aM {d : ℕ} {a b c : Multiset ℕ}
   (h : ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,hxyz,htr⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_ac,hx],by rw [_ac,hz],
   by rw [_ac,hy],?_,?_⟩
 · have h1 : y * z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
   have h2 : z⁻¹ * y⁻¹ = x:=by
     have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases htr i j with ⟨g,hg,hgj⟩;refine ⟨g,?_,hgj⟩
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [Subgroup.closure_le];intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl | rfl | rfl
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹} : Set (Perm (Fin d)))))
     · simpa using Subgroup.inv_mem _
         (subset_closure (by simp : u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹} : Set (Perm (Fin d)))))
   exact hsub hg

private lemma _a0 {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (swap a b * p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b * p;have hne : a≠ b:=fun h => hab (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p * ca⁻¹ * cb⁻¹
 have hca_inv : ∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_x p]
 have hca_inv_not : ∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hcb_inv : ∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by
   intro x hx;rw [inv_eq_iff_eq];have h1 : p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_x p]
 have hcb_inv_not : ∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by
   intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have hdisj_ab : ca.Disjoint cb:=by
   intro x
   by_cases hx : p.SameCycle a x
   · right;exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
   · left;exact cycleOf_apply_of_not_sameCycle hx
 have hr_a : ∀ x,p.SameCycle a x→ r x=x:=by
   intro x hx;have hnb : ¬ p.SameCycle b x:=fun h => hab (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv_not x hnb,hca_inv x hx,_x p]
 have hr_b : ∀ x,p.SameCycle b x→ r x=x:=by
   intro x hx;have hna : ¬ p.SameCycle a x:=fun h => hab (h.trans hx.symm);have hna' : ¬ p.SameCycle a (p⁻¹ x):=fun h => hna (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [hcb_inv x hx,hca_inv_not (p⁻¹ x) hna',_x p]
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
 have horb_q : _E q a=_E p a ∪ _E p b:=by
   ext x
   simp only [_l,mem_union];exact _u p hab x
 have hqa_ne : q a≠ a:=by
   intro h;have hqab : q.SameCycle a b:=(_u p hab b).mpr (Or.inr (SameCycle.refl p b));exact hne (hqab.eq_of_left h)
 have hqa_cyc : qa.IsCycle:=isCycle_cycleOf q hqa_ne
 have hqa_card : qa.support.card=oL p a+oL p b:=by
   rw [← _ap hqa_ne,horb_q,
     Finset.card_union_of_disjoint (_bd hab)]
   rfl
 have hdisj_qar : qa.Disjoint r:=by
   intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · rcases hx with ha | hb
     · exact Or.inr (hr_a x ha)
     · exact Or.inr (hr_b x hb)
   · left;exact cycleOf_apply_of_not_sameCycle (fun h => hx ((_u p hab x).mp h))
 have hq_eq : q=qa * r:=by
   apply Equiv.ext;intro x
   by_cases hx : p.SameCycle a x∨p.SameCycle b x
   · have hrx : r x=x:=by rcases hx with ha | hb;exact hr_a x ha;exact hr_b x hb
     have hqx : q.SameCycle a x:=(_u p hab x).mpr hx;change q x=qa (r x);rw [hrx,hqx.cycleOf_apply]
   · push Not at hx
     have hrx : r x=p x:=by
       change p (ca⁻¹ (cb⁻¹ x))=p x;rw [hcb_inv_not x hx.2,hca_inv_not x hx.1]
     have hnq : ¬ q.SameCycle a (p x):=fun h => by
       rcases (_u p hab (p x)).mp h with h1 | h2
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
   · have h1 : p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2 : oL p u=1:=(_H p u).mpr hu;simp [hu,h1,h2]
   · have h1 : (p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2 : oL p u=(p.cycleOf u).support.card:=_al hu;simp [hu,h1.cycleType,h2]
 have hua:=hunit a;have hub:=hunit b;have hqle:=_au q;have hple:=_au p
 have hfix_cnt : (if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
     (d - q.cycleType.sum)=d - p.cycleType.sum:=by
   have h1 : q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [hq_ct];simp
   have h2 : p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by
     rw [hp_ct];simp [add_assoc]
   have h3 : ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=hua.2;have h4 : cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=hub.2;omega
 have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
     (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
     Multiset.replicate (d - q.cycleType.sum) 1:=by
   rw [← hfix_cnt,Multiset.replicate_add,Multiset.replicate_add]
   congr 1;congr 1
   · split_ifs <;> simp
   · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
   p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [hrep,hq_ct,hp_ct];have hpair : ({oL p a,oL p b} : Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [hpair,← hua.1,← hub.1];simp only [ca,cb];abel

private lemma _B {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
   (hab : ¬ p.SameCycle a b) :
   fullCycleType (p * swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h : p * swap a b=p * (swap a b * p) * p⁻¹ := by group
 rw [h,_aL];exact _a0 p hab

private lemma _G {m : ℕ} (p : Perm (Fin m)) :
   fullCycleType (_i p)=fullCycleType p+{1}:=by
 have hle:=_au p;simp only [fullCycleType,_ci]
 have hsub : m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [hsub,Multiset.replicate_add,replicate_one,add_assoc]

private lemma _t {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
   m * (fullCycleType p).count m=(Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
 classical
 rcases m with _ | _ | m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_bC p u).ne'
 · change 1 * (fullCycleType p).count 1=(Finset.univ.filter (fun u : Fin d => oL p u=1)).card
   have hct : (fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,Multiset.count_replicate_self]
     have h0 : p.cycleType.count 1=0:=Multiset.count_eq_zero.mpr (fun h => by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,hct,Perm.sum_cycleType]
   have hfilt : Finset.univ.filter (fun u : Fin d => oL p u=1)=Finset.univ \ p.support:=by
     ext u;simp [_H,Perm.mem_support]
   rw [hfilt,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have hct : (fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c => c.support.card=k)).card:=by
     have hne1 : 1≠ k:=by omega
     simp only [fullCycleType,count_add,Multiset.count_replicate,hne1,↓reduceIte,add_zero];rw [Perm.cycleType_def,_aS];rfl
   rw [hct];let S:=p.cycleFactorsFinset.filter (fun c => c.support.card=k)
   have hbi : Finset.univ.filter (fun u : Fin d => oL p u=k)=S.biUnion (fun c => c.support):=by
     ext u
     simp only [Finset.mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have hu_ne : p u≠ u:=fun hfix => by rw [(_H p u).mpr hfix] at ho;omega
       have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
       refine ⟨p.cycleOf u,⟨hcy,?_⟩,?_⟩
       · rw [← _al hu_ne];exact ho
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
       rw [_al hu_ne,hc_eq,hc_card]
   rw [hbi,Finset.card_biUnion]
   · calc k * S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
   · intro c1 hc1 c2 hc2 hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne;exact hd.disjoint_support

private lemma _f {d m : ℕ} {p : Perm (Fin d)}
   (hm : m ∈ fullCycleType p) : ∃ u : Fin d,oL p u=m:=by
 classical
 have hpos : 0 < (fullCycleType p).count m:=Multiset.count_pos.mpr hm
 have hm_pos : 0 < m:=by
   by_contra h0
   have hm0 : m=0:=by omega
   subst hm0;simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hm;rcases hm with h | ⟨_,h⟩
   · have:=p.two_le_of_mem_cycleType h;omega
   · omega
 have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u=m)).card:=by
   rw [← _t];exact Nat.mul_pos hm_pos hpos
 rcases Finset.card_pos.mp hcard with ⟨u,hu⟩;exact ⟨u,(Finset.mem_filter.mp hu).2⟩

private lemma _ab {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
   oL p u ∈ fullCycleType p:=by
 classical
 rw [← Multiset.count_pos];have h1:=_t p (oL p u)
 have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v=oL p u):=by simp
 have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v=oL p u)).card :=
   Finset.card_pos.mpr ⟨u,hmem⟩
 rw [← h1] at hpos;exact Nat.pos_of_mul_pos_left hpos

private lemma _c2 {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_i x * ty;let y':=_i y * t;let z':=_i z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL z' e.succ=oL z e∧(∀ f : Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : _i y * t=ty * _i y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_s,_m]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_s,_m]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_m,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_i x * ty * (_i y * t) * _i z:=rfl
     _=_i x * ty * (ty * _i y) * _i z:=by rw [hty_conj]
     _=_i x * (ty * ty) * _i y * _i z:=by group
     _=_i x * _i y * _i z:=by simp [ty]
     _=_i (x * y * z):=by rw [← _bk,← _bk]
     _=1:=by rw [hxyz,_bY]
 have htr' : Transitive x' y' z':=by
   rw [_z hmul];have htr_yz:=(_z hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0y : y' 0=(y u).succ:=by simp [y',t,_m]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',hz',rfl⟩⟩
     by_cases hau : a=u
     · subst hau
       exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_s,_m]⟩
     · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
       exact ⟨y',hy',by simp [y',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_m]⟩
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
       rw [← h',_T g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz (y u) i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 (y u) with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0y,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_i x).SameCycle (y u).succ 0:=_a x (y u);have hny : ¬ (_i y).SameCycle u.succ 0:=_a y u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_B (_i x) hnx;rw [_G,_p,_v] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_B (_i y) hny;rw [_G,_p,_v] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'=fullCycleType z+{1}:=_G z
 have hy_sc0 : y'.SameCycle u.succ 0 :=
   (_y (_i y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=oL y u+1:=by
   rw [← _d hy_sc0,_K (_i y) hny,_p,_v]
 have hoL_z0 : oL z' 0=1:=_v z;refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hy_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_i y).SameCycle u.succ e.succ:=fun h =>
     hne ((_h y u e).mp h)
   have h2 : ¬ (_i y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _a y e h.symm
   refine ⟨by rw [_L (_i y) h1 h2,_p],fun hsc => ?_⟩
   rcases (_y (_i y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_i y).SameCycle u.succ e.succ:=(_h y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_y (_i y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _d hsc,_K (_i y) hny,_p,_v,
     _d hse]
 · intro e;exact ⟨_p z e,fun f => _h z e f⟩

private lemma _bK {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let ty:=swap (y u).succ (0 : Fin (m+1));let x':=_i x * ty;let y':=_i y;let z':=t * _i z
   x' * y' * z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e : Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e : Fin m,oL y' e.succ=oL y e∧(∀ f : Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have hty_conj : ty * _i y=_i y * t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_s,_m]
   · by_cases hi : i=u
     · subst hi;simp [t,ty,_s,_m]
     · have hne1 : i.succ≠ u.succ:=fun h => hi (Fin.succ_injective _ h);have hne2 : (y i).succ≠ (y u).succ:=fun h => hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_m,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
         swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
 have hmul : x' * y' * z'=1:=by
   calc x' * y' * z'=_i x * (ty * _i y) * (t * _i z):=by simp [x',y',z',mul_assoc]
     _=_i x * (_i y * t) * (t * _i z):=by rw [hty_conj]
     _=_i x * _i y * (t * t) * _i z:=by group
     _=_i x * _i y * _i z:=by simp [t]
     _=_i (x * y * z):=by rw [← _bk,← _bk]
     _=1:=by rw [hxyz,_bY]
 have htr' : Transitive x' y' z':=by
   rw [_z hmul];have htr_yz:=(_z hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : z' 0=u.succ:=by simp [z',t,_s]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',hy',rfl⟩,?_⟩
     by_cases haz : z a=u
     · exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_m,_s,haz]⟩
     · have hne : (z a).succ≠ u.succ:=fun h => haz (Fin.succ_injective _ h)
       exact ⟨z',hz',by simp [z',t,_m,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
       rw [← h',_T g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * z',G.mul_mem hg hz',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hnx : ¬ (_i x).SameCycle (y u).succ 0:=_a x (y u);have hnz : ¬ (_i z).SameCycle u.succ 0:=_a z u
 have hfx : fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by
   have h:=_B (_i x) hnx;rw [_G,_p,_v] at h;have hpair : ({oL x (y u),1} : Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [hpair] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have hfy : fullCycleType y'=fullCycleType y+{1}:=_G y
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_a0 (_i z) hnz;rw [_G,_p,_v] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have hz_sc0 : z'.SameCycle u.succ 0 :=
   (_u (_i z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
 have hoL_y0 : oL y' 0=1:=_v y
 have hoL_z0 : oL z' 0=oL z u+1:=by
   rw [← _d hz_sc0,_az (_i z) hnz,_p,_v]
 refine ⟨hmul,htr',hfx,hfy,hfz,hoL_y0,hoL_z0,hz_sc0,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_i z).SameCycle u.succ e.succ:=fun h =>
     hne ((_h z u e).mp h)
   have h2 : ¬ (_i z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _a z e h.symm
   refine ⟨by rw [_a4 (_i z) h1 h2,_p],fun hsc => ?_⟩
   rcases (_u (_i z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_i z).SameCycle u.succ e.succ:=(_h z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_u (_i z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _d hsc,_az (_i z) hnz,_p,_v,
     _d hse]
 · intro e;exact ⟨_p y e,fun f => _h y e f⟩

private lemma _bw {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z=1)
   (htr : Transitive x y z) (u : Fin m) :
   let t:=swap u.succ (0 : Fin (m+1));let x':=t * _i x * t;let y':=t * _i y;let z':=_i z * t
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
   calc x' * y' * z'=t * _i x * (t * t) * _i y * _i z * t:=by
         simp only [x',y',z',mul_assoc]
     _=t * (_i x * _i y * _i z) * t:=by simp [t,mul_assoc]
     _=t * _i (x * y * z) * t:=by rw [← _bk,← _bk]
     _=1:=by rw [hxyz,_bY,mul_one];simp [t]
 have htr' : Transitive x' y' z':=by
   rw [_z hmul];have htr_yz:=(_z hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (m+1))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have h0u : y' 0=u.succ:=by simp [y',t,_s]
   have hstep : ∀ a : Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases hay : y a=u
       · exact ⟨y' * y',G.mul_mem hy' hy',by simp [y',t,_m,_s,hay]⟩
       · have hne : (y a).succ≠ u.succ:=fun h => hay (Fin.succ_injective _ h)
         exact ⟨y',hy',by simp [y',t,_m,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
     · by_cases hau : a=u
       · subst hau
         exact ⟨z' * z',G.mul_mem hz' hz',by simp [z',t,_s,_m]⟩
       · have hne : a.succ≠ u.succ:=fun h => hau (Fin.succ_injective _ h)
         exact ⟨z',hz',by simp [z',t,swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a),_m]⟩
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
       rw [← h',_T g]
   have hreach0 : ∀ i : Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
     exact ⟨g * y',G.mul_mem hg hy',by simp [h0u,hgg,hgi]⟩
   intro i j
   have h0i : ∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 i
   have h0j : ∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ hreach0 j
   rcases h0i with ⟨gi,hgi,hi⟩;rcases h0j with ⟨gj,hgj,hj⟩
   exact ⟨gj * gi⁻¹,G.mul_mem hgj (G.inv_mem hgi),by simp [← hi,hj]⟩
 have hny : ¬ (_i y).SameCycle u.succ 0:=_a y u;have hnz : ¬ (_i z).SameCycle u.succ 0:=_a z u
 have hfx : fullCycleType x'=fullCycleType x+{1}:=by
   have htinv : t=t⁻¹ := by simp [t]
   rw [show x'=t * _i x * t⁻¹ by rw [← htinv],_aL,_G]
 have hfy : fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by
   have h:=_a0 (_i y) hny;rw [_G,_p,_v] at h;have hpair : ({oL y u,1} : Multiset ℕ)={oL y u}+{1}:=rfl;rw [hpair] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have hfz : fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by
   have h:=_B (_i z) hnz;rw [_G,_p,_v] at h;have hpair : ({oL z u,1} : Multiset ℕ)={oL z u}+{1}:=rfl;rw [hpair] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨hmul,htr',hfx,hfy,hfz,?_,?_,?_,?_⟩
 · intro e hne
   have h1 : ¬ (_i y).SameCycle u.succ e.succ:=fun h =>
     hne ((_h y u e).mp h)
   have h2 : ¬ (_i y).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _a y e h.symm
   refine ⟨by rw [_a4 (_i y) h1 h2,_p],fun hsc => ?_⟩
   rcases (_u (_i y) hny e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_i y).SameCycle u.succ e.succ:=(_h y u e).mpr hse
   have hsc : y'.SameCycle u.succ e.succ :=
     (_u (_i y) hny e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _d hsc,_az (_i y) hny,_p,_v,
     _d hse]
 · intro e hne
   have h1 : ¬ (_i z).SameCycle u.succ e.succ:=fun h =>
     hne ((_h z u e).mp h)
   have h2 : ¬ (_i z).SameCycle (0 : Fin (m+1)) e.succ:=fun h =>
     _a z e h.symm
   refine ⟨by rw [_L (_i z) h1 h2,_p],fun hsc => ?_⟩
   rcases (_y (_i z) hnz e.succ).mp hsc with ha | hb
   · exact h1 ha
   · exact h2 hb
 · intro e hse;have h1 : (_i z).SameCycle u.succ e.succ:=(_h z u e).mpr hse
   have hsc : z'.SameCycle u.succ e.succ :=
     (_y (_i z) hnz e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _d hsc,_K (_i z) hnz,_p,_v,
     _d hse]

private def _k {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma _aF {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
   _k p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by
 simp [_k]

private lemma _aG {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
   _k p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by
 simp [_k]

private lemma _cd {d₁ d₂ : ℕ} :
   _k (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_k]

private lemma _bP {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
   _k (p₁ * q₁) (p₂ * q₂)=_k p₁ p₂ * _k q₁ q₂ := by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_k]

private lemma _cc {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   (_k p₁ p₂)⁻¹ = _k p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bP,mul_inv_cancel,mul_inv_cancel,_cd])).symm

private lemma _b7 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (i : Fin d₁) :
   (_k p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_aF,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _cc,_aF,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _by {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (k : ℤ) (j : Fin d₂) :
   (_k p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero => simp
 | succ n ih =>
   rw [zpow_add,zpow_one,Perm.mul_apply,_aG,ih,zpow_add,zpow_one,Perm.mul_apply]
 | pred n ih =>
   rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,Perm.mul_apply,
     _cc,_aG,ih,zpow_add,zpow_neg_one,Perm.mul_apply]

private lemma _ao {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₁) :
   (_k p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
     p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_b7] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_b7 p₁ p₂ k a⟩

private lemma _b4 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a b : Fin d₂) :
   (_k p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
     p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_by] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_by p₁ p₂ k a⟩

private lemma _A {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
   (a : Fin d₁) (b : Fin d₂) :
   ¬ (_k p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_b7] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this

private lemma _a5 {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
   oL (_k p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h : _E (_k p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
     (_E p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_l,mem_image,_ao];constructor
     · intro hi;exact ⟨i,hi,rfl⟩
     · rintro ⟨j,hj,hjeq⟩
       have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
   | inr j =>
     simp only [_l,mem_image];constructor
     · intro hsc;exact absurd hsc (_A p₁ p₂ a j)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,card_image_of_injective];intro i j hij;exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma _am {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
   oL (_k p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h : _E (_k p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
     (_E p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)):=by
   ext x
   obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl i =>
     simp only [_l,mem_image];constructor
     · intro hsc;exact absurd hsc.symm (_A p₁ p₂ i b)
     · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
   | inr j =>
     simp only [_l,mem_image,_b4];constructor
     · intro hj;exact ⟨j,hj,rfl⟩
     · rintro ⟨k,hk,hkeq⟩
       have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,card_image_of_injective];intro i j hij;exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma _I {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
   fullCycleType (_k p₁ p₂)=fullCycleType p₁ + fullCycleType p₂ := by
 classical
 ext m
 by_cases hm : m=0
 · subst hm
   have h0 : ∀ {d : ℕ} (p : Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
     Multiset.count_eq_zero.mpr (fun hmem => by
       simp only [fullCycleType,mem_add,Multiset.mem_replicate] at hmem;rcases hmem with hct | ⟨_,h1⟩
       · have:=two_le_of_mem_cycleType hct;omega
       · omega)
   rw [count_add,h0,h0,h0]
 · have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [count_add,mul_add,_t,_t,_t]
   have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (_k p₁ p₂) x=m)) =
       (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i=m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
       (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j=m)).image (fun j => finSumFinEquiv (Sum.inr j)):=by
     ext x
     obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
     cases s with
     | inl i =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_a5]
       constructor
       · intro hi;left;exact ⟨i,hi,rfl⟩
       · rintro (⟨k,hk,hkeq⟩ | ⟨k,_,hkeq⟩)
         · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
         · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
     | inr j =>
       simp only [Finset.mem_filter,mem_univ,true_and,mem_union,
         mem_image,_am]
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
     card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
     card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma _aJ {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   (_k x₁ x₂ * swap j₁ j₂) * (_k y₁ y₂ * swap i₁ i₂) * _k z₁ z₂ = 1:=by
 intro i₁ i₂ j₁ j₂
 have hcomm : swap j₁ j₂ * _k y₁ y₂ = _k y₁ y₂ * swap i₁ i₂ := by
   apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
   cases s with
   | inl a =>
     simp only [Perm.mul_apply,_aF]
     by_cases ha : a=u₁
     · subst ha;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂ := swap_apply_left i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂ := swap_apply_left j₁ j₂;rw [h1,h2];exact (_aG y₁ y₂ u₂).symm
     · have hne1 : finSumFinEquiv (Sum.inl a)≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h));have hne2 : finSumFinEquiv (Sum.inl a)≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
       have hne3 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₁ := fun h =>
         ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
       have hne4 : finSumFinEquiv (Sum.inl (y₁ a))≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_aF]
   | inr b =>
     simp only [Perm.mul_apply,_aG]
     by_cases hb : b=u₂
     · subst hb;have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁ := swap_apply_right i₁ i₂;have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁ := swap_apply_right j₁ j₂;rw [h1,h2];exact (_aF y₁ y₂ u₁).symm
     · have hne1 : finSumFinEquiv (Sum.inr b)≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h);have hne2 : finSumFinEquiv (Sum.inr b)≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h));have hne3 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
       have hne4 : finSumFinEquiv (Sum.inr (y₂ b))≠ j₂ := fun h =>
         hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
       rw [swap_apply_of_ne_of_ne hne1 hne2,swap_apply_of_ne_of_ne hne3 hne4,_aG]
 calc (_k x₁ x₂ * swap j₁ j₂) * (_k y₁ y₂ * swap i₁ i₂) * _k z₁ z₂
     = _k x₁ x₂ * (swap j₁ j₂ * _k y₁ y₂) * swap i₁ i₂ * _k z₁ z₂ := by group
   _=_k x₁ x₂ * (_k y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * _k z₁ z₂ := by rw [hcomm]
   _=_k x₁ x₂ * _k y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * _k z₁ z₂ := by group
   _=_k x₁ x₂ * _k y₁ y₂ * _k z₁ z₂ := by rw [swap_mul_self,mul_one]
   _=_k (x₁ * y₁ * z₁) (x₂ * y₂ * z₂):=by rw [_bP,_bP]
   _=1:=by rw [hxyz₁,hxyz₂,_cd]

private lemma _aA {d₁ d₂ : ℕ}
   {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
   (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
   (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
   (u₁ : Fin d₁) (u₂ : Fin d₂) :
   let i₁ := finSumFinEquiv (Sum.inl u₁);let i₂ := finSumFinEquiv (Sum.inr u₂);let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
   Transitive (_k x₁ x₂ * swap j₁ j₂) (_k y₁ y₂ * swap i₁ i₂) (_k z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have hxyz':=_aJ hxyz₁ hxyz₂ u₁ u₂;rw [_z hxyz'];set y':=_k y₁ y₂ * swap i₁ i₂;set z':=_k z₁ z₂;set G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d₁ + d₂))))
 have hy'_mem : y' ∈ G:=subset_closure (by simp)
 have hz'_mem : z' ∈ G:=subset_closure (by simp)
 have hnot : ¬ (_k y₁ y₂).SameCycle i₁ i₂ := _A y₁ y₂ u₁ u₂
 have hstep_y : ∀ a b : Fin (d₁ + d₂),(_k y₁ y₂).SameCycle a b→ ∃ g ∈ G,g a=b:=by
   intro a b hab
   have hsc : y'.SameCycle a b:=by
     by_cases ha1 : (_k y₁ y₂).SameCycle i₁ a
     · have hb1 : (_k y₁ y₂).SameCycle i₁ b:=ha1.trans hab;have h1:=(_y (_k y₁ y₂) hnot a).mpr (Or.inl ha1);have h2:=(_y (_k y₁ y₂) hnot b).mpr (Or.inl hb1);exact h1.symm.trans h2
     · by_cases ha2 : (_k y₁ y₂).SameCycle i₂ a
       · have hb2 : (_k y₁ y₂).SameCycle i₂ b:=ha2.trans hab;have h1:=(_y (_k y₁ y₂) hnot a).mpr (Or.inr ha2);have h2:=(_y (_k y₁ y₂) hnot b).mpr (Or.inr hb2);exact h1.symm.trans h2
       · exact (_as (_k y₁ y₂) ha1 ha2).mpr hab
   rcases hsc with ⟨k,hk⟩;exact ⟨y' ^ k,Subgroup.zpow_mem G hy'_mem k,hk⟩
 have hreach_inl : ∀ a b : Fin d₁,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
   intro a b;have h1:=(_z hxyz₁).mp htr₁ a b;rcases h1 with ⟨g₁,hg₁,rfl⟩
   induction hg₁ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_ao y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_aF z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_x] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hreach_inr : ∀ a b : Fin d₂,
     ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
   intro a b;have h2:=(_z hxyz₂).mp htr₂ a b;rcases h2 with ⟨g₂,hg₂,rfl⟩
   induction hg₂ using closure_induction generalizing a with
   | mem x hx =>
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx;rcases hx with hxy | hxz
     · rw [hxy];exact hstep_y _ _ ((_b4 y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
     · rw [hxz];exact ⟨z',hz'_mem,_aG z₁ z₂ a⟩
   | one => exact ⟨1,Subgroup.one_mem G,rfl⟩
   | mul x₁ x₂ _ _ ih1 ih2 =>
     rcases ih2 a with ⟨g2,hg2,heq2⟩;rcases ih1 (x₂ a) with ⟨g1,hg1,heq1⟩
     exact ⟨g1 * g2,Subgroup.mul_mem G hg1 hg2,by rw [Perm.mul_apply,heq2,heq1];rfl⟩
   | inv x _ ih =>
     rcases ih (x⁻¹ a) with ⟨g,hg,heq⟩;rw [_x] at heq;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr heq.symm⟩
 have hbridge : ∃ g ∈ G,g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)):=by
   refine ⟨y',hy'_mem,?_⟩;change _k y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_aG]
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

private lemma _an {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
   (h2 : oL p u=2) : p (p u)=u∧p u≠ u:=by
 have hne : p u≠ u:=fun hf => by have:=(_H p u).mpr hf;omega
 have hcy : (p.cycleOf u).IsCycle:=Equiv.Perm.isCycle_cycleOf p hne
 have hord : orderOf (p.cycleOf u)=2:=by
   rw [Equiv.Perm.IsCycle.orderOf hcy,← _al hne];exact h2
 have hpow : (p.cycleOf u) ^ 2=1:=by rw [← hord,pow_orderOf_eq_one]
 have hpp : (p ^ 2) u=u:=by
   have:=congrArg (fun q : Perm (Fin d) => q u) hpow;simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
 exact ⟨by simpa [sq] using hpp,hne⟩

private lemma _b1 {d : ℕ} {p : Perm (Fin d)} {u v : Fin d}
   (h2 : oL p u=2) (hsc : p.SameCycle u v) : v=u∨v=p u:=by
 rcases _an h2 with ⟨hpp,_⟩;rcases hsc with ⟨k,rfl⟩
 have hpow : ∀ n : ℕ,(p ^ n) u=u∨(p ^ n) u=p u:=by
   intro n;induction n with
   | zero => exact Or.inl rfl
   | succ n ih =>
     rw [pow_succ',Perm.mul_apply];rcases ih with h | h
     · exact Or.inr (by rw [h])
     · exact Or.inl (by rw [h,hpp])
 have hinv : p⁻¹ u=p u:=by rw [inv_eq_iff_eq];exact hpp.symm
 cases k with
 | ofNat n => simpa using hpow n
 | negSucc n =>
   have hneg : ∀ m : ℕ,(p⁻¹ ^ m) u=u∨(p⁻¹ ^ m) u=p u:=by
     intro m;induction m with
     | zero => exact Or.inl rfl
     | succ m ih =>
       rw [pow_succ',Perm.mul_apply];rcases ih with h | h
       · exact Or.inr (by rw [h,hinv])
       · exact Or.inl (by rw [h,_T])
   simpa [zpow_negSucc,inv_pow] using hneg (n+1)

private def _g (d p q s : ℕ) (bC bP bQ : List ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (fp fq : Fin d) (uC uP uQ : List (Fin d)),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
   fullCycleType z=Multiset.replicate (d / 2) 2 ∧
   2 * (d / 2)=d ∧
   oL x fp=p∧oL x fq=q ∧ ¬ x.SameCycle fp fq ∧
   uC.map (oL y)=bC∧uP.map (oL y)=bP∧uQ.map (oL y)=bQ ∧
   (uC ++ uP ++ uQ).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
   (∀ u ∈ uC,(∃ a,y.SameCycle u a∧x.SameCycle (y a) fp) ∧
              (∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)) ∧
   (∀ u ∈ uP,∃ a,y.SameCycle u a∧x.SameCycle (y a) fp) ∧
   (∀ u ∈ uQ,∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)

private lemma _g.swap_pq {d p q s : ℕ} {bC bP bQ : List ℕ}
   (h : _g d p q s bC bP bQ) : _g d q p s bC bQ bP:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 refine ⟨x,y,z,fq,fp,uC,uQ,uP,hxyz,htr,?_,?_,hfz,hd2,hfq,hfp,
   fun h => hne h.symm,hmC,hmQ,hmP,?_,fun u hu => ⟨(hiC u hu).2,(hiC u hu).1⟩,hiQ,hiP⟩
 · rw [hfx,cons_swap]
 · rw [hfy]
   have hperm : (bC ++ bP ++ bQ).Perm (bC ++ bQ ++ bP):=by
     rw [append_assoc,append_assoc];exact List.Perm.append_left bC perm_append_comm
   exact coe_eq_coe.mpr hperm
 · have hperm : (uC ++ uP ++ uQ).Perm (uC ++ uQ ++ uP):=by
     rw [append_assoc,append_assoc];exact List.Perm.append_left uC perm_append_comm
   exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma _g.perm {d p q s : ℕ} {bC bC' bP bP' bQ bQ' : List ℕ}
   (hC : bC.Perm bC') (hP : bP.Perm bP') (hQ : bQ.Perm bQ')
   (h : _g d p q s bC bP bQ) : _g d p q s bC' bP' bQ':=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 have liftPerm : ∀ {b b' : List ℕ},b.Perm b' →
     ∀ {u : List (Fin d)},u.map (oL y)=b→ ∃ u' : List (Fin d),u.Perm u'∧u'.map (oL y)=b':=by
   intro b b' hp
   induction hp with
   | nil =>
     intro u hm;have hu : u=[]:=List.map_eq_nil_iff.mp hm;subst hu;exact ⟨[],List.Perm.refl _,rfl⟩
   | cons _ _ ih =>
     intro u hm;rcases u with _ | ⟨a,us⟩
     · simp at hm
     simp only [List.map_cons,List.cons.injEq] at hm;rcases ih hm.2 with ⟨us',hus',hms'⟩
     exact ⟨a :: us',hus'.cons a,by simp [hm.1,hms']⟩
   | swap _ _ _ =>
     intro u hm;rcases u with _ | ⟨a,_ | ⟨b,us⟩⟩
     · simp at hm
     · simp at hm
     simp only [List.map_cons,List.cons.injEq] at hm
     exact ⟨b :: a :: us,List.Perm.swap b a us,by simp [hm.1,hm.2.1,hm.2.2]⟩
   | trans _ _ ih1 ih2 =>
     intro u hm;rcases ih1 hm with ⟨u1,hu1,hm1⟩;rcases ih2 hm1 with ⟨u2,hu2,hm2⟩;exact ⟨u2,hu1.trans hu2,hm2⟩
 rcases liftPerm hC hmC with ⟨uC',huC,hmC'⟩;rcases liftPerm hP hmP with ⟨uP',huP,hmP'⟩;rcases liftPerm hQ hmQ with ⟨uQ',huQ,hmQ'⟩;have hperm_u : (uC ++ uP ++ uQ).Perm (uC' ++ uP' ++ uQ'):=(huC.append huP).append huQ;have hperm_b : (bC ++ bP ++ bQ).Perm (bC' ++ bP' ++ bQ'):=(hC.append hP).append hQ
 refine ⟨x,y,z,fp,fq,uC',uP',uQ',hxyz,htr,hfx,?_,hfz,hd2,
   hfp,hfq,hne,hmC',hmP',hmQ',?_,
   fun u hu => hiC u (huC.mem_iff.mpr hu),
   fun u hu => hiP u (huP.mem_iff.mpr hu),
   fun u hu => hiQ u (huQ.mem_iff.mpr hu)⟩
 · rw [hfy];exact coe_eq_coe.mpr hperm_b
 · exact (hperm_u.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma _g.base_one : _g 2 1 1 0 [2] [] []:=by
 have hct : (swap (0 : Fin 2) 1).cycleType={2}:=by
   have hcy : (swap (0 : Fin 2) 1).IsCycle:=Equiv.Perm.isCycle_swap (by decide)
   rw [hcy.cycleType];decide
 refine ⟨1,swap (0 : Fin 2) 1,swap (0 : Fin 2) 1,1,0,[0],[],[],
   by decide,?_,?_,?_,?_,by decide,?_,?_,?_,?_,rfl,rfl,
   by simp,?_,by simp,by simp⟩
 · rw [_z (by decide)]
   intro i j
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 · simp [fullCycleType]
 · simp [fullCycleType,hct]
 · simp [fullCycleType,hct]
 · exact (_H (1 : Perm (Fin 2)) 1).mpr rfl
 · exact (_H (1 : Perm (Fin 2)) 0).mpr rfl
 · rintro ⟨k,hk⟩;simp at hk
 · have ho : oL (swap (0 : Fin 2) 1) 0=2:=by
     have hcy : (swap (0 : Fin 2) 1).IsCycle:=Equiv.Perm.isCycle_swap (by decide)
     rw [_al (by decide),hcy.cycleOf_eq (by decide)];decide
   simp [ho]
 · intro u hu;simp at hu;subst hu
   exact ⟨⟨0,SameCycle.refl _ 0,by simp [SameCycle.refl]⟩,
          ⟨1,⟨1,by decide⟩,by simp [SameCycle.refl]⟩⟩

private lemma _g.subdiv_cycle_core {d r : ℕ} (hr : 1≤ r) (hd : d=2 * r)
   (h : _g d r r 0 (List.replicate r 2) [] []) :
   _g (d+2) (r+1) (r+1) 0 (List.replicate (r+1) 2) [] []:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,_,_⟩
 have huP_nil : uP=[]:=List.map_eq_nil_iff.mp hmP;have huQ_nil : uQ=[]:=List.map_eq_nil_iff.mp hmQ;subst huP_nil;subst huQ_nil
 have huC_ne : uC≠ []:=by intro h0;rw [h0] at hmC;simp at hmC;omega
 rcases exists_cons_of_ne_nil huC_ne with ⟨u0,uC_rest,huC_eq⟩
 have hu0_in : u0 ∈ uC:=by rw [huC_eq];simp
 have hy_u0_2 : oL y u0=2:=by
   have hmem : oL y u0 ∈ List.replicate r 2:=by
     rw [← hmC];exact List.mem_map.mpr ⟨u0,hu0_in,rfl⟩
   exact (List.mem_replicate.mp hmem).2
 rcases (hiC u0 hu0_in).1 with ⟨a1,hya1,hxa1_fp⟩;rcases (hiC u0 hu0_in).2 with ⟨a2,hya2,hxa2_fq⟩
 have hy_a1_2 : oL y a1=2:=by rw [← _d hya1];exact hy_u0_2
 have ha12_sc : y.SameCycle a1 a2:=hya1.symm.trans hya2
 have ha12_ne : a1≠ a2:=by
   intro heq;subst heq;exact hne (hxa1_fp.symm.trans hxa2_fq)
 rcases _an hy_a1_2 with ⟨hyya1,_⟩
 have ha2_eq : a2=y a1:=by
   rcases _b1 hy_a1_2 ha12_sc with h0 | h0
   · exact absurd h0.symm ha12_ne
   · exact h0
 let u : Fin d:=a1
 have hxu_fq : x.SameCycle u fq:=by
   have : y a2=u:=by rw [ha2_eq,hyya1]
   rw [← this];exact hxa2_fq
 have hzu_2 : oL z u=2:=by
   have hm:=_ab z u;rw [hfz,Multiset.mem_replicate] at hm;exact hm.2
 rcases _an hzu_2 with ⟨hzzu,huv_ne⟩;let v : Fin d:=z u
 have hxv_fp : x.SameCycle v fp:=by
   have hxyv : x (y u)=v:=by
     calc x (y u)=x (y (z v)):=by rw [hzzu]
       _=(x * y * z) v:=by simp [Perm.mul_apply]
       _=v:=by rw [hxyz];rfl
   have h1 : x.SameCycle (y u) v:=⟨1,by simpa using hxyv⟩
   exact h1.symm.trans hxa1_fp

 have h01 : (0 : Fin (d+2))≠ 1:=by intro h;have:=congrArg Fin.val h;simp at this
 have h10 : (1 : Fin (d+2))≠ 0:=h01.symm
 have h1_eq : (1 : Fin (d+2))=(0 : Fin (d+1)).succ:=by ext;simp
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ;have hs2_ne0 : ∀ i : Fin d,s2 i≠ 0:=fun i => Fin.succ_ne_zero _
 have hs2_ne1 : ∀ i : Fin d,s2 i≠ 1:=fun i h => by
   rw [h1_eq] at h;exact Fin.succ_ne_zero i (Fin.succ_injective _ h)
 have hs2_inj : Function.Injective s2:=fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h);let t : Perm (Fin (d+2)):=swap (0 : Fin (d+2)) (s2 u);let x0 : Perm (Fin (d+2)):=_i (_i x);let y0 : Perm (Fin (d+2)):=_i (_i y);let z0 : Perm (Fin (d+2)):=_i (_i z);let x' : Perm (Fin (d+2)):=swap (s2 v) 1 * swap (s2 u) 0 * x0;let y' : Perm (Fin (d+2)):=y0 * swap (0 : Fin (d+2)) 1;let z' : Perm (Fin (d+2)):=t * z0 * t * swap (1 : Fin (d+2)) (s2 u);have hx0_0 : x0 0=0:=_s _
 have hx0_1 : x0 1=1:=by rw [h1_eq];simp only [x0,_m,_s]
 have hx0_s : ∀ i : Fin d,x0 (s2 i)=s2 (x i):=fun i => by simp only [x0,s2,_m]
 have hy0_0 : y0 0=0:=_s _
 have hy0_1 : y0 1=1:=by rw [h1_eq];simp only [y0,_m,_s]
 have hy0_s : ∀ i : Fin d,y0 (s2 i)=s2 (y i):=fun i => by simp only [y0,s2,_m]
 have hz0_0 : z0 0=0:=_s _
 have hz0_1 : z0 1=1:=by rw [h1_eq];simp only [z0,_m,_s]
 have hz0_s : ∀ i : Fin d,z0 (s2 i)=s2 (z i):=fun i => by simp only [z0,s2,_m]
 have huv_s : s2 v≠ s2 u:=fun h => huv_ne (hs2_inj h)
 have hyz_inv : ∀ i : Fin d,x (y (z i))=i:=fun i => by
   have:=congrArg (fun p : Perm (Fin d) => p i) hxyz;simpa [Perm.mul_apply] using this
 have hmul : x' * y' * z'=1:=by
   refine Equiv.ext fun w => ?_
   refine Fin.cases ?_ (fun w1 => Fin.cases ?_ (fun i => ?_) w1) w
   · simp only [Perm.mul_apply,Perm.one_apply,x',y',z',t]
     rw [swap_apply_of_ne_of_ne h01 (hs2_ne0 u).symm,
       swap_apply_left,hz0_s,swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s,
       swap_apply_of_ne_of_ne (hs2_ne0 v) (hs2_ne1 v),hy0_s,hx0_s,hyz_inv,
       swap_apply_left,swap_apply_of_ne_of_ne (hs2_ne0 v).symm h01]
   · rw [← h1_eq];simp only [Perm.mul_apply,Perm.one_apply,x',y',z',t]
     rw [swap_apply_left,swap_apply_right,hz0_0,swap_apply_left,
       swap_apply_of_ne_of_ne (hs2_ne0 u) (hs2_ne1 u),hy0_s,hx0_s,
       show x (y u)=v from by rw [← hzzu];exact hyz_inv v,
       swap_apply_of_ne_of_ne huv_s (hs2_ne0 v),swap_apply_left]
   · change (x' * y' * z') (s2 i)=s2 i
     by_cases hiu : i=u
     · subst hiu;simp only [Perm.mul_apply,x',y',z',t]
       rw [swap_apply_right,swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,
         hz0_1,swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,
         swap_apply_right,hy0_0,hx0_0,swap_apply_right,
         swap_apply_of_ne_of_ne huv_s.symm (hs2_ne1 u)]
     · by_cases hiv : i=v
       · subst hiv;simp only [Perm.mul_apply,x',y',z',t]
         rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
           swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s,hz0_s,hzzu,
           swap_apply_right,swap_apply_left,hy0_1,hx0_1,
           swap_apply_of_ne_of_ne (hs2_ne1 u).symm h10,swap_apply_right]
       · have hzi_ne_u : z i≠ u:=fun h => hiv (z.injective (by rw [h];exact hzzu.symm))
         have hzi_ne_v : z i≠ v:=fun h => hiu (z.injective h);simp only [Perm.mul_apply,x',y',z',t]
         rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
           swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
           hz0_s,
           swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h)),
           swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (hs2_ne1 (z i)),
           hy0_s,hx0_s,hyz_inv,
           swap_apply_of_ne_of_ne (fun h => hiu (hs2_inj h)) (hs2_ne0 i),
           swap_apply_of_ne_of_ne (fun h => hiv (hs2_inj h)) (hs2_ne1 i)]
 have htr' : Transitive x' y' z':=by
   rw [_z hmul];have htr_yz:=(_z hxyz).mp htr;let G:=Subgroup.closure ({y',z'} : Set (Perm (Fin (d+2))))
   have hy' : y' ∈ G:=subset_closure (by simp)
   have hz' : z' ∈ G:=subset_closure (by simp)
   have hy01 : y' 0=1:=by simp only [y',Perm.mul_apply,swap_apply_left,hy0_1]
   have hz1u : z' 1=s2 u:=by
     simp only [z',t,Perm.mul_apply,swap_apply_left,swap_apply_right,hz0_0]
   have hz0v : z' 0=s2 v:=by
     simp only [z',t,Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne h01 (hs2_ne0 u).symm,swap_apply_left,hz0_s,
       swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s]
   have hstep : ∀ i : Fin d,
       (∃ g ∈ G,g (s2 i)=s2 (y i))∧(∃ g ∈ G,g (s2 i)=s2 (z i)):=by
     intro i
     refine ⟨⟨y',hy',by
       simp only [y',Perm.mul_apply,swap_apply_of_ne_of_ne (hs2_ne0 i) (hs2_ne1 i),hy0_s]⟩,?_⟩
     by_cases hiu : i=u
     · refine ⟨z' * y'⁻¹ * z',G.mul_mem (G.mul_mem hz' (G.inv_mem hy')) hz',?_⟩
       have hzu' : z' (s2 u)=1:=by
         simp only [z',t,Perm.mul_apply]
         rw [swap_apply_right,swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,hz0_1,
           swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
       have hy10 : y'⁻¹ 1=0:=by rw [inv_eq_iff_eq];exact hy01.symm
       rw [hiu];simp only [Perm.mul_apply,hzu',hy10,hz0v];rfl
     · by_cases hiv : i=v
       · refine ⟨z' * y' * z',G.mul_mem (G.mul_mem hz' hy') hz',?_⟩
         have hzv' : z' (s2 v)=0:=by
           simp only [z',t,Perm.mul_apply]
           rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
             swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s,hz0_s,hzzu,swap_apply_right]
         rw [hiv];simp only [Perm.mul_apply,hzv',hy01,hz1u];exact congrArg s2 hzzu.symm
       · have hzi_ne_u : z i≠ u:=fun h => hiv (z.injective (by rw [h];exact hzzu.symm))
         refine ⟨z',hz',?_⟩;simp only [z',t,Perm.mul_apply]
         rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
           swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
           hz0_s,
           swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h))]
   have hlift : ∀ g0 ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))),
       ∀ i : Fin d,∃ g ∈ G,g (s2 i)=s2 (g0 i):=by
     intro g0 hg0
     induction hg0 using closure_induction with
     | mem s hs => intro i;rcases hs with rfl | rfl;exact (hstep i).1;exact (hstep i).2
     | one => intro i;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro i;rcases ih2 i with ⟨g2,hg2,h2⟩;rcases ih1 (f2 i) with ⟨g1,hg1,h1⟩
       exact ⟨g1 * g2,G.mul_mem hg1 hg2,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro i;rcases ih (f⁻¹ i) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h' : g (s2 (f⁻¹ i))=s2 i:=by simpa using h
       rw [← h',_T g]
   have hreach0 : ∀ w : Fin (d+2),∃ g ∈ G,g 0=w:=by
     intro w
     refine Fin.cases ⟨1,G.one_mem,rfl⟩ (fun w1 => Fin.cases ?_ (fun i => ?_) w1) w
     · rw [← h1_eq];exact ⟨y',hy',hy01⟩
     · rcases htr_yz u i with ⟨g0,hg0,hgi⟩;rcases hlift g0 hg0 u with ⟨g,hg,hgg⟩
       exact ⟨g * z' * y',G.mul_mem (G.mul_mem hg hz') hy',
         by simp only [Perm.mul_apply,hy01,hz1u,hgg,hgi];rfl⟩
   intro a b;rcases hreach0 a with ⟨ga,hga,ha⟩;rcases hreach0 b with ⟨gb,hgb,hb⟩
   exact ⟨gb * ga⁻¹,G.mul_mem hgb (G.inv_mem hga),by simp [← ha,hb]⟩

 have hx0_sc : ∀ i j : Fin d,x0.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=fun i j => by
   simp only [x0,s2,_h]
 have hx0_n0 : ∀ i : Fin d,¬ x0.SameCycle (s2 i) 0:=fun i => _a (_i x) i.succ
 have hx0_n1 : ∀ i : Fin d,¬ x0.SameCycle (s2 i) 1:=fun i h => by
   rw [h1_eq] at h;exact _a x i ((_h (_i x) i.succ 0).mp h)
 have hx0_n01 : ¬ x0.SameCycle 0 1:=fun h => by
   rw [h1_eq] at h;exact _a (_i x) 0 h.symm
 have hx0_oL : ∀ i : Fin d,oL x0 (s2 i)=oL x i:=fun i => by simp only [x0,s2,_p]
 have hx0_oL0 : oL x0 0=1:=_v _
 have hx0_oL1 : oL x0 1=1:=by rw [h1_eq];simp only [x0,_p,_v]
 have hnuv : ¬ x0.SameCycle (s2 u) (s2 v):=fun hc =>
   hne (hxv_fp.symm.trans (((hx0_sc u v).mp hc).symm.trans hxu_fq))
 have hn0v : ¬ x0.SameCycle 0 (s2 v):=fun hc => hx0_n0 v hc.symm;let x1 : Perm (Fin (d+2)):=swap (s2 u) 0 * x0
 have hx1_n1 : ¬ x1.SameCycle (s2 v) 1:=by
   intro hsc;have h:=(_R x0 hnuv hn0v (y:=1)).mp hsc;exact hx0_n1 v h
 have hfx1 : fullCycleType x1+{r}=(r::ₘr::ₘ{1})+{r+1}:=by
   have h:=_a0 x0 (hx0_n0 u)
   have hct0 : fullCycleType x0=fullCycleType x+{1}+{1}:=by
     simp only [x0,_G]
   rw [hct0,hfx,hx0_oL,hx0_oL0,_d hxu_fq,hfq] at h;have hpair : ({r,1} : Multiset ℕ)={r}+{1}:=rfl;rw [hpair] at h
   have h2 : fullCycleType x1+{r}+{1}=((r::ₘr::ₘ{1})+{r+1})+{1}:=by
     simpa [x1,replicate_zero,← singleton_add,add_assoc,add_comm,add_left_comm] using h
   exact add_right_cancel h2
 have hfx' : fullCycleType x'=(r+1)::ₘ(r+1)::ₘMultiset.replicate 0 1:=by
   have hfx1_eq : fullCycleType x1=(r+1)::ₘr::ₘ{1}:=by
     have h1 : fullCycleType x1+{r}=((r+1)::ₘr::ₘ{1})+{r}:=by
       rw [hfx1];simp only [← singleton_add];abel
     exact add_right_cancel h1
   have h:=_a0 x1 hx1_n1
   have hoLv : oL x1 (s2 v)=r:=by
     rw [_a4 x0 hnuv hn0v,hx0_oL,_d hxv_fp,hfp]
   have hoL1 : oL x1 1=1:=by
     rw [_a4 x0 (hx0_n1 u) hx0_n01,hx0_oL1]
   rw [hoLv,hoL1,hfx1_eq] at h;have hpair : ({r,1} : Multiset ℕ)={r}+{1}:=rfl;rw [hpair] at h
   have h2 : fullCycleType (swap (s2 v) 1 * x1)+({r}+{1}) =
       ((r+1)::ₘ(r+1)::ₘMultiset.replicate 0 1)+({r}+{1}):=by
     rw [h];simp only [replicate_zero,← singleton_add,add_zero];abel
   have h3:=add_right_cancel h2;have hx'_eq0 : x'=swap (s2 v) 1 * x1:=mul_assoc _ _ _;rw [hx'_eq0];exact h3
 have hny01 : ¬ y0.SameCycle 0 1:=fun h => by
   rw [h1_eq] at h;exact _a (_i y) 0 h.symm
 have hy0_oL1 : oL y0 1=1:=by rw [h1_eq];simp only [y0,_p,_v]
 have hfy' : fullCycleType y'=((List.replicate (r+1) 2 ++ [] ++ [] : List ℕ) : Multiset ℕ):=by
   have h:=_B y0 hny01
   have hct0 : fullCycleType y0=fullCycleType y+{1}+{1}:=by simp only [y0,_G]
   rw [hct0,hfy,_v,hy0_oL1] at h;have hpair : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hpair] at h
   have h2 : fullCycleType y'+({1}+{1})=(2::ₘ((List.replicate r 2 : List ℕ) : Multiset ℕ))+({1}+{1}):=by
     simpa [y',append_nil,← singleton_add,add_assoc,add_comm,add_left_comm] using h
   have h3:=add_right_cancel h2;simpa [List.replicate_succ,append_nil] using h3
 have hfz' : fullCycleType z'=Multiset.replicate ((d+2) / 2) 2:=by
   let z1 : Perm (Fin (d+2)):=t * z0 * t
   have hct_z1 : fullCycleType z1=fullCycleType z0:=by
     have : z1=t * z0 * t⁻¹ := by simp [z1,t]
     rw [this,_aL]
   have hz1_1 : z1 1=1:=by
     simp only [z1,t,Perm.mul_apply]
     rw [swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,hz0_1,
       swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
   have hz1_su : z1 (s2 u)=s2 u:=by
     simp only [z1,t,Perm.mul_apply,swap_apply_right,hz0_0,swap_apply_left]
   have hnz1 : ¬ z1.SameCycle 1 (s2 u):=by
     rintro ⟨k,hk⟩
     have hfix : (z1 ^ k) 1=1:=by
       have : ∀ n : ℕ,(z1 ^ n) 1=1:=fun n => by
         induction n with | zero => rfl | succ n ih => rw [pow_succ',Perm.mul_apply,ih,hz1_1]
       have hinv1 : z1⁻¹ 1=1:=by rw [inv_eq_iff_eq];exact hz1_1.symm
       have hneg : ∀ n : ℕ,(z1⁻¹ ^ n) 1=1:=fun n => by
         induction n with | zero => rfl | succ n ih => rw [pow_succ',Perm.mul_apply,ih,hinv1]
       cases k with
       | ofNat n => simpa using this n
       | negSucc n => simpa [zpow_negSucc,inv_pow] using hneg (n+1)
     exact hs2_ne1 u (hfix ▸ hk).symm
   have h:=_B z1 hnz1
   rw [hct_z1,show fullCycleType z0=fullCycleType z+{1}+{1} from by simp only [z0,_G],
     hfz,(_H z1 1).mpr hz1_1,(_H z1 (s2 u)).mpr hz1_su] at h
   have hpair : ({1,1} : Multiset ℕ)={1}+{1}:=rfl;rw [hpair] at h
   have h2 : fullCycleType z'+({1}+{1}) =
       (2::ₘMultiset.replicate (d / 2) 2)+({1}+{1}):=by
     simpa [z',← singleton_add,add_assoc,add_comm,add_left_comm] using h
   have h3:=add_right_cancel h2
   have hdiv : (d+2) / 2=d / 2+1:=by omega
   rw [hdiv,Multiset.replicate_succ];exact h3

 have hy'_sc_s : ∀ i j : Fin d,y'.SameCycle (s2 i) (s2 j)↔y.SameCycle i j:=by
   intro i j;have hni0 : ¬ y0.SameCycle 0 (s2 i):=fun h => _a (_i y) i.succ h.symm
   have hni1 : ¬ y0.SameCycle 1 (s2 i):=fun h => by
     rw [h1_eq] at h;exact _a y i ((_h (_i y) 0 i.succ).mp h).symm
   rw [_as y0 hni0 hni1];simp only [y0,s2,_h]
 have hy'_n0_s : ∀ i : Fin d,¬ y'.SameCycle 0 (s2 i):=by
   intro i hsc;rcases (_y y0 hny01 (s2 i)).mp hsc with h0 | h1
   · exact _a (_i y) i.succ h0.symm
   · rw [h1_eq] at h1;exact _a y i ((_h (_i y) 0 i.succ).mp h1).symm
 have hy'_oL_0 : oL y' 0=2:=by
   rw [_K y0 hny01,_v,hy0_oL1]
 have hy'_oL_s : ∀ i : Fin d,oL y' (s2 i)=oL y i:=by
   intro i;have hni0 : ¬ y0.SameCycle 0 (s2 i):=fun h => _a (_i y) i.succ h.symm
   have hni1 : ¬ y0.SameCycle 1 (s2 i):=fun h => by
     rw [h1_eq] at h;exact _a y i ((_h (_i y) 0 i.succ).mp h).symm
   rw [_L y0 hni0 hni1];simp only [y0,s2,_p]
 have hx1_ni1 : ∀ i : Fin d,¬ x1.SameCycle 1 (s2 i):=by
   intro i hc;exact hx0_n1 i ((_R x0 (hx0_n1 u) hx0_n01 (y:=s2 i)).mp hc).symm
 have hx'_eq : x'=swap (s2 v) 1 * x1:=mul_assoc _ _ _
 have hx'_sc_s : ∀ i j : Fin d,x'.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=by
   intro i j
   have h1 : x1.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=by
     simp only [x1,x0,s2,_j,_h]
   have h2 : x'.SameCycle (s2 i) (s2 j)↔x1.SameCycle (s2 i) (s2 j):=by
     rw [hx'_eq]
     by_cases hsc : x1.SameCycle (s2 v) (s2 i)
     · rw [show (swap (s2 v) 1 * x1).SameCycle (s2 i) (s2 j) ↔
           (swap (s2 v) 1 * x1).SameCycle (s2 v) (s2 j) from
         ⟨fun h => ((_u x1 hx1_n1 (s2 i)).mpr (Or.inl hsc)).trans h,
          fun h => ((_u x1 hx1_n1 (s2 i)).mpr (Or.inl hsc)).symm.trans h⟩,
         _u x1 hx1_n1 (s2 j)]
       constructor
       · rintro (hj | hj)
         · exact hsc.symm.trans hj
         · exact absurd hj (hx1_ni1 j)
       · intro hij;exact Or.inl (hsc.trans hij)
     · exact _R x1 hsc (hx1_ni1 i) (y:=s2 j)
   exact h2.trans h1
 have hx'_fp : oL x' (s2 fp)=r+1:=by
   have hsc : x'.SameCycle (s2 v) (s2 fp):=(hx'_sc_s v fp).mpr hxv_fp;rw [← _d hsc,hx'_eq,_az x1 hx1_n1]
   have hoLv : oL x1 (s2 v)=r:=by
     rw [_a4 x0 hnuv hn0v,hx0_oL,_d hxv_fp,hfp]
   have hoL1 : oL x1 1=1:=by
     rw [_a4 x0 (hx0_n1 u) hx0_n01,hx0_oL1]
   omega
 have hx'_fq : oL x' (s2 fq)=r+1:=by
   have hsc1 : x1.SameCycle (s2 u) (s2 fq):=by
     simp only [x1,x0,s2,_j,_h];exact hxu_fq
   have hne_vq : ¬ x1.SameCycle (s2 v) (s2 fq):=by
     intro hc
     have : x.SameCycle v fq:=by
       simpa [x1,x0,s2,_j,_h] using hc
     exact hne (hxv_fp.symm.trans this)
   rw [hx'_eq,_a4 x1 hne_vq (hx1_ni1 fq),← _d hsc1,
     _az x0 (hx0_n0 u),hx0_oL,hx0_oL0,_d hxu_fq,hfq]
 have hx'_1_fp : x'.SameCycle 1 (s2 fp):=by
   have h1 : x'.SameCycle (s2 v) 1:=(_u x1 hx1_n1 1).mpr (Or.inr (SameCycle.refl _ 1));exact h1.symm.trans ((hx'_sc_s v fp).mpr hxv_fp)
 have hx'_0_fq : x'.SameCycle 0 (s2 fq):=by
   have h0u : x1.SameCycle (s2 u) 0:=(_u x0 (hx0_n0 u) 0).mpr (Or.inr (SameCycle.refl _ 0))
   have h0q : x1.SameCycle 0 (s2 fq):=h0u.symm.trans (by
     simp only [x1,x0,s2,_j,_h];exact hxu_fq)
   have hne_v0 : ¬ x1.SameCycle (s2 v) 0:=fun hc => by
     have : x1.SameCycle (s2 v) (s2 u):=hc.trans h0u.symm
     have : x.SameCycle v u:=by simpa [x1,x0,s2,_j,_h] using this
     exact hne (hxv_fp.symm.trans (this.trans hxu_fq))
   have hne_10 : ¬ x1.SameCycle 1 0:=fun hc =>
     hx1_ni1 u (hc.trans h0u.symm)
   exact (_R x1 hne_v0 hne_10 (y:=s2 fq)).mpr h0q
 refine ⟨x',y',z',s2 fp,s2 fq,0 :: uC.map s2,[],[],
   hmul,htr',hfx',hfy',hfz',by omega,hx'_fp,hx'_fq,
   fun hc => hne ((hx'_sc_s fp fq).mp hc),?_,rfl,rfl,?_,?_,by simp,by simp⟩
 · simp only [List.map_cons,map_map,hy'_oL_0,List.replicate_succ]
   congr 1
   simpa [Function.comp_def,hy'_oL_s] using hmC
 · simp only [append_nil,pairwise_cons,List.mem_map,forall_exists_index,and_imp,
     forall_apply_eq_imp_iff₂]
   refine ⟨fun i _ => hy'_n0_s i,?_⟩;rw [pairwise_map];simp only [append_nil] at hpw;exact hpw.imp (fun {a b} hab hsc => hab ((hy'_sc_s a b).mp hsc))
 · intro w hw;rcases List.mem_cons.mp hw with rfl | hw'
   · refine ⟨⟨0,SameCycle.refl _ 0,by simpa [y',hy0_1] using hx'_1_fp⟩,
             ⟨1,⟨1,by simp only [zpow_one,y',Perm.mul_apply,swap_apply_left,hy0_1]⟩,
              by simpa [y',hy0_0] using hx'_0_fq⟩⟩
   · rcases List.mem_map.mp hw' with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨a,hya,hxa⟩;rcases (hiC i hi).2 with ⟨b,hyb,hxb⟩
     have hy'_s : ∀ k : Fin d,y' (s2 k)=s2 (y k):=fun k => by
       simp only [y',Perm.mul_apply,swap_apply_of_ne_of_ne (hs2_ne0 k) (hs2_ne1 k),hy0_s]
     exact ⟨⟨s2 a,(hy'_sc_s i a).mpr hya,by rw [hy'_s];exact (hx'_sc_s (y a) fp).mpr hxa⟩,
            ⟨s2 b,(hy'_sc_s i b).mpr hyb,by rw [hy'_s];exact (hx'_sc_s (y b) fq).mpr hxb⟩⟩

private lemma _g.subdiv_cycle {r : ℕ} (hr : 1≤ r)
   (h : _g (2 * r) r r 0 (List.replicate r 2) [] []) :
   _g (2 * (r+1)) (r+1) (r+1) 0 (List.replicate (r+1) 2) [] [] :=
 _g.subdiv_cycle_core hr rfl h

private lemma _cr (r : ℕ) (hr : 1≤ r) :
   _g (2 * r) r r 0 (List.replicate r 2) [] []:=by
 induction r with
 | zero => omega
 | succ r ih =>
   cases r with
   | zero => exact _g.base_one
   | succ r' => exact _g.subdiv_cycle (by omega) (ih (by omega))

private lemma _bq {d p q s : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
   (hxyz : x * y * z=1) (htr : Transitive x y z)
   (hfx : fullCycleType x=p::ₘq::ₘMultiset.replicate s 1)
   (hfz : fullCycleType z=Multiset.replicate (d / 2) 2)
   (hfp : oL x fp=p) (hfq : oL x fq=q) (hne : ¬ x.SameCycle fp fq)
   (hxa : x.SameCycle (y a) fp) :
   ∃ (x2 y2 z2 : Perm (Fin (d+2))),
     x2 * y2 * z2=1∧Transitive x2 y2 z2 ∧
     fullCycleType x2=(p+1)::ₘq::ₘMultiset.replicate (s+1) 1 ∧
     fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+2} ∧
     fullCycleType z2=Multiset.replicate ((d+2) / 2) 2 ∧
     oL x2 fp.succ.succ=p+1∧oL x2 fq.succ.succ=q ∧
     ¬ x2.SameCycle fp.succ.succ fq.succ.succ ∧
     (∀ e : Fin d,oL y2 e.succ.succ=if y.SameCycle a e then oL y e+2 else oL y e) ∧
     (∀ e1 e2 : Fin d,y2.SameCycle e1.succ.succ e2.succ.succ↔y.SameCycle e1 e2) ∧
     (∀ e : Fin d,x.SameCycle (y e) fp→ x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
     (∀ e : Fin d,x.SameCycle (y e) fq→ x2.SameCycle (y2 e.succ.succ) fq.succ.succ):=by
 rcases _c2 hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy1_0,hz1_0,hy1_a0,
   hy1_other,hy1_same,_⟩
 let x1:=_i x * swap (y a).succ (0 : Fin (d+1));let y1:=_i y * swap a.succ (0 : Fin (d+1));let z1:=_i z
 have hx1_sc : ∀ i j : Fin d,x1.SameCycle i.succ j.succ↔x.SameCycle i j :=
   fun i j => _b x (y a) i j
 have hx1_0_fp : x1.SameCycle 0 fp.succ:=by
   have h1 : x1.SameCycle (y a).succ 0 :=
     (_y (_i x) (_a x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
 have hx1_fp : oL x1 fp.succ=p+1:=by
   have hsc : x1.SameCycle (y a).succ fp.succ:=(hx1_sc (y a) fp).mpr hxa
   rw [← _d hsc,_K (_i x) (_a x (y a)),
     _p,_v,_d hxa,hfp]
 have hx1_fq : oL x1 fq.succ=q:=by
   have hnq : ¬ (_i x).SameCycle (y a).succ fq.succ:=fun hc =>
     hne (hxa.symm.trans ((_h x (y a) fq).mp hc))
   rw [_L (_i x) hnq (fun hc => _a x fq hc.symm),
     _p,hfq]
 have hfx1' : fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [_d hxa,hfp,hfx] at h1
   have h2 : fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2

 rcases _bw hxyz1 htr1 (0 : Fin (d+1)) with ⟨hxyz2,htr2,hfx2,hfy2,hfz2,
   hy2_nsc,hy2_sc,_,_⟩
 let t2 : Perm (Fin (d+2)):=swap (0 : Fin (d+1)).succ (0 : Fin (d+2));let x2:=t2 * _i x1 * t2;let y2:=t2 * _i y1;let z2:=_i z1 * t2
 have ht2_s : ∀ i : Fin d,t2 i.succ.succ=i.succ.succ:=fun i =>
   swap_apply_of_ne_of_ne (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
 have hx2_conj : ∀ u v : Fin (d+2),x2.SameCycle (t2 u) (t2 v)↔(_i x1).SameCycle u v:=by
   intro u v
   have : x2=t2 * _i x1 * t2⁻¹ := by simp [x2,t2]
   rw [this];constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     rw [conj_zpow] at hk;have:=congrArg (fun w => t2⁻¹ w) hk;simpa [Perm.mul_apply] using this
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     rw [conj_zpow];simp [Perm.mul_apply,hk]
 have hx2_sc_s : ∀ i j : Fin d,x2.SameCycle i.succ.succ j.succ.succ↔x.SameCycle i j:=by
   intro i j;rw [← ht2_s i,← ht2_s j,hx2_conj,_h,hx1_sc]
 have hx2_oL_s : ∀ i : Fin d,oL x2 i.succ.succ=oL x1 i.succ:=by
   intro i
   have hcard : (_E x2 i.succ.succ).card=(_E (_i x1) i.succ.succ).card:=by
     refine card_bij (fun w _ => t2 w) (fun w hw => ?_) (fun _ _ _ _ h => t2.injective h)
       (fun w hw => ⟨t2 w,?_,by simp [t2]⟩)
     · rw [_l] at hw ⊢;rw [← ht2_s i] at hw;exact (hx2_conj _ _).mp (by simpa [t2] using hw)
     · rw [_l] at hw ⊢;rw [← ht2_s i];exact (hx2_conj _ _).mpr hw
   change (_E x2 i.succ.succ).card=oL x1 i.succ;rw [hcard];exact _p x1 i.succ
 have hfx2' : fullCycleType x2=(p+1)::ₘq::ₘMultiset.replicate (s+1) 1:=by
   rw [hfx2,hfx1',Multiset.replicate_succ];simp only [← singleton_add];abel
 have hfy2' : fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+2}:=by
   have h2:=hfy2;rw [hy1_0] at h2
   have h3 : (fullCycleType y2+{oL y a})+{oL y a+1} =
       (fullCycleType y+{oL y a+2})+{oL y a+1}:=by
     calc (fullCycleType y2+{oL y a})+{oL y a+1}
         = (fullCycleType y2+{oL y a+1})+{oL y a}:=by abel
       _=(fullCycleType y1+{oL y a+2})+{oL y a}:=by rw [h2]
       _=(fullCycleType y1+{oL y a})+{oL y a+2}:=by abel
       _=(fullCycleType y+{oL y a+1})+{oL y a+2}:=by rw [hfy1]
       _=(fullCycleType y+{oL y a+2})+{oL y a+1}:=by abel
   exact add_right_cancel h3
 have hfz2' : fullCycleType z2=Multiset.replicate ((d+2) / 2) 2:=by
   have h2:=hfz2;rw [hz1_0,hfz1,hfz] at h2
   have h3 : fullCycleType z2+{1}=(2::ₘMultiset.replicate (d / 2) 2)+{1}:=by
     rw [h2];simp only [← singleton_add];abel
   have h4:=add_right_cancel h3
   have hdiv : (d+2) / 2=d / 2+1:=by omega
   rw [hdiv,Multiset.replicate_succ];exact h4
 refine ⟨x2,y2,z2,hxyz2,htr2,hfx2',hfy2',hfz2',
   by rw [hx2_oL_s,hx1_fp],by rw [hx2_oL_s,hx1_fq],
   fun hc => hne ((hx2_sc_s fp fq).mp hc),?_,?_,?_,?_⟩
 · intro e
   by_cases hsc : y.SameCycle a e
   · simp only [hsc,↓reduceIte];have h1 : oL y1 e.succ=oL y e+1:=(hy1_same e hsc).1;have hsc1 : y1.SameCycle 0 e.succ:=hy1_a0.symm.trans (hy1_same e hsc).2;have h2 : oL y2 e.succ.succ=oL y1 e.succ+1:=(hy2_sc e.succ hsc1).1;omega
   · simp only [hsc,↓reduceIte];have h1 : oL y1 e.succ=oL y e:=(hy1_other e hsc).1;have hnsc1 : ¬ y1.SameCycle 0 e.succ:=fun hc => (hy1_other e hsc).2 (hy1_a0.trans hc);have h2 : oL y2 e.succ.succ=oL y1 e.succ:=(hy2_nsc e.succ hnsc1).1;omega
 · intro e1 e2;simp only [y2,t2,_j,y1,_b]
 · intro e hxe
   by_cases hea : e=a
   · subst hea
     have hy2e : y2 e.succ.succ=0:=by
       simp only [y2,t2,y1,Perm.mul_apply,swap_apply_left,_s,_m]
     rw [hy2e,← show t2 (0 : Fin (d+1)).succ=0 from swap_apply_left _ _,← ht2_s fp,
       hx2_conj,_h]
     exact hx1_0_fp
   · have hy1e : y1 e.succ=(y e).succ:=by
       simp [y1,_m,swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
     have hy2e : y2 e.succ.succ=(y e).succ.succ:=by
       simp [y2,_m,hy1e,ht2_s]
     rw [hy2e];exact (hx2_sc_s (y e) fp).mpr hxe
 · intro e hxe;have hea : e≠ a:=fun h => hne (hxa.symm.trans (h ▸ hxe))
   have hy1e : y1 e.succ=(y e).succ:=by
     simp [y1,_m,swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
   have hy2e : y2 e.succ.succ=(y e).succ.succ:=by
     simp [y2,_m,hy1e,ht2_s]
   rw [hy2e];exact (hx2_sc_s (y e) fq).mpr hxe

private lemma _ba {d p q s : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
   (hxyz : x * y * z=1) (htr : Transitive x y z)
   (hfx : fullCycleType x=p::ₘq::ₘMultiset.replicate s 1)
   (hfz : fullCycleType z=Multiset.replicate (d / 2) 2)
   (hfp : oL x fp=p) (hfq : oL x fq=q) (hne : ¬ x.SameCycle fp fq)
   (hxa : x.SameCycle (y a) fp) :
   ∃ (x2 y2 z2 : Perm (Fin (d+2))),
     x2 * y2 * z2=1∧Transitive x2 y2 z2 ∧
     fullCycleType x2=(p+2)::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+1}+{1} ∧
     fullCycleType z2=Multiset.replicate ((d+2) / 2) 2 ∧
     oL x2 fp.succ.succ=p+2∧oL x2 fq.succ.succ=q ∧
     ¬ x2.SameCycle fp.succ.succ fq.succ.succ ∧
     oL y2 0=1∧x2.SameCycle (y2 0) fp.succ.succ ∧
     (∀ e : Fin d,¬ y2.SameCycle 0 e.succ.succ) ∧
     (∀ e : Fin d,oL y2 e.succ.succ=if y.SameCycle a e then oL y e+1 else oL y e) ∧
     (∀ e1 e2 : Fin d,y2.SameCycle e1.succ.succ e2.succ.succ↔y.SameCycle e1 e2) ∧
     (∀ e : Fin d,x.SameCycle (y e) fp→ x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
     (∀ e : Fin d,x.SameCycle (y e) fq→ x2.SameCycle (y2 e.succ.succ) fq.succ.succ):=by
 rcases _c2 hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,hz1_0,_,
   hy1_other,hy1_same,_⟩
 let x1:=_i x * swap (y a).succ (0 : Fin (d+1));let y1:=_i y * swap a.succ (0 : Fin (d+1));let z1:=_i z
 have hx1_sc : ∀ i j : Fin d,x1.SameCycle i.succ j.succ↔x.SameCycle i j :=
   fun i j => _b x (y a) i j
 have hx1_0_fp : x1.SameCycle 0 fp.succ:=by
   have h1 : x1.SameCycle (y a).succ 0 :=
     (_y (_i x) (_a x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
 have hx1_fp : oL x1 fp.succ=p+1:=by
   have hsc : x1.SameCycle (y a).succ fp.succ:=(hx1_sc (y a) fp).mpr hxa
   rw [← _d hsc,_K (_i x) (_a x (y a)),
     _p,_v,_d hxa,hfp]
 have hx1_fq : oL x1 fq.succ=q:=by
   have hnq : ¬ (_i x).SameCycle (y a).succ fq.succ:=fun hc =>
     hne (hxa.symm.trans ((_h x (y a) fq).mp hc))
   rw [_L (_i x) hnq (fun hc => _a x fq hc.symm),
     _p,hfq]
 have hfx1' : fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [_d hxa,hfp,hfx] at h1
   have h2 : fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hy1_0_val : y1 0=(y a).succ:=by simp [y1,_m]
 have hx1_y10 : x1.SameCycle (y1 0) fp.succ:=by rw [hy1_0_val];exact (hx1_sc (y a) fp).mpr hxa

 rcases _bK hxyz1 htr1 (0 : Fin (d+1)) with ⟨hxyz2,htr2,hfx2,hfy2,hfz2,hy2_0,_,_,_,_,hy2_pres⟩;let x2:=_i x1 * swap (y1 0).succ (0 : Fin (d+2));let y2:=_i y1;let z2:=swap (0 : Fin (d+1)).succ (0 : Fin (d+2)) * _i z1
 have hx2_sc : ∀ i j : Fin (d+1),x2.SameCycle i.succ j.succ↔x1.SameCycle i j :=
   fun i j => _b x1 (y1 0) i j
 have hx2_0_fp : x2.SameCycle 0 fp.succ.succ:=by
   have h1 : x2.SameCycle (y1 0).succ 0 :=
     (_y (_i x1) (_a x1 (y1 0)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((hx2_sc (y1 0) fp.succ).mpr hx1_y10)
 have hx2_fp : oL x2 fp.succ.succ=p+2:=by
   have hsc : x2.SameCycle (y1 0).succ fp.succ.succ:=(hx2_sc (y1 0) fp.succ).mpr hx1_y10
   rw [← _d hsc,_K (_i x1) (_a x1 (y1 0)),
     _p,_v,_d hx1_y10,hx1_fp]
 have hx2_fq : oL x2 fq.succ.succ=q:=by
   have hnq : ¬ (_i x1).SameCycle (y1 0).succ fq.succ.succ:=fun hc =>
     hne ((hx1_sc fp fq).mp (hx1_y10.symm.trans ((_h x1 (y1 0) fq.succ).mp hc)))
   rw [_L (_i x1) hnq (fun hc => _a x1 fq.succ hc.symm),
     _p,hx1_fq]
 have hfx2' : fullCycleType x2=(p+2)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx2;rw [_d hx1_y10,hx1_fp,hfx1'] at h1
   have h2 : fullCycleType x2+{p+1}=((p+2)::ₘq::ₘMultiset.replicate s 1)+{p+1}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy2' : fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+1}+{1}:=by
   rw [hfy2,add_right_comm,hfy1]
 have hfz2' : fullCycleType z2=Multiset.replicate ((d+2) / 2) 2:=by
   have h1:=hfz2;rw [hz1_0,hfz1,hfz] at h1
   have h2 : fullCycleType z2+{1}=(2::ₘMultiset.replicate (d / 2) 2)+{1}:=by
     rw [h1];simp only [← singleton_add];abel
   have h3:=add_right_cancel h2
   have hdiv : (d+2) / 2=d / 2+1:=by omega
   rw [hdiv,Multiset.replicate_succ];exact h3
 refine ⟨x2,y2,z2,hxyz2,htr2,hfx2',hfy2',hfz2',hx2_fp,hx2_fq,
   fun hc => hne ((hx1_sc fp fq).mp ((hx2_sc fp.succ fq.succ).mp hc)),
   hy2_0,by simpa [y2,_s] using hx2_0_fp,
   fun e hc => _a y1 e.succ hc.symm,?_,?_,?_,?_⟩
 · intro e;rw [(hy2_pres e.succ).1]
   by_cases hsc : y.SameCycle a e
   · simp only [hsc,↓reduceIte];exact (hy1_same e hsc).1
   · simp only [hsc,↓reduceIte];exact (hy1_other e hsc).1
 · intro e1 e2;rw [(hy2_pres e1.succ).2 e2.succ];exact _b y a e1 e2
 · intro e hxe
   by_cases hea : e=a
   · subst hea
     have hy2e : y2 e.succ.succ=(0 : Fin (d+1)).succ:=by
       simp only [y2,y1,Perm.mul_apply,_m,swap_apply_left,_s]
     rw [hy2e];exact (hx2_sc 0 fp.succ).mpr hx1_0_fp
   · have hy1e : y1 e.succ=(y e).succ:=by
       simp [y1,_m,swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
     have hy2e : y2 e.succ.succ=(y e).succ.succ:=by simp [y2,_m,hy1e]
     rw [hy2e];exact (hx2_sc (y e).succ fp.succ).mpr ((hx1_sc (y e) fp).mpr hxe)
 · intro e hxe;have hea : e≠ a:=fun h => hne (hxa.symm.trans (h ▸ hxe))
   have hy1e : y1 e.succ=(y e).succ:=by
     simp [y1,_m,swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
   have hy2e : y2 e.succ.succ=(y e).succ.succ:=by simp [y2,_m,hy1e]
   rw [hy2e];exact (hx2_sc (y e).succ fq.succ).mpr ((hx1_sc (y e) fq).mpr hxe)

private lemma _g.add_loop_C {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _g d p q s (w :: bC) bP bQ) :
   _g (d+2) (p+1) q (s+1) ((w+2) :: bC) bP bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 rcases uC with _ | ⟨u0,uC'⟩
 · simp at hmC
 simp only [List.map_cons,List.cons.injEq] at hmC;rcases hmC with ⟨hw0,hmC'⟩
 rcases (hiC u0 (by simp)).1 with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _d hya];exact hw0
 rcases _bq hxyz htr hfx hfz hfp hfq hne hxa with
   ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hfp2,hfq2,hne2,hy2_oL,hy2_sc,hi2p,hi2q⟩
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ
 have hpw_u0 : ∀ e ∈ uC' ++ uP ++ uQ,¬ y.SameCycle a e:=by
   simp only [cons_append,pairwise_cons] at hpw;intro e he hc;exact hpw.1 e he (hya.trans hc)
 have hfy2' : fullCycleType y2=((((w+2) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hoLa,hfy] at hfy2
   have h2 : fullCycleType y2+{w}=((((w+2) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [hfy2];simp only [cons_append,_aq,← singleton_add];abel
   exact add_right_cancel h2
 have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→ (u.map s2).map (oL y2)=b:=by
   intro u b hno hm;rw [map_map,← hm];refine map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,hy2_oL e,hno e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,(u0 :: uC').map s2,uP.map s2,uQ.map s2,
   hxyz2,htr2,hfx2,hfy2',hfz2,by omega,hfp2,hfq2,hne2,?_,?_,?_,?_,?_,?_,?_⟩
 · simp only [List.map_cons,s2,hy2_oL u0,hya.symm,↓reduceIte,hw0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC'
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
 · rw [← map_append,← map_append,pairwise_map];exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨e1,hye1,hxe1⟩;rcases (hiC i hi).2 with ⟨e2,hye2,hxe2⟩
   exact ⟨⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩,
          ⟨s2 e2,(hy2_sc i e2).mpr hye2,hi2q e2 hxe2⟩⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiP i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiQ i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2q e1 hxe1⟩

private lemma _g.add_loop_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _g d p q s bC (w :: bP) bQ) :
   _g (d+2) (p+1) q (s+1) bC ((w+2) :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 rcases uP with _ | ⟨u0,uP'⟩
 · simp at hmP
 simp only [List.map_cons,List.cons.injEq] at hmP;rcases hmP with ⟨hw0,hmP'⟩
 rcases hiP u0 (by simp) with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _d hya];exact hw0
 rcases _bq hxyz htr hfx hfz hfp hfq hne hxa with
   ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hfp2,hfq2,hne2,hy2_oL,hy2_sc,hi2p,hi2q⟩
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ
 have hpw_rot : (u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2):=by
   have hperm : (uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)):=by
     have h1 : (uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP')):=perm_middle;exact h1.append_right uQ
   exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
 have hpw_u0 : ∀ e ∈ uC ++ uP' ++ uQ,¬ y.SameCycle a e:=by
   rw [pairwise_cons] at hpw_rot;intro e he hc;exact hpw_rot.1 e he (hya.trans hc)
 have hfy2' : fullCycleType y2=((bC ++ ((w+2) :: bP) ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hoLa,hfy] at hfy2
   have h2 : fullCycleType y2+{w}=((bC ++ ((w+2) :: bP) ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [hfy2];simp only [← coe_add,_aq,← singleton_add];abel
   exact add_right_cancel h2
 have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→ (u.map s2).map (oL y2)=b:=by
   intro u b hno hm;rw [map_map,← hm];refine map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,hy2_oL e,hno e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,uC.map s2,(u0 :: uP').map s2,uQ.map s2,
   hxyz2,htr2,hfx2,hfy2',hfz2,by omega,hfp2,hfq2,hne2,?_,?_,?_,?_,?_,?_,?_⟩
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC
 · simp only [List.map_cons,s2,hy2_oL u0,hya.symm,↓reduceIte,hw0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP'
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
 · rw [← map_append,← map_append,pairwise_map];exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨e1,hye1,hxe1⟩;rcases (hiC i hi).2 with ⟨e2,hye2,hxe2⟩
   exact ⟨⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩,
          ⟨s2 e2,(hy2_sc i e2).mpr hye2,hi2q e2 hxe2⟩⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiP i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiQ i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2q e1 hxe1⟩

private lemma _g.add_pendant_C {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _g d p q s (w :: bC) bP bQ) :
   _g (d+2) (p+2) q s ((w+1) :: bC) (1 :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 rcases uC with _ | ⟨u0,uC'⟩
 · simp at hmC
 simp only [List.map_cons,List.cons.injEq] at hmC;rcases hmC with ⟨hw0,hmC'⟩
 rcases (hiC u0 (by simp)).1 with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _d hya];exact hw0
 rcases _ba hxyz htr hfx hfz hfp hfq hne hxa with
   ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hfp2,hfq2,hne2,hy2_0,hx2_0,hy2_n0,
    hy2_oL,hy2_sc,hi2p,hi2q⟩
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ
 have hpw_u0 : ∀ e ∈ uC' ++ uP ++ uQ,¬ y.SameCycle a e:=by
   simp only [cons_append,pairwise_cons] at hpw;intro e he hc;exact hpw.1 e he (hya.trans hc)
 have hfy2' : fullCycleType y2=((((w+1) :: bC) ++ (1 :: bP) ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hoLa,hfy] at hfy2
   have h2 : fullCycleType y2+{w}=((((w+1) :: bC) ++ (1 :: bP) ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [hfy2];simp only [← coe_add,_aq,← singleton_add];abel
   exact add_right_cancel h2
 have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→ (u.map s2).map (oL y2)=b:=by
   intro u b hno hm;rw [map_map,← hm];refine map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,hy2_oL e,hno e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,(u0 :: uC').map s2,0 :: uP.map s2,uQ.map s2,
   hxyz2,htr2,hfx2,hfy2',hfz2,by omega,hfp2,hfq2,hne2,?_,?_,?_,?_,?_,?_,?_⟩
 · simp only [List.map_cons,s2,hy2_oL u0,hya.symm,↓reduceIte,hw0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC'
 · simp only [List.map_cons,hy2_0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
 · have hperm : (((u0 :: uC').map s2) ++ (0 :: uP.map s2) ++ uQ.map s2).Perm
       (0 :: (((u0 :: uC') ++ uP ++ uQ).map s2)):=by
     have h1 : (((u0 :: uC').map s2) ++ (0 :: uP.map s2)).Perm (0 :: (((u0 :: uC').map s2) ++ uP.map s2)) :=
       perm_middle
     simpa [map_append] using h1.append_right (uQ.map s2)
   rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm),pairwise_cons]
   refine ⟨by intro w hw;rcases List.mem_map.mp hw with ⟨i,_,rfl⟩;exact hy2_n0 i,?_⟩
   rw [pairwise_map];exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨e1,hye1,hxe1⟩;rcases (hiC i hi).2 with ⟨e2,hye2,hxe2⟩
   exact ⟨⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩,
          ⟨s2 e2,(hy2_sc i e2).mpr hye2,hi2q e2 hxe2⟩⟩
 · intro u hu;rcases List.mem_cons.mp hu with rfl | hu'
   · exact ⟨0,SameCycle.refl _ 0,hx2_0⟩
   · rcases List.mem_map.mp hu' with ⟨i,hi,rfl⟩;rcases hiP i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiQ i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2q e1 hxe1⟩

private lemma _g.add_pendant_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _g d p q s bC (w :: bP) bQ) :
   _g (d+2) (p+2) q s bC (1 :: (w+1) :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 rcases uP with _ | ⟨u0,uP'⟩
 · simp at hmP
 simp only [List.map_cons,List.cons.injEq] at hmP;rcases hmP with ⟨hw0,hmP'⟩
 rcases hiP u0 (by simp) with ⟨a,hya,hxa⟩
 have hoLa : oL y a=w:=by rw [← _d hya];exact hw0
 rcases _ba hxyz htr hfx hfz hfp hfq hne hxa with
   ⟨x2,y2,z2,hxyz2,htr2,hfx2,hfy2,hfz2,hfp2,hfq2,hne2,hy2_0,hx2_0,hy2_n0,
    hy2_oL,hy2_sc,hi2p,hi2q⟩
 let s2 : Fin d→ Fin (d+2):=fun i => i.succ.succ
 have hpw_rot : (u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2):=by
   have hperm : (uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)) :=
     (perm_middle : (uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP'))).append_right uQ
   exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
 have hpw_u0 : ∀ e ∈ uC ++ uP' ++ uQ,¬ y.SameCycle a e:=by
   rw [pairwise_cons] at hpw_rot;intro e he hc;exact hpw_rot.1 e he (hya.trans hc)
 have hfy2' : fullCycleType y2=((bC ++ (1 :: (w+1) :: bP) ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hoLa,hfy] at hfy2
   have h2 : fullCycleType y2+{w}=((bC ++ (1 :: (w+1) :: bP) ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
     rw [hfy2];simp only [← coe_add,_aq,← singleton_add];abel
   exact add_right_cancel h2
 have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→ (u.map s2).map (oL y2)=b:=by
   intro u b hno hm;rw [map_map,← hm];refine map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,hy2_oL e,hno e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,uC.map s2,0 :: (u0 :: uP').map s2,uQ.map s2,
   hxyz2,htr2,hfx2,hfy2',hfz2,by omega,hfp2,hfq2,hne2,?_,?_,?_,?_,?_,?_,?_⟩
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC
 · simp only [List.map_cons,hy2_0,s2,hy2_oL u0,hya.symm,↓reduceIte,hw0,List.cons.injEq,true_and]
   exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP'
 · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
 · have hperm : (uC.map s2 ++ (0 :: (u0 :: uP').map s2) ++ uQ.map s2).Perm
       (0 :: ((uC ++ (u0 :: uP') ++ uQ).map s2)):=by
     have h1 : (uC.map s2 ++ (0 :: (u0 :: uP').map s2)).Perm (0 :: (uC.map s2 ++ (u0 :: uP').map s2)) :=
       perm_middle
     rw [map_append,map_append];exact h1.append_right (uQ.map s2)
   rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm),pairwise_cons]
   refine ⟨by intro w hw;rcases List.mem_map.mp hw with ⟨i,_,rfl⟩;exact hy2_n0 i,?_⟩
   rw [pairwise_map];exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (hiC i hi).1 with ⟨e1,hye1,hxe1⟩;rcases (hiC i hi).2 with ⟨e2,hye2,hxe2⟩
   exact ⟨⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩,
          ⟨s2 e2,(hy2_sc i e2).mpr hye2,hi2q e2 hxe2⟩⟩
 · intro u hu;rcases List.mem_cons.mp hu with rfl | hu'
   · exact ⟨0,SameCycle.refl _ 0,hx2_0⟩
   · rcases List.mem_map.mp hu' with ⟨i,hi,rfl⟩;rcases hiP i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2p e1 hxe1⟩
 · intro u hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩;rcases hiQ i hi with ⟨e1,hye1,hxe1⟩;exact ⟨s2 e1,(hy2_sc i e1).mpr hye1,hi2q e1 hxe1⟩

private lemma _g.add_loops_C_head (m : ℕ) {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _g d p q s (w :: bC) bP bQ) :
   _g (d+2 * m) (p+m) q (s+m) ((w+2 * m) :: bC) bP bQ:=by
 induction m generalizing d p s w with
 | zero => simpa using h
 | succ m ih =>
   have h2:=ih h.add_loop_C
   have hd : d+2+2 * m=d+2 * (m+1):=by omega
   have hp : p+1+m=p+(m+1):=by omega
   have hs : s+1+m=s+(m+1):=by omega
   have hw : w+2+2 * m=w+2 * (m+1):=by omega
   rw [hd,hp,hs,hw] at h2;exact h2

private lemma _g.add_loops_C_aux {bC0 bC : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ m,b=a+2 * m) bC0 bC) :
   ∀ {d p q s : ℕ} {pre bP bQ : List ℕ},
   _g d p q s (bC0 ++ pre) bP bQ →
   ∃ lp,bC.sum=bC0.sum+2 * lp ∧
     _g (d+2 * lp) (p+lp) q (s+lp) (bC ++ pre) bP bQ:=by
 induction hrel with
 | nil =>
   intro d p q s pre bP bQ h
   exact ⟨0,by simp,by simpa using h⟩
 | @cons a b l1 l2 hhead _ ih =>
   intro d p q s pre bP bQ h;rcases hhead with ⟨m,rfl⟩
   have h1 : _g (d+2 * m) (p+m) q (s+m) ((a+2 * m) :: (l1 ++ pre)) bP bQ :=
     h.add_loops_C_head m
   have h2 : _g (d+2 * m) (p+m) q (s+m) (l1 ++ ((a+2 * m) :: pre)) bP bQ :=
     h1.perm perm_middle.symm (List.Perm.refl _) (List.Perm.refl _)
   rcases ih h2 with ⟨lp',hsum',h3⟩
   have h4 : _g (d+2 * m+2 * lp') (p+m+lp') q (s+m+lp')
       (((a+2 * m) :: l2) ++ pre) bP bQ :=
     h3.perm perm_middle (List.Perm.refl _) (List.Perm.refl _)
   refine ⟨m+lp',by simp only [List.sum_cons];omega,?_⟩
   have hd : d+2 * m+2 * lp'=d+2 * (m+lp'):=by omega
   have hp : p+m+lp'=p+(m+lp'):=by omega
   have hs : s+m+lp'=s+(m+lp'):=by omega
   rw [hd,hp,hs] at h4;exact h4

private lemma _g.add_loops_C {d p q s : ℕ} {bC0 bC bP bQ : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ m,b=a+2 * m) bC0 bC)
   (h : _g d p q s bC0 bP bQ) :
   _g (d+2 * ((bC.sum - bC0.sum) / 2)) (p+(bC.sum - bC0.sum) / 2) q
     (s+(bC.sum - bC0.sum) / 2) bC bP bQ:=by
 rcases _g.add_loops_C_aux hrel (pre:=[]) (by simpa using h) with ⟨lp,hsum,h1⟩
 have hlp : (bC.sum - bC0.sum) / 2=lp:=by omega
 rw [hlp];simpa using h1

private lemma _g.add_loops_P_head (m : ℕ) {d p q s w : ℕ} {bC bP bQ : List ℕ}
   (h : _g d p q s bC (w :: bP) bQ) :
   _g (d+2 * m) (p+m) q (s+m) bC ((w+2 * m) :: bP) bQ:=by
 induction m generalizing d p s w with
 | zero => simpa using h
 | succ m ih =>
   have h2:=ih h.add_loop_P
   have hd : d+2+2 * m=d+2 * (m+1):=by omega
   have hp : p+1+m=p+(m+1):=by omega
   have hs : s+1+m=s+(m+1):=by omega
   have hw : w+2+2 * m=w+2 * (m+1):=by omega
   rw [hd,hp,hs,hw] at h2;exact h2

private lemma _g.add_loops_P_aux {bP0 bP : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ m,b=a+2 * m) bP0 bP) :
   ∀ {d p q s : ℕ} {pre bC bQ : List ℕ},
   _g d p q s bC (bP0 ++ pre) bQ →
   ∃ lp,bP.sum=bP0.sum+2 * lp ∧
     _g (d+2 * lp) (p+lp) q (s+lp) bC (bP ++ pre) bQ:=by
 induction hrel with
 | nil =>
   intro d p q s pre bC bQ h
   exact ⟨0,by simp,by simpa using h⟩
 | @cons a b l1 l2 hhead _ ih =>
   intro d p q s pre bC bQ h;rcases hhead with ⟨m,rfl⟩
   have h1 : _g (d+2 * m) (p+m) q (s+m) bC ((a+2 * m) :: (l1 ++ pre)) bQ :=
     h.add_loops_P_head m
   have h2 : _g (d+2 * m) (p+m) q (s+m) bC (l1 ++ ((a+2 * m) :: pre)) bQ :=
     h1.perm (List.Perm.refl _) perm_middle.symm (List.Perm.refl _)
   rcases ih h2 with ⟨lp',hsum',h3⟩
   have h4 : _g (d+2 * m+2 * lp') (p+m+lp') q (s+m+lp')
       bC (((a+2 * m) :: l2) ++ pre) bQ :=
     h3.perm (List.Perm.refl _) perm_middle (List.Perm.refl _)
   refine ⟨m+lp',by simp only [List.sum_cons];omega,?_⟩
   have hd : d+2 * m+2 * lp'=d+2 * (m+lp'):=by omega
   have hp : p+m+lp'=p+(m+lp'):=by omega
   have hs : s+m+lp'=s+(m+lp'):=by omega
   rw [hd,hp,hs] at h4;exact h4

private lemma _g.add_loops_P {d p q s : ℕ} {bC bP0 bP bQ : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ m,b=a+2 * m) bP0 bP)
   (h : _g d p q s bC bP0 bQ) :
   _g (d+2 * ((bP.sum - bP0.sum) / 2)) (p+(bP.sum - bP0.sum) / 2) q
     (s+(bP.sum - bP0.sum) / 2) bC bP bQ:=by
 rcases _g.add_loops_P_aux hrel (pre:=[]) (by simpa using h) with ⟨lp,hsum,h1⟩
 have hlp : (bP.sum - bP0.sum) / 2=lp:=by omega
 rw [hlp];simpa using h1

private lemma _r {L0 L1 : List ℕ} (h : List.Forall₂ (· ≤ ·) L0 L1) :
   L0.sum≤ L1.sum:=by
 induction h with
 | nil => exact le_refl 0
 | cons hab _ ih => simp only [List.sum_cons];omega

private lemma _J {L0 L1 : List ℕ} (h : List.Forall₂ (· ≤ ·) L0 L1)
   (hsum : L1.sum≤ L0.sum) : L0=L1:=by
 induction h with
 | nil => rfl
 | cons hab htail ih =>
   have hts:=_r htail;simp only [List.sum_cons] at hsum
   congr 1
   · omega
   · exact ih (by omega)

private lemma _ak {L0 L1 : List ℕ}
   (hle : List.Forall₂ (· ≤ ·) L0 L1) (hlt : L0.sum < L1.sum) :
   ∃ (L1' rest : List ℕ) (w : ℕ),
     List.Forall₂ (· ≤ ·) L0 L1'∧L1'.sum+1=L1.sum ∧
     L1'.Perm (w :: rest)∧L1.Perm ((w+1) :: rest):=by
 induction hle with
 | nil => simp at hlt
 | @cons a b t0 t1 hab htail ih =>
   by_cases hlt_ab : a < b
   · refine ⟨(b - 1) :: t1,t1,b - 1,List.Forall₂.cons (by omega) htail,
       by simp only [List.sum_cons];omega,List.Perm.refl _,?_⟩
     rw [show b - 1+1=b by omega]
   · simp only [List.sum_cons] at hlt
     rcases ih (by omega) with ⟨t1',rest',w,hle',hsum',hp1,hp2⟩
     refine ⟨b :: t1',b :: rest',w,List.Forall₂.cons hab hle',
       by simp only [List.sum_cons];omega,
       (hp1.cons b).trans (List.Perm.swap w b rest'),
       (hp2.cons b).trans (List.Perm.swap (w+1) b rest')⟩

private lemma _ad {L : List ℕ} (h2 : ∀ x ∈ L,2≤ x) :
   2 * L.length≤ L.sum:=by
 induction L with
 | nil => simp
 | cons x xs ih =>
   have hx:=h2 x (by simp)
   have hxs:=ih (fun y hy => h2 y (by simp [hy]))
   simp only [length_cons,List.sum_cons];omega

private lemma _bc {L : List ℕ}
   (hpos : ∀ x ∈ L,1≤ x) (hlt : L.sum < 2 * L.length) : 1 ∈ L:=by
 by_contra h1
 have h2 : ∀ x ∈ L,2≤ x:=fun x hx => by
   have hge:=hpos x hx;have hne : x≠ 1:=fun h => h1 (h ▸ hx);omega
 have:=_ad h2;omega

private lemma _aU {L : List ℕ}
   (hlt : L.length < L.sum) : ∃ y ∈ L,2≤ y:=by
 by_contra hno
 have hle1 : ∀ x ∈ L,x≤ 1:=fun x hx => by
   by_contra hx2
   exact hno ⟨x,hx,by omega⟩
 have hle : ∀ M : List ℕ,(∀ x ∈ M,x≤ 1)→ M.sum≤ M.length:=by
   intro M
   induction M with
   | nil => intro _;simp
   | cons x xs ih =>
     intro hM
     have hx:=hM x (by simp)
     have hxs:=ih (fun y hy => hM y (by simp [hy]))
     simp only [List.sum_cons,length_cons];omega
 have:=hle L hle1;omega

private lemma _g.grow_tree_P {d p q s : ℕ} {bC0 bC1 bP0 bQ : List ℕ}
   (h : _g d p q s bC0 [] bQ)
   (hle : List.Forall₂ (· ≤ ·) bC0 bC1)
   (hPpos : ∀ x ∈ bP0,1≤ x)
   (hdeg : (bC1.sum - bC0.sum)+(bP0.sum - bP0.length)=bP0.length)
   (hCgt : bP0≠ []→ bC0.sum < bC1.sum) :
   _g (d+2 * bP0.length) (p+2 * bP0.length) q s bC1 bP0 bQ:=by
 suffices key : ∀ n : ℕ,∀ {bC1 bP0 : List ℕ},
     bP0.length=n →
     List.Forall₂ (· ≤ ·) bC0 bC1 →
     (∀ x ∈ bP0,1≤ x) →
     (bC1.sum - bC0.sum)+(bP0.sum - bP0.length)=bP0.length →
     (bP0≠ []→ bC0.sum < bC1.sum) →
     _g (d+2 * n) (p+2 * n) q s bC1 bP0 bQ by
   exact key bP0.length rfl hle hPpos hdeg hCgt
 intro n
 induction n with
 | zero =>
   intro bC1 bP0 hlen hle' _ hdeg' _;have hP0 : bP0=[]:=List.eq_nil_of_length_eq_zero hlen;subst hP0
   have hsum_le : bC1.sum≤ bC0.sum:=by simp at hdeg';omega
   have hCeq : bC0=bC1:=_J hle' hsum_le;subst hCeq;simpa using h
 | succ k ih =>
   intro bC1 bP0 hlen hle' hPpos' hdeg' hCgt'
   have hne : bP0≠ []:=fun h0 => by simp [h0] at hlen
   have hClt : bC0.sum < bC1.sum:=hCgt' hne;have hPsum_ge : bP0.length≤ bP0.sum:=_a2 hPpos'
   have hPsum_lt : bP0.sum < 2 * bP0.length:=by omega
   have h1_mem : 1 ∈ bP0:=_bc hPpos' hPsum_lt;rcases List.perm_cons_erase h1_mem with hp1;set bP_rem:=bP0.erase 1
   have hp1_len : bP_rem.length=k:=by
     have:=hp1.length_eq;simp only [length_cons] at this;omega
   have hp1_sum : bP0.sum=1+bP_rem.sum:=by
     have:=hp1.sum_eq;simp only [List.sum_cons] at this;exact this
   have hrem_pos : ∀ x ∈ bP_rem,1≤ x:=fun x hx =>
     hPpos' x (hp1.mem_iff.mpr (List.mem_cons_of_mem 1 hx))
   by_cases hall1 : bP0.sum=bP0.length
   · rcases _ak hle' hClt with ⟨bC1',rest,w,hle1,hsum1,hpc1,hpc2⟩;have hC0_le : bC0.sum≤ bC1'.sum:=_r hle1
     have hih:=ih (bC1:=bC1') (bP0:=bP_rem) hp1_len hle1 hrem_pos (by omega)
       (fun hne' => by
         have hk_pos : 0 < k:=by
           cases hbr : bP_rem with
           | nil => exact absurd hbr hne'
           | cons _ _ => rw [hbr] at hp1_len;simp at hp1_len;omega
         omega)
     have hih_p:=hih.perm hpc1 (List.Perm.refl _) (List.Perm.refl _);have hstep:=hih_p.add_pendant_C;have hstep_p:=hstep.perm hpc2.symm hp1.symm (List.Perm.refl _)
     have hd : d+2 * k+2=d+2 * (k+1):=by omega
     have hp : p+2 * k+2=p+2 * (k+1):=by omega
     rw [hd,hp] at hstep_p;exact hstep_p
   · have hrem_gt : bP_rem.length < bP_rem.sum:=by omega
     rcases _aU hrem_gt with ⟨y,hy_mem,hy2⟩;have hpy : bP_rem.Perm (y :: bP_rem.erase y):=List.perm_cons_erase hy_mem;set bP_rest:=bP_rem.erase y;set bP':=(y - 1) :: bP_rest
     have hP'_len : bP'.length=k:=by
       have:=hpy.length_eq;simp only [bP',length_cons] at this ⊢;omega
     have hP'_pos : ∀ x ∈ bP',1≤ x:=by
       intro x hx;rcases List.mem_cons.mp hx with rfl | hx'
       · omega
       · exact hrem_pos x (hpy.mem_iff.mpr (List.mem_cons_of_mem y hx'))
     have hP'_sum : bP'.sum+1=bP_rem.sum:=by
       have:=hpy.sum_eq;simp only [bP',List.sum_cons] at this ⊢;omega
     have hih:=ih (bC1:=bC1) (bP0:=bP') hP'_len hle' hP'_pos (by omega) (fun _ => hClt)
     have hstep:=hih.add_pendant_P
     have hy_eq : y - 1+1=y:=by omega
     rw [hy_eq] at hstep
     have hperm_P : (1 :: y :: bP_rest).Perm bP0 :=
       (hpy.symm.cons 1).trans hp1.symm
     have hstep_p:=hstep.perm (List.Perm.refl _) hperm_P (List.Perm.refl _)
     have hd : d+2 * k+2=d+2 * (k+1):=by omega
     have hp : p+2 * k+2=p+2 * (k+1):=by omega
     rw [hd,hp] at hstep_p;exact hstep_p

private lemma _bg {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) :
   (L.filter (fun x => decide (Even x))).length≤ L.sum - L.length:=by
 induction L with
 | nil => simp
 | cons x xs ih =>
   have hx:=hpos x (by simp)
   have hxs_pos : ∀ y ∈ xs,1≤ y:=fun y hy => hpos y (by simp [hy])
   have hxs_sum:=_a2 hxs_pos;have hih:=ih hxs_pos
   by_cases he : Even x
   · have hmod : x % 2=0:=Nat.even_iff.mp he;simp only [List.filter_cons,he,decide_true,↓reduceIte,length_cons,List.sum_cons];omega
   · simp only [List.filter_cons,he,decide_false,Bool.false_eq_true,↓reduceIte,
       length_cons,List.sum_cons];omega

private lemma _br {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) {m : ℕ}
   (hm : 2 * m+(L.filter (fun x => decide (Even x))).length≤ L.sum - L.length) :
   ∃ L0 : List ℕ,(∀ x ∈ L0,1≤ x) ∧
     List.Forall₂ (fun a b => ∃ k,b=a+2 * k) L0 L ∧
     L.sum=L0.sum+2 * m:=by
 induction L generalizing m with
 | nil =>
   simp at hm
   exact ⟨[],by simp,List.Forall₂.nil,by simp [hm]⟩
 | cons x xs ih =>
   have hx:=hpos x (by simp)
   have hxs_pos : ∀ y ∈ xs,1≤ y:=fun y hy => hpos y (by simp [hy])
   have hxs_sum:=_a2 hxs_pos;have hxs_fe:=_bg hxs_pos;let kmax:=(x - 1) / 2;let k:=min m kmax
   have hk_eq : 2 * kmax+(if Even x then 1 else 0)=x - 1:=by
     by_cases he : Even x
     · have hmod : x % 2=0:=Nat.even_iff.mp he;simp [he,kmax];omega
     · have hmod : x % 2≠ 0:=fun h => he (Nat.even_iff.mpr h);simp [he,kmax];omega
   have hm' : 2 * (m - k)+(xs.filter (fun y => decide (Even y))).length≤ xs.sum - xs.length:=by
     by_cases hmk : m≤ kmax
     · have : m - k=0:=by simp [k];omega
       rw [this];simpa using hxs_fe
     · have hk_val : k=kmax:=by simp [k];omega
       rw [hk_val]
       by_cases he : Even x
       · simp only [List.filter_cons,he,decide_true,↓reduceIte,length_cons,List.sum_cons] at hm;simp only [he,↓reduceIte] at hk_eq;omega
       · simp only [List.filter_cons,he,decide_false,Bool.false_eq_true,↓reduceIte,
           length_cons,List.sum_cons] at hm
         simp only [he,↓reduceIte] at hk_eq;omega
   rcases ih hxs_pos hm' with ⟨xs0,hxs0_pos,hrel,hsum⟩
   refine ⟨(x - 2 * k) :: xs0,?_,List.Forall₂.cons ⟨k,by omega⟩ hrel,?_⟩
   · intro y hy;rcases List.mem_cons.mp hy with rfl | hy'
     · omega
     · exact hxs0_pos y hy'
   · simp only [List.sum_cons];omega

private lemma _b5 {L : List ℕ} (h2 : ∀ x ∈ L,2≤ x) :
   (L.filter (fun x => decide (Odd x))).length≤ L.sum - 2 * L.length:=by
 induction L with
 | nil => simp
 | cons x xs ih =>
   have hx:=h2 x (by simp)
   have hxs_2 : ∀ y ∈ xs,2≤ y:=fun y hy => h2 y (by simp [hy])
   have hxs_sum:=_ad hxs_2;have hih:=ih hxs_2
   by_cases ho : Odd x
   · have hmod : x % 2=1:=Nat.odd_iff.mp ho;simp only [List.filter_cons,ho,decide_true,↓reduceIte,length_cons,List.sum_cons];omega
   · simp only [List.filter_cons,ho,decide_false,Bool.false_eq_true,↓reduceIte,
       length_cons,List.sum_cons];omega

private lemma _c3 {L : List ℕ} (h2 : ∀ x ∈ L,2≤ x) {m : ℕ}
   (hm : 2 * m+(L.filter (fun x => decide (Odd x))).length≤ L.sum - 2 * L.length) :
   ∃ L0 : List ℕ,(∀ x ∈ L0,2≤ x) ∧
     List.Forall₂ (fun a b => ∃ k,b=a+2 * k) L0 L ∧
     L.sum=L0.sum+2 * m:=by
 induction L generalizing m with
 | nil =>
   simp at hm
   exact ⟨[],by simp,List.Forall₂.nil,by simp [hm]⟩
 | cons x xs ih =>
   have hx:=h2 x (by simp)
   have hxs_2 : ∀ y ∈ xs,2≤ y:=fun y hy => h2 y (by simp [hy])
   have hxs_sum:=_ad hxs_2;have hxs_fo:=_b5 hxs_2;let kmax:=(x - 2) / 2;let k:=min m kmax
   have hk_eq : 2 * kmax+(if Odd x then 1 else 0)=x - 2:=by
     by_cases ho : Odd x
     · have hmod : x % 2=1:=Nat.odd_iff.mp ho;simp [ho,kmax];omega
     · have hmod : x % 2≠ 1:=fun h => ho (Nat.odd_iff.mpr h);simp [ho,kmax];omega
   have hm' : 2 * (m - k)+(xs.filter (fun y => decide (Odd y))).length≤ xs.sum - 2 * xs.length:=by
     by_cases hmk : m≤ kmax
     · have : m - k=0:=by simp [k];omega
       rw [this];simpa using hxs_fo
     · have hk_val : k=kmax:=by simp [k];omega
       rw [hk_val]
       by_cases ho : Odd x
       · simp only [List.filter_cons,ho,decide_true,↓reduceIte,length_cons,List.sum_cons] at hm;simp only [ho,↓reduceIte] at hk_eq;omega
       · simp only [List.filter_cons,ho,decide_false,Bool.false_eq_true,↓reduceIte,
           length_cons,List.sum_cons] at hm
         simp only [ho,↓reduceIte] at hk_eq;omega
   rcases ih hxs_2 hm' with ⟨xs0,hxs0_2,hrel,hsum⟩
   refine ⟨(x - 2 * k) :: xs0,?_,List.Forall₂.cons ⟨k,by omega⟩ hrel,?_⟩
   · intro y hy;rcases List.mem_cons.mp hy with rfl | hy'
     · omega
     · exact hxs0_2 y hy'
   · simp only [List.sum_cons];omega

private lemma _bJ {L : List ℕ} {m : ℕ} (h : ∀ x ∈ L,m≤ x) :
   List.Forall₂ (· ≤ ·) (List.replicate L.length m) L:=by
 induction L with
 | nil => exact List.Forall₂.nil
 | cons x xs ih =>
   rw [length_cons,List.replicate_succ]
   exact List.Forall₂.cons (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma _aj {A B : List ℕ} (hle : List.Forall₂ (· ≤ ·) A B) :
   ∀ {d1 d2 : ℕ},B.sum - A.sum=d1+d2 →
   ∃ M : List ℕ,List.Forall₂ (· ≤ ·) A M∧List.Forall₂ (· ≤ ·) M B ∧
     M.sum - A.sum=d1∧B.sum - M.sum=d2:=by
 induction hle with
 | nil =>
   intro d1 d2 hsum;simp at hsum
   exact ⟨[],.nil,.nil,by simp;omega,by simp;omega⟩
 | @cons a b ta tb hab htail ih =>
   intro d1 d2 hsum;have hts:=_r htail;simp only [List.sum_cons] at hsum;let t:=min d1 (b - a)
   rcases ih (d1:=d1 - t) (d2:=d2 - ((b - a) - t)) (by omega) with
     ⟨tm,hAM,hMB,h1,h2⟩
   have hts1:=_r hAM;have hts2:=_r hMB
   refine ⟨(a+t) :: tm,List.Forall₂.cons (by omega) hAM,
     List.Forall₂.cons (by omega) hMB,
     by simp only [List.sum_cons];omega,
     by simp only [List.sum_cons];omega⟩

private lemma _bQ {A B : List ℕ}
   (h : List.Forall₂ (fun a b => ∃ k,b=a+2 * k) A B) : A.sum≤ B.sum:=by
 induction h with
 | nil => exact le_refl 0
 | cons hk _ ih => rcases hk with ⟨k,rfl⟩;simp only [List.sum_cons];omega

private lemma _bU {A B : List ℕ}
   (hrel : List.Forall₂ (fun a b => ∃ k,b=a+2 * k) A B) :
   ∀ {m1 m2 : ℕ},B.sum=A.sum+2 * (m1+m2) →
   ∃ M : List ℕ,
     List.Forall₂ (fun a b => ∃ k,b=a+2 * k) A M ∧
     List.Forall₂ (fun a b => ∃ k,b=a+2 * k) M B ∧
     M.sum=A.sum+2 * m1∧B.sum=M.sum+2 * m2:=by
 induction hrel with
 | nil =>
   intro m1 m2 hsum;simp at hsum
   exact ⟨[],.nil,.nil,by simp;omega,by simp;omega⟩
 | @cons a b ta tb hk htail ih =>
   intro m1 m2 hsum;rcases hk with ⟨k,rfl⟩;have hts:=_bQ htail;simp only [List.sum_cons] at hsum;let t:=min m1 k
   rcases ih (m1:=m1 - t) (m2:=m2 - (k - t)) (by omega) with ⟨tm,hAM,hMB,h1,h2⟩
   refine ⟨(a+2 * t) :: tm,
     List.Forall₂.cons ⟨t,rfl⟩ hAM,
     List.Forall₂.cons ⟨k - t,by omega⟩ hMB,
     by simp only [List.sum_cons];omega,
     by simp only [List.sum_cons];omega⟩

private lemma _aH {p q s lp lq dpP dpQ : ℕ} {C P Q : List ℕ}
   (hCne : C≠ []) (hC2 : ∀ x ∈ C,2≤ x)
   (hP1 : ∀ x ∈ P,1≤ x) (hQ1 : ∀ x ∈ Q,1≤ x)
   (hs_eq : lp+lq=s)
   (hp_eq : p=C.length+2 * P.length+lp)
   (hq_eq : q=C.length+2 * Q.length+lq)
   (hdpP_nil : P=[]→ dpP=0) (hdpP_lt : P≠ []→ dpP < P.length)
   (hdpQ_nil : Q=[]→ dpQ=0) (hdpQ_lt : Q≠ []→ dpQ < Q.length)
   (hP_fe : (P.filter (fun x => decide (Even x))).length≤ dpP)
   (hP_ub : dpP≤ P.sum - P.length)
   (hP_ev : Even (P.sum - P.length - dpP))
   (hP_lp : (P.sum - P.length - dpP) / 2≤ lp)
   (hQ_fe : (Q.filter (fun x => decide (Even x))).length≤ dpQ)
   (hQ_ub : dpQ≤ Q.sum - Q.length)
   (hQ_ev : Even (Q.sum - Q.length - dpQ))
   (hQ_lq : (Q.sum - Q.length - dpQ) / 2≤ lq)
   (hC_odd : (C.filter (fun x => decide (Odd x))).length≤ (P.length - dpP)+(Q.length - dpQ))
   (hsum_eq : C.sum+P.sum+Q.sum=p+q+s) :
   _g (p+q+s) p q s C P Q:=by
 have hr_pos : 1≤ C.length:=by
   cases C with
   | nil => exact absurd rfl hCne
   | cons _ _ => simp
 have hdpP_le : dpP≤ P.length:=by
   by_cases h0 : P=[]
   · simp [h0,hdpP_nil h0]
   · have:=hdpP_lt h0;omega
 have hdpQ_le : dpQ≤ Q.length:=by
   by_cases h0 : Q=[]
   · simp [h0,hdpQ_nil h0]
   · have:=hdpQ_lt h0;omega
 have hP_sum_ge : P.length≤ P.sum:=_a2 hP1;have hQ_sum_ge : Q.length≤ Q.sum:=_a2 hQ1;have hC_sum_ge : 2 * C.length≤ C.sum:=_ad hC2;set lpP:=(P.sum - P.length - dpP) / 2;set lqQ:=(Q.sum - Q.length - dpQ) / 2
 have hlpP_eq : 2 * lpP=P.sum - P.length - dpP:=by
   rcases hP_ev with ⟨k,hk⟩;simp only [lpP];omega
 have hlqQ_eq : 2 * lqQ=Q.sum - Q.length - dpQ:=by
   rcases hQ_ev with ⟨k,hk⟩;simp only [lqQ];omega
 set lpC:=lp - lpP;set lqC:=lq - lqQ
 rcases _br hP1 (m:=lpP) (by omega) with ⟨P0,hP0_1,hP0_rel,hP0_sum⟩
 rcases _br hQ1 (m:=lqQ) (by omega) with ⟨Q0,hQ0_1,hQ0_rel,hQ0_sum⟩
 have hP0_len : P0.length=P.length:=hP0_rel.length_eq;have hQ0_len : Q0.length=Q.length:=hQ0_rel.length_eq
 rcases _c3 hC2 (m:=lpC+lqC) (by omega) with ⟨C2,hC2_2,hC2_rel,hC2_sum⟩
 have hC2_len : C2.length=C.length:=hC2_rel.length_eq
 rcases _bU hC2_rel (m1:=lpC) (m2:=lqC) hC2_sum with
   ⟨C3,hC23_rel,hC3C_rel,hC3_sum,hC_sum3⟩
 set C0:=List.replicate C.length 2
 have hC0_sum : C0.sum=2 * C.length:=by simp [C0,Nat.mul_comm]
 have hC02_le : List.Forall₂ (· ≤ ·) C0 C2:=by
   have:=_bJ hC2_2
   rwa [hC2_len] at this
 rcases _aj hC02_le (d1:=P.length - dpP) (d2:=Q.length - dpQ) (by omega) with
   ⟨C1,hC01_le,hC12_le,hC1_sub,hC2_sub⟩
 have h0 : _g (2 * C.length) C.length C.length 0 C0 [] [] :=
   _cr C.length hr_pos
 have h1 : _g (2 * C.length+2 * P0.length) (C.length+2 * P0.length) C.length 0 C1 P0 [] :=
   h0.grow_tree_P hC01_le hP0_1 (by omega) (fun hne0 => by
     have hneP : P≠ []:=fun h => hne0 (List.eq_nil_of_length_eq_zero (by simp [hP0_len,h]))
     have:=hdpP_lt hneP
     omega)
 have h2a:=h1.swap_pq
 have h2b:=h2a.grow_tree_P hC12_le hQ0_1 (by omega) (fun hne0 => by
   have hneQ : Q≠ []:=fun h => hne0 (List.eq_nil_of_length_eq_zero (by simp [hQ0_len,h]))
   have:=hdpQ_lt hneQ
   omega)
 have h2:=h2b.swap_pq;have h3:=h2.add_loops_P hP0_rel;have h4:=h3.add_loops_C hC23_rel;have h5a:=h4.swap_pq;have h5b:=h5a.add_loops_P hQ0_rel;have h5c:=h5b.add_loops_C hC3C_rel;have h5:=h5c.swap_pq
 have hlpP_div : (P.sum - P0.sum) / 2=lpP:=by omega
 have hlpC_div : (C3.sum - C2.sum) / 2=lpC:=by omega
 have hlqQ_div : (Q.sum - Q0.sum) / 2=lqQ:=by omega
 have hlqC_div : (C.sum - C3.sum) / 2=lqC:=by omega
 have hd_eq : 2 * C.length+2 * P0.length+2 * Q0.length +
     2 * ((P.sum - P0.sum) / 2)+2 * ((C3.sum - C2.sum) / 2) +
     2 * ((Q.sum - Q0.sum) / 2)+2 * ((C.sum - C3.sum) / 2)=p+q+s:=by omega
 have hp_fin : C.length+2 * P0.length+(P.sum - P0.sum) / 2+(C3.sum - C2.sum) / 2=p:=by omega
 have hq_fin : C.length+2 * Q0.length+(Q.sum - Q0.sum) / 2+(C.sum - C3.sum) / 2=q:=by omega
 have hs_fin : 0+(P.sum - P0.sum) / 2+(C3.sum - C2.sum) / 2 +
     (Q.sum - Q0.sum) / 2+(C.sum - C3.sum) / 2=s:=by omega
 rw [hd_eq,hp_fin,hq_fin,hs_fin] at h5;exact h5

private lemma _ax {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) :
   2 * (L.map (fun x => (x - 1) / 2)).sum+L.length +
     (L.filter (fun x => decide (Even x))).length=L.sum:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   have ha : 1≤ a:=hpos a (by simp)
   have iht:=ih (fun x hx => hpos x (by simp [hx]))
   simp only [List.map_cons,List.sum_cons,length_cons,List.filter_cons]
   by_cases he : Even a
   · simp only [decide_eq_true he,↓reduceIte,length_cons];rcases he with ⟨k,rfl⟩;omega
   · simp only [decide_eq_false he,Bool.false_eq_true,↓reduceIte];have ho : Odd a:=Nat.not_even_iff_odd.mp he;rcases ho with ⟨k,rfl⟩;omega

private lemma _ar (L : List ℕ) :
   (L.filter (fun x => decide (Odd x))).length +
     (L.filter (fun x => decide (Even x))).length=L.length:=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [List.filter_cons,length_cons]
   by_cases he : Even a
   · have hno : ¬ Odd a:=Nat.not_odd_iff_even.mpr he;simp only [decide_eq_true he,decide_eq_false hno,↓reduceIte,Bool.false_eq_true,length_cons];omega
   · have ho : Odd a:=Nat.not_even_iff_odd.mp he;simp only [decide_eq_false he,decide_eq_true ho,↓reduceIte,Bool.false_eq_true,length_cons];omega

private lemma _aK {p q s : ℕ} {C P Q : List ℕ}
   (hCne : C≠ []) (hC2 : ∀ x ∈ C,2≤ x)
   (hP1 : ∀ x ∈ P,1≤ x) (hQ1 : ∀ x ∈ Q,1≤ x)
   (hP_odd : P≠ []→ ∃ x ∈ P,Odd x) (hQ_odd : Q≠ []→ ∃ x ∈ Q,Odd x)
   (hP_wt : (P.map (fun x => (x - 1) / 2)).sum+C.length+2 * P.length≤ p)
   (hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum+C.length+2 * Q.length≤ q)
   (hC_odd : (C.filter (fun x => decide (Odd x))).length ≤
     (P.filter (fun x => decide (Odd x))).length+(Q.filter (fun x => decide (Odd x))).length)
   (hcard_eq : 2 * (C.length+P.length+Q.length)+s=p+q)
   (hsum_eq : C.sum+P.sum+Q.sum=p+q+s) :
   _g (p+q+s) p q s C P Q:=by
 set lp:=p - C.length - 2 * P.length;set lq:=q - C.length - 2 * Q.length;set dpP:=(P.filter (fun x => decide (Even x))).length;set dpQ:=(Q.filter (fun x => decide (Even x))).length;have hP_id:=_ax hP1;have hQ_id:=_ax hQ1;have hP_oe:=_ar P;have hQ_oe:=_ar Q
 have hP_lt : P≠ []→ dpP < P.length:=by
   intro hne;rcases hP_odd hne with ⟨x,hx,hxo⟩
   have hpos : 0 < (P.filter (fun a => decide (Odd a))).length :=
     List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,decide_eq_true hxo⟩)
   omega
 have hQ_lt : Q≠ []→ dpQ < Q.length:=by
   intro hne;rcases hQ_odd hne with ⟨x,hx,hxo⟩
   have hpos : 0 < (Q.filter (fun a => decide (Odd a))).length :=
     List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,decide_eq_true hxo⟩)
   omega
 exact _aH (lp:=lp) (lq:=lq) (dpP:=dpP) (dpQ:=dpQ)
   hCne hC2 hP1 hQ1 (by omega) (by omega) (by omega)
   (fun h => by simp [dpP,h]) hP_lt (fun h => by simp [dpQ,h]) hQ_lt
   le_rfl (by omega) ⟨(P.map (fun x => (x - 1) / 2)).sum,by omega⟩ (by omega)
   le_rfl (by omega) ⟨(Q.map (fun x => (x - 1) / 2)).sum,by omega⟩ (by omega)
   (by omega) hsum_eq

private lemma _aC (L : List ℕ) :
   L.Perm (L.filter (fun x => decide (Odd x)) ++ L.filter (fun x => decide (Even x))):=by
 induction L with
 | nil => simp
 | cons a t ih =>
   simp only [List.filter_cons]
   by_cases he : Even a
   · have hno : ¬ Odd a:=Nat.not_odd_iff_even.mpr he;simp only [decide_eq_true he,decide_eq_false hno,↓reduceIte,Bool.false_eq_true];exact (ih.cons a).trans perm_middle.symm
   · have ho : Odd a:=Nat.not_even_iff_odd.mp he;simp only [decide_eq_false he,decide_eq_true ho,↓reduceIte,Bool.false_eq_true,cons_append];exact ih.cons a

private def _F (d : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g : Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   (∀ u : Fin d,∃ w : Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
   (∀ u : Fin d,∃ w : Fin d,z.SameCycle u w∧x.SameCycle g (y w))

private lemma _a3 {d d' : ℕ} (h : d=d') {b c : Multiset ℕ}
   (ht : _F d b c) : _F d' b c:=by
 subst h;exact ht

private lemma _a9 {d : ℕ} {b c : Multiset ℕ}
   (ht : _F d b c) : _F d c b:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
     _=(x⁻¹ * (x * y * z) * x)⁻¹ := by group
     _=1:=by rw [hxyz];group
 have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have hsub : Subgroup.closure ({x,y,z} : Set (Perm (Fin d))) ≤
       Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹} : Set (Perm (Fin d))):=by
     rw [Subgroup.closure_le];intro s hs;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs;rcases hs with hs | hs | hs <;> rw [hs]
     · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
     · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases htr i j with ⟨p,hp,hij⟩;exact ⟨p,hsub hp,hij⟩
 have hzi : z⁻¹ = x * y:=by
   calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz,one_mul]
     _=x * y:=by group
 have hface_iff : ∀ w : Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_ae,hzi,Perm.mul_apply]
   exact ⟨fun h => h.trans ⟨-1,by simp⟩,fun h => h.trans ⟨1,rfl⟩⟩
 have hgoL_inv : oL x⁻¹ g=oL x g:=by
   simp only [oL];congr 1;ext v;simp only [_l];exact _ae x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,hxyz',htr',?_,?_,?_,?_,?_,?_⟩
 · rw [hgoL_inv,hgoL,add_comm]
 · rw [_ac,hfx,add_comm]
 · rw [_ac,hfz]
 · rw [_ac,hfy]
 · intro u;rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_ae z u w).mpr hw1,(hface_iff w).mpr hw2⟩
 · intro u;rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w,(_ae y u w).mpr hw1,(hface_iff w).mpr hw2⟩

private lemma _bW : _F 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j => ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u => ⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_be (rfl : (1 : Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]

private lemma _bX (r : ℕ) :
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
   intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyf,hzf⟩;rcases _bw hxyz htr u with ⟨hxyz',htr',hfx',hfy',hfz',_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x':=t * _i x * t;let y':=t * _i y;let z':=_i z * t;let g':=t g.succ
   have hsc_x' : ∀ a b : Fin (d+r+1),x'.SameCycle a b↔(_i x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x'=t * _i x * t⁻¹ := by simp [x',t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _i x * t⁻¹) ^ n=t * (_i x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _i x * t⁻¹) ^ n=t * (_i x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hgoL' : oL x' g'=k:=by
     have hcard : (_E x' g').card=(_E (_i x) g.succ).card:=by
       refine card_bij (fun a _ => t a) ?_ ?_ ?_
       · intro a ha;rw [_l] at ha ⊢;rw [hsc_x'] at ha;simpa [g',t] using ha
       · intro a1 _ a2 _ h;exact t.injective h
       · intro b hb;rw [_l] at hb
         refine ⟨t b,?_,by simp [t]⟩
         rw [_l,hsc_x'];simpa [g',t] using hb
     rw [oL,hcard,← oL,_p,hgoL]
   have hfx'' : fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     change fullCycleType (t * _i x * t)=_;rw [hfx',hfx]
     have hrep : Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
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
     have h2 : t (y' e.succ)=(y e).succ:=by simp [y',t,_m]
     rw [h1,h2,_Z];exact he
   have h0_y : y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_s]⟩
   have h0_z : z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_s]⟩
   refine ⟨x',y',z',g',u.succ,hxyz',htr',hgoL',hfx'',hfy'',hfz'',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_j y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_j y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_b z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_b z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _P {d m y0 : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmy : m < y0) (hk_le : b.card+c.card≤ d)
   (ht : _F d b ((y0 - m)::ₘc)) :
   _F (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem : y0 - m ∈ fullCycleType z:=by rw [hfz];exact Multiset.mem_cons_self _ _
 rcases _f hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - m:=by rw [← _d hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by
   rw [← _d hu_face,hgoL]
 rcases _bK hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hz_sc0,_,_,hy_sc1⟩;let x1:=_i x * swap (y u).succ (0 : Fin (d+1));let y1:=_i y;let z1:=swap u.succ (0 : Fin (d+1)) * _i z;let g1 : Fin (d+1):=g.succ
 have hk_eq : b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have hgoL1 : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_b x (y u) g (y u)).mpr hu_face;rw [_d hsc_gu];have hns : ¬ (_i x).SameCycle (y u).succ 0:=_a x (y u);have ho:=_K (_i x) hns;rw [_p,_v,hxu_oL,hk_eq] at ho;exact ho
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
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_b x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_s]⟩
 have hyf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_s] using hx1_g0⟩
   · rcases hyf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_Z y e w).mpr hw1,
       by simpa [y1,_m] using (_b x (y u) g (y w)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_s] using hx1_g0⟩
   · rcases hzf e with ⟨w,hw1,hw2⟩
     exact ⟨w.succ,(_j z u e w).mpr hw1,
       by simpa [y1,_m] using (_b x (y u) g (y w)).mpr hw2⟩
 have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d+1))) (g1 u1 : Fin (d+1)),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     oL x1 g1=b.card+c.card+1 ∧
     fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
     fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
     oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
     (∀ v : Fin (d+1),∃ w : Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
   ⟨x1,y1,z1,g1,0,hxyz1,htr1,hgoL1,hfx1',hfy1',hfz1',hy0,by rw [hz0,hu_oL],hyf1,hzf1⟩
 rcases _bX (m - 1) (by omega) hbase1 with
   ⟨xf,yf,zf,gf,_,hxyzf,htrf,hgoLf,hfxf,hfyf,hfzf,_,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have h1m : 1+(m - 1)=m:=by omega
 have hy0m : y0 - m+1+(m - 1)=y0:=by omega
 have hcard_eq : (m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [h1m] at hfyf;rw [hy0m] at hfzf
 exact _a3 hdim ⟨xf,yf,zf,gf,hxyzf,htrf,by rw [hcard_eq];exact hgoLf,
   by rw [hcard_eq];exact hfxf,hfyf,hfzf,hyff,hzff⟩

private lemma _c4 {d g : ℕ} {b c : Multiset ℕ} (_hd : 1≤ d) (hg : 1≤ g)
   (ht : _F d b c) :
   _F (d * g) (b.map (g * ·)) (c.map (g * ·)):=by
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_T,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_x,hkz] }
 let Zp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_T,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_x,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_x]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_x]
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
   rw [_z hXYZ'];have htr_yz:=(_z hxyz).mp htr;let G:=Subgroup.closure ({Y,Z} : Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_l] at ha ⊢
     have:=(hsc_congr P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_l,hsc_congr];exact _l.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb : _E Yp (e,k)=_E y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_l,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb : _E Zp (e,k)=_E z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_l,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e : Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_l,hXp_sc0] at h;exact _l.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_l,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_l.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_l.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_H Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m=0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0=0:=Multiset.count_eq_zero.mpr (fun h => by
       rcases _f h with ⟨u,hu⟩;exact (_bC _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0=0:=Multiset.count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,hq,h0⟩;rcases _f hq with ⟨u,hu⟩;have hq_pos : 0 < q:=hu ▸ _bC p u
       exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_t]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _t]
     have hcnt : ((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0 : ((fullCycleType p).map (g * ·)).count m=0:=Multiset.count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx' : fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add : fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0 : m=0
     · subst hm0
       have h1 : (fullCycleType X).count 0=0:=Multiset.count_eq_zero.mpr (fun h => by
         rcases _f h with ⟨u,hu⟩;exact (_bC _ u).ne' hu)
       have h2 : (fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact Multiset.count_eq_zero.mpr (fun h => by
           rcases _f h with ⟨u,hu⟩;exact (_bC _ u).ne' hu)
       rw [h1,h2]
     have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_t,count_add,mul_add,_t]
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
         simp only [Finset.mem_filter,mem_univ,true_and,mem_union,mem_product,
           Finset.mem_singleton,Finset.mem_erase]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         Multiset.count_replicate_self,one_mul]
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [mem_product,Finset.mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e : Fin d => oL x e=m)) ×ˢ ({z0} : Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,mem_product,Finset.mem_singleton]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,Multiset.count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← Multiset.replicate_add]
   congr 1
   have hkd : b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx : (fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one];have:=_au x;omega
     rw [hsumx] at h1;simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul,mul_one] at h1;omega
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

private lemma _aD {d xb yc : ℕ} {b c : Multiset ℕ}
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
   have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_rest];omega
 have hbr_card : b_rest.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(b_rest+c1).gcd
 by_cases h1 : g1 * (b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,hyc_in,hxb_lt,h1⟩
 · have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
     _at (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
   have hg1_ge2 : 2≤ g1:=by
     have hg1_pos : 0 < g1:=_Q (by simp [c1]) (fun z hz => by
       rcases mem_add.mp hz with h | h
       · exact hbpos z (mem_of_mem_erase h)
       · rcases Multiset.mem_cons.mp h with rfl | h'
         · omega
         · exact hcpos z (mem_of_mem_erase h'))
     by_contra hlt;have hg1_1 : g1=1:=by omega
     rw [hg1_1,one_mul] at h1;omega
   have hce_ne : c.erase yc≠ 0:=by
     intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hyc_in] at this;simp at this;omega
   rcases exists_mem_of_ne_zero hce_ne with ⟨y2,hy2_er⟩;have hy2_in : y2 ∈ c:=mem_of_mem_erase hy2_er;have hg1_dvd_br : ∀ z ∈ b_rest,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
   have hg1_dvd_c1 : ∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
   have hg1_dvd_sub1 : g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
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
       have hg2_pos : 0 < g2:=_Q (by simp [c2]) (fun z hz => by
         rcases mem_add.mp hz with h | h
         · exact hbpos z (mem_of_mem_erase h)
         · rcases Multiset.mem_cons.mp h with rfl | h'
           · omega
           · exact hcpos z (mem_of_mem_erase h'))
       by_contra hlt;have hg2_1 : g2=1:=by omega
       rw [hg2_1,one_mul] at h2;omega
     have hg2_dvd_br : ∀ z ∈ b_rest,g2 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inl hz))
     have hg2_dvd_c2 : ∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
       gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
     have hcop : Nat.Coprime g1 g2:=by
       rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have hp1 : p ∣ g1:=Nat.gcd_dvd_left g1 g2;have hp2 : p ∣ g2:=Nat.gcd_dvd_right g1 g2;have hp_yc : p ∣ yc:=dvd_trans hp2 (hg2_dvd_c2 yc (_ch hyc_in hy2_er))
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
       apply _e;intro z hz;exact Nat.le_of_dvd (hbpos z (mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
     set c_rem:=(c.erase yc).erase y2
     have hcr_card : c_rem.card=c.card - 2:=by
       dsimp only [c_rem];rw [Multiset.card_erase_of_mem hy2_er,Multiset.card_erase_of_mem hyc_in];simp only [Nat.pred_eq_sub_one];omega
     have hcr_ge : c_rem.card * (g1 * g2)≤ c_rem.sum:=by
       apply _e;intro z hz;have hz1 : z ∈ c.erase yc:=mem_of_mem_erase hz;have hzc : z ∈ c:=mem_of_mem_erase hz1
       have hz2 : z ∈ c.erase y2:=by
         have h1':=cons_erase hy2_er;have h2':=cons_erase hyc_in
         have h3' : c=y2::ₘyc::ₘc_rem:=by
           rw [← h2',← h1',cons_swap]
         have h4' : c.erase y2=yc::ₘc_rem:=by rw [h3',Multiset.erase_cons_head]
         rw [h4'];exact Multiset.mem_cons_of_mem hz
       exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
     have hcr_sum_le : c_rem.sum+2≤ d - xb:=by
       have h1':=congrArg Multiset.sum (cons_erase hy2_er);have h2':=congrArg Multiset.sum (cons_erase hyc_in);rw [hcsum,Multiset.sum_cons] at h2';rw [Multiset.sum_cons] at h1';have hyc_pos:=hcpos yc hyc_in;dsimp only [c_rem];omega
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

private lemma _S (n : ℕ) :
   ∀ {d : ℕ} {b c : Multiset ℕ},
   b.card+c.card=n →
   b≠ 0→ c≠ 0 →
   (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
   b.sum=d→ c.sum=d →
   (b+c).gcd * (b.card+c.card - 1)≤ d →
   _F d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
       b.card+c.card=n →
       b≠ 0→ c≠ 0 →
       (∀ x ∈ b,0 < x)→ (∀ x ∈ c,0 < x) →
       b.sum=d→ c.sum=d →
       (b+c).gcd=1→ b.card+c.card - 1≤ d →
       _F d b c:=by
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
         subst hd1;exact _bW
       · rcases exists_mem_of_ne_zero hc0 with ⟨c0,hc0_in⟩;set c_rest:=c.erase c0
         have hcr_ne : c_rest≠ 0:=by
           intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hc0_in] at this;simp at this;omega
         have hcr_pos : ∀ x ∈ c_rest,0 < x:=fun x hx => hcpos x (mem_of_mem_erase hx)
         have hcr_sum : c_rest.sum=d - c0:=by
           have:=congrArg Multiset.sum (cons_erase hc0_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_rest];omega
         have hc0_lt : c0 < d:=by
           rcases exists_mem_of_ne_zero hcr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hcr_pos z hz;omega
         have hcr_card : c_rest.card=c.card - 1:=Multiset.card_erase_of_mem hc0_in
         have hgd' : ({d - c0}+c_rest).gcd * (({d - c0} : Multiset ℕ).card+c_rest.card - 1)≤ d - c0:=by
           have h1 : c_rest.card * ({d - c0}+c_rest).gcd≤ c_rest.sum :=
             _e (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inr hz))))
           simp only [Multiset.card_singleton];rw [hcr_sum] at h1
           have : 1+c_rest.card - 1=c_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=c_rest)
           (by simp [hcr_card];omega) (by simp) hcr_ne (by intro x hx;simp at hx;omega) hcr_pos
           (by simp) hcr_sum hgd'
         have hsub_s:=_a9 hsub
         have hcr_le : c_rest.card+(0 : Multiset ℕ).card≤ d - c0:=by
           have:=_e (m:=1) (s:=c_rest) (fun z hz => hcr_pos z hz);simp [hcr_sum] at this ⊢;omega
         have hatt:=_P (d:=d - c0) (m:=c0) (y0:=d) (b:=c_rest) (c:=0)
           (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
         have hres:=_a9 (_a3 (d':=d) (by omega) hatt)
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
           have:=congrArg Multiset.sum (cons_erase hb0_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_rest];omega
         have hb0_lt : b0 < d:=by
           rcases exists_mem_of_ne_zero hbr_ne with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=hbr_pos z hz;omega
         have hbr_card : b_rest.card=b.card - 1:=Multiset.card_erase_of_mem hb0_in
         have hgd' : (b_rest+{d - b0}).gcd * (b_rest.card+({d - b0} : Multiset ℕ).card - 1)≤ d - b0:=by
           have h1 : b_rest.card * (b_rest+{d - b0}).gcd≤ b_rest.sum :=
             _e (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
               (gcd_dvd (mem_add.mpr (Or.inl hz))))
           simp only [Multiset.card_singleton];rw [hbr_sum] at h1
           have : b_rest.card+1 - 1=b_rest.card:=by omega
           rw [this,mul_comm];exact h1
         have hsub:=ih (n - 1) (by omega) (d:=d - b0) (b:=b_rest) (c:={d - b0})
           (by simp [hbr_card];omega) hbr_ne (by simp) hbr_pos (by intro x hx;simp at hx;omega)
           hbr_sum (by simp) hgd'
         have hbr_le : b_rest.card+(0 : Multiset ℕ).card≤ d - b0:=by
           have:=_e (m:=1) (s:=b_rest) (fun z hz => hbr_pos z hz);simp [hbr_sum] at this ⊢;omega
         have hatt:=_P (d:=d - b0) (m:=b0) (y0:=d) (b:=b_rest) (c:=0)
           (hbpos b0 hb0_in) hb0_lt hbr_le hsub
         have hres:=_a3 (d':=d) (by omega) hatt
         rwa [cons_erase hb0_in] at hres
       ·
         have hb2 : 2≤ b.card:=by omega
         have hc2 : 2≤ c.card:=by omega
         have hcase_card2 : ∀ {b' c' : Multiset ℕ},
             b'.card=2→ 2≤ c'.card→ b'.card+c'.card=n →
             (∀ x ∈ b',0 < x)→ (∀ x ∈ c',0 < x) →
             b'.sum=d→ c'.sum=d→ (b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
             _F d b' c':=by
           intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle';rcases Multiset.card_eq_two.mp hb'2 with ⟨u1,u2,rfl⟩
           have hord : ∃ b1 b2 : ℕ,({u1,u2} : Multiset ℕ)={b1,b2}∧b1≤ b2:=by
             by_cases h12 : u1≤ u2
             · exact ⟨u1,u2,rfl,h12⟩
             · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
           rcases hord with ⟨b1,b2,hpair,hb12⟩;rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
           have hn'' : 2+c'.card=n:=by simpa using hn'
           have hle'' : 2+c'.card - 1≤ d:=by simpa using hle'
           have hc'_ne : c'≠ 0:=Multiset.card_pos.mp (by omega)
           rcases _W hc'_ne with ⟨cmax,hcmax_in,hcmax_ge⟩
           have hb1_pos : 0 < b1:=hb'pos b1 (by simp)
           have hb2_pos : 0 < b2:=hb'pos b2 (by simp)
           have hb12_sum : b1+b2=d:=by simpa using hb'sum
           by_cases hlt_max : b1 < cmax
           · set c_er:=c'.erase cmax;set c2:=(cmax - b1)::ₘc_er
             have hc2_sum : c2.sum=d - b1:=by
               have:=congrArg Multiset.sum (cons_erase hcmax_in);rw [hc'sum,Multiset.sum_cons] at this;simp only [c2,c_er,Multiset.sum_cons];omega
             have hc2_pos : ∀ z ∈ c2,0 < z:=fun z hz => by
               rcases Multiset.mem_cons.mp hz with rfl | h'
               · omega
               · exact hc'pos z (mem_of_mem_erase h')
             have hc2_card : c2.card=c'.card:=by
               simp only [c2,card_cons,c_er,Multiset.card_erase_of_mem hcmax_in,Nat.pred_eq_sub_one];omega
             have hgd2 : ({b2}+c2).gcd * (({b2} : Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
               have h1 : c2.card * ({b2}+c2).gcd≤ c2.sum :=
                 _e (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                   (gcd_dvd (mem_add.mpr (Or.inr hz))))
               simp only [Multiset.card_singleton];rw [hc2_sum] at h1
               have : 1+c2.card - 1=c2.card:=by omega
               rw [this,mul_comm];exact h1
             have hsub:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
               (by simp [hc2_card];omega) (by simp) (by simp [c2])
               (fun z hz => by simp at hz;omega) hc2_pos (by simp;omega) hc2_sum hgd2
             have hle_att : ({b2} : Multiset ℕ).card+c_er.card≤ d - b1:=by
               have h1:=_e (m:=1) (s:=c2) (fun z hz => hc2_pos z hz);simp only [mul_one,hc2_sum,c2,card_cons] at h1;simp only [Multiset.card_singleton];omega
             have hatt:=_P (d:=d - b1) (m:=b1) (y0:=cmax) (b:={b2}) (c:=c_er)
               hb1_pos hlt_max hle_att hsub
             have hres:=_a3 (d':=d) (by omega) hatt
             have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hcmax_in] at hres;exact hres
           ·
             rcases _X hc'_ne with ⟨x,hx_in,hx_le⟩;set c_er:=c'.erase x
             have hcer_ne : c_er≠ 0:=by
               intro h0;have:=congrArg Multiset.card h0;rw [Multiset.card_erase_of_mem hx_in] at this;simp at this;omega
             have hcer_pos : ∀ z ∈ c_er,0 < z:=fun z hz => hc'pos z (mem_of_mem_erase hz)
             have hcer_sum : c_er.sum=d - x:=by
               have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,Multiset.sum_cons] at this;dsimp only [c_er];omega
             have hcer_card : c_er.card=c'.card - 1:=Multiset.card_erase_of_mem hx_in
             have hx_lt_b2 : x < b2:=by
               by_contra hge
               have hxe : x=b2:=by have:=hx_le cmax hcmax_in;omega
               have hb1e : b1=b2:=by have:=hx_le cmax hcmax_in;omega
               have hcall : ∀ z ∈ c',z=b2:=fun z hz => by
                 have:=hx_le z hz;have:=hcmax_ge z hz;omega
               have hcs : c'.sum=c'.card * b2:=by
                 have h1 : c'=Multiset.replicate c'.card b2:=eq_replicate.mpr ⟨rfl,hcall⟩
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
               _at (b:={b1,b2}) (c:=c') (by simp) hc'2 (by simp;omega) hc'sum
                 (by simp at hle' ⊢;omega) (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> have:=hx_le cmax hcmax_in <;> omega) hx_le
             have htry_b2 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x→ _F d {b1,b2} c':=by
               intro hgd1
               have hsub:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=c_er)
                 (by simp [hcer_card];omega) (by simp) hcer_ne
                 (fun z hz => by simp at hz;rcases hz with rfl | rfl <;> omega) hcer_pos
                 (by simp;omega) hcer_sum (by simpa using hgd1)
               have hsub_s:=_a9 hsub;have hpair_sw : ({b1,b2 - x} : Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_P (d:=d - x) (m:=x) (y0:=b2) (b:=c_er) (c:={b1})
                 (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card];omega) hsub_s
               have hres:=_a9 (_a3 (d':=d) (by omega) hatt)
               have hbe : (b2::ₘ({b1} : Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [hbe,cons_erase hx_in] at hres;exact hres
             by_cases hgd1 : (({b1,b2 - x} : Multiset ℕ)+c_er).gcd * (2+c_er.card - 1)≤ d - x
             · exact htry_b2 hgd1
             ·
               set g1:=(({b1,b2 - x} : Multiset ℕ)+c_er).gcd;have hgd1_gt : d - x < g1 * (2+c_er.card - 1):=Nat.lt_of_not_le hgd1
               have hg1_pos : 0 < g1:=_Q (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · simp at h;rcases h with rfl | rfl <;> omega
                 · exact hcer_pos z h)
               have hg1_dvd_cer : ∀ z ∈ c_er,g1 ∣ z:=fun z hz => gcd_dvd (mem_add.mpr (Or.inr hz))
               have hg1_ge : c_er.card * g1≤ d - x:=by
                 rw [← hcer_sum];exact _e (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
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
                 have hrest:=_e (s:=c_er.erase z) (m:=g1)
                   (fun w hw => Nat.le_of_dvd (hcer_pos w (mem_of_mem_erase hw))
                     (hg1_dvd_cer w (mem_of_mem_erase hw)))
                 have hs:=congrArg Multiset.sum (cons_erase hz);have hc':=Multiset.card_erase_of_mem hz;rw [hc',Nat.pred_eq_sub_one] at hrest;rw [hcer_sum,hcer_eq_g1,Multiset.sum_cons] at hs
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
                   rw [← hcer_sum];exact _e (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                 have hg2_dvd_sum : g2 ∣ d - x:=by
                   have h1 : g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have h2' : g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                   have : d - x=b2+(b1 - x):=by omega
                   rw [this];exact Nat.dvd_add h1 h2'
                 rcases hg2_dvd_sum with ⟨q,hq⟩
                 have hg2_pos : 0 < g2:=_Q (by simp) (fun z hz => by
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
               have hsub_s:=_a9 hsub;have hpair_sw : ({b2,b1 - x} : Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [hpair_sw] at hsub_s
               have hatt:=_P (d:=d - x) (m:=x) (y0:=b1) (b:=c_er) (c:={b2})
                 (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card];omega) hsub_s
               have hres:=_a9 (_a3 (d':=d) (by omega) hatt)
               have hbe : (b1::ₘ({b2} : Multiset ℕ))={b1,b2}:=rfl;rw [hbe,cons_erase hx_in] at hres;exact hres
         by_cases hb2' : b.card=2
         · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
         · by_cases hc2' : c.card=2
           · exact _a9 (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
               (by rwa [add_comm]) (by omega))
           · have hb3 : 3≤ b.card:=by omega
             have hc3 : 3≤ c.card:=by omega
             rcases _X hb0 with ⟨xb,hxb_in,hxb_le⟩;rcases _X hc0 with ⟨xc,hxc_in,hxc_le⟩;rcases _W hc0 with ⟨yc,hyc_in,hyc_ge⟩;rcases _W hb0 with ⟨yb,hyb_in,hyb_ge⟩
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
                 have h1' : b=Multiset.replicate b.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inl hz))⟩
                 conv_lhs => rw [h1'];simp
               have hcs : c.sum=c.card:=by
                 have h1' : c=Multiset.replicate c.card 1:=eq_replicate.mpr ⟨rfl,fun z hz => hxb1 ▸ hall z (mem_add.mpr (Or.inr hz))⟩
                 conv_lhs => rw [h1'];simp
               omega
             by_cases hside : xb≤ xc∧xb < yc
             · rcases _aD hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                   hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                 ⟨y,hy_in,hxb_lty,hgd_next⟩
               set b_er:=b.erase xb;set c_er:=c.erase y
               have hber_sum : b_er.sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hxb_in);rw [hbsum,Multiset.sum_cons] at this;dsimp only [b_er];omega
               have hcer_sum : ((y - xb)::ₘc_er).sum=d - xb:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
               have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hxb_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxb_gap : xb≤ d+2 - (b.card+c.card) :=
                 _at hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xb) (b:=b_er) (c:=(y - xb)::ₘc_er)
                 (by simp [hber_card,hcer_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hbpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h';omega;exact hcpos z (mem_of_mem_erase h'))
                 hber_sum hcer_sum (by simpa [hber_card,hcer_card,(by omega : b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
               have hatt:=_P (d:=d - xb) (m:=xb) (y0:=y) (b:=b_er) (c:=c_er)
                 (hbpos xb hxb_in) hxb_lty (by omega) hsub
               have hxb_le_d : xb≤ d:=hbsum ▸ le_sum_of_mem hxb_in
               have hres:=_a3 (d':=d) (by omega) hatt
               rw [cons_erase hxb_in,cons_erase hy_in] at hres;exact hres
             · have hside2 : xc≤ xb∧xc < yb:=by
                 have h1 : xb≤ yb:=hxb_le yb hyb_in;have h2 : xc≤ yc:=hxc_le yc hyc_in
                 by_cases hle' : xb≤ xc
                 · have : yc≤ xb:=by omega
                   omega
                 · omega
               rcases _aD hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                   hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                 ⟨y,hy_in,hxc_lty,hgd_next⟩
               set c_er:=c.erase xc;set b_er:=b.erase y
               have hcer_sum : c_er.sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hxc_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_er];omega
               have hber_sum : ((y - xc)::ₘb_er).sum=d - xc:=by
                 have:=congrArg Multiset.sum (cons_erase hy_in);rw [hbsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,b_er];omega
               have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hxc_in;have hber_card : b_er.card=b.card - 1:=Multiset.card_erase_of_mem hy_in
               have hxc_gap : xc≤ d+2 - (c.card+b.card) :=
                 _at hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
               have hsub:=ih (n - 1) (by omega) (d:=d - xc) (b:=c_er) (c:=(y - xc)::ₘb_er)
                 (by simp [hcer_card,hber_card];omega)
                 (Multiset.card_pos.mp (by omega)) (by simp)
                 (fun z hz => hcpos z (mem_of_mem_erase hz))
                 (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h';omega;exact hbpos z (mem_of_mem_erase h'))
                 hcer_sum hber_sum (by simpa [hcer_card,hber_card,(by omega : c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
               have hatt:=_P (d:=d - xc) (m:=xc) (y0:=y) (b:=c_er) (c:=b_er)
                 (hcpos xc hxc_in) hxc_lty (by omega) hsub
               have hxc_le_d : xc≤ d:=hcsum ▸ le_sum_of_mem hxc_in
               have hres:=_a9 (_a3 (d':=d) (by omega) hatt)
               rw [cons_erase hxc_in,cons_erase hy_in] at hres;exact hres
   intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
   have hbc_ne : b+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this;exact hb0 this.1
   have hbc_pos : ∀ x ∈ b+c,0 < x:=fun x hx => by
     rcases mem_add.mp hx with h | h;exact hbpos x h;exact hcpos x h
   have hg_pos : 0 < (b+c).gcd:=_Q hbc_ne hbc_pos
   have hd_pos : 1≤ d:=by
     rcases exists_mem_of_ne_zero hb0 with ⟨x,hx⟩;have h1 : x≤ b.sum:=le_sum_of_mem hx;have:=hbpos x hx;omega
   set g:=(b+c).gcd;have hgb : ∀ x ∈ b,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inl hx));have hgc : ∀ x ∈ c,g ∣ x:=fun x hx => gcd_dvd (mem_add.mpr (Or.inr hx));have hdb:=_aI hg_pos hgb;have hdc:=_aI hg_pos hgc
   have hdg : g ∣ d:=by rw [← hbsum];exact ⟨(b.map (· / g)).sum,by rw [← hdb.2,mul_comm]⟩
   set b':=b.map (· / g);set c':=c.map (· / g);set d':=d / g
   have hb'sum : b'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,hbsum,Nat.div_mul_cancel hdg]
   have hc'sum : c'.sum=d':=by
     apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
   have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
     rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
   have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
     rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
   have hg'_eq1 : (b'+c').gcd=1:=by
     apply Nat.eq_one_of_dvd_one
     have hdvd_all : ∀ x ∈ b+c,g * (b'+c').gcd ∣ x:=by
       intro x hx;have hgx : g ∣ x:=gcd_dvd hx
       have hx_in : x / g ∈ b'+c':=by
         rcases mem_add.mp hx with h | h
         · exact mem_add.mpr (Or.inl (mem_map_of_mem _ h))
         · exact mem_add.mpr (Or.inr (mem_map_of_mem _ h))
       have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
       rwa [Nat.mul_div_cancel' hgx] at h3
     have h5 : g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (dvd_gcd.mpr hdvd_all)
     have hpos' : 0 < (b'+c').gcd:=_Q (by simp [b',c',hb0]) (fun y hy => by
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
   have hinf:=_c4 hd'_pos hg_pos ht';rw [hdb.1,hdc.1] at hinf;exact _a3 (Nat.div_mul_cancel hdg) hinf

private def _D (d : ℕ) (b c : Multiset ℕ) (w : ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (g u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   oL x g=b.card+c.card - 1 ∧
   fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=w∧oL x (y u)=1 ∧
   (∀ v : Fin d,∃ e : Fin d,y.SameCycle v e∧x.SameCycle g (y e)) ∧
   (∀ v : Fin d,∃ e : Fin d,z.SameCycle v e∧x.SameCycle g (y e))

private lemma _Y {d d' : ℕ} (h : d=d') {b c : Multiset ℕ} {w : ℕ}
   (ht : _D d b c w) : _D d' b c w:=by
 subst h;exact ht

private lemma _bn {d g w0 : ℕ} {b c : Multiset ℕ}
   (_hd : 1≤ d) (hg2 : 2≤ g) (hw0 : w0 ∈ b)
   (ht : _F d b c) :
   _D (d * g) (b.map (g * ·)) (c.map (g * ·)) (g * w0):=by
 have hg : 1≤ g:=by omega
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
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot0,_T,hkl]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot_glast,_x,hkz] }
 let Zp : Perm (Fin d × Fin g) :=
   { toFun:=fun p => if h : 0 < p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,glast)
     invFun:=fun p => if h : p.2.val+1 < g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : 0 < k.val
       · have hlt : k.val - 1+1 < g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos hlt];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have hkz : k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg hnot_glast,_T,hkz]
     right_inv:=fun ⟨e,k⟩ => by
       dsimp only
       by_cases hk : k.val+1 < g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have hkl : k=glast:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg hnot0,_x,hkl] }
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hYp_g,_x]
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
     rw [h1,zpow_add,Perm.mul_apply,ih,h2,zpow_add,zpow_neg_one,Perm.mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,hZp_g,_x]
 have hYp_sc_k : ∀ (e : Fin d) (k : Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using hYp_pow e k.val k.isLt⟩
 have hZp_sc_k : ∀ (e : Fin d) (k : Fin g),Zp.SameCycle (e,glast) (e,k):=fun e k =>
   ⟨((g - 1 - k.val : ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=hZp_pow_down e (g - 1 - k.val) (by omega)
     have heq : (⟨g - 1 - (g - 1 - k.val),by omega⟩ : Fin g)=k :=
       Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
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
     exact ⟨q,congrArg Prod.fst hm⟩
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
   rw [_z hXYZ'];have htr_yz:=(_z hxyz).mp htr;let G:=Subgroup.closure ({Y,Z} : Set (Perm (Fin (d * g))))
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
   · intro a ha;rw [_l] at ha ⊢
     exact (hsc_congr P u (φ.symm a)).mp (by simpa using ha)
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_l,hsc_congr];exact _l.mp hv
 have hoL_Y : ∀ (e : Fin d) (k : Fin g),oL Yp (e,k)=g * oL y e:=by
   intro e k
   have horb : _E Yp (e,k)=_E y e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_l,hYp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_Z : ∀ (e : Fin d) (k : Fin g),oL Zp (e,k)=g * oL z e:=by
   intro e k
   have horb : _E Zp (e,k)=_E z e ×ˢ Finset.univ:=by
     ext ⟨e',k'⟩;simp [_l,hZp_sc_iff]
   rw [oL,horb,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have hoL_X0 : ∀ e : Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _ => p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_l,hXp_sc0] at h;exact _l.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 heq;rw [_l,hXp_sc0] at h1 h2;exact Prod.ext heq (h1.1.trans h2.1.symm)
   · intro e' he';exact ⟨(e',z0),_l.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl,_l.mp he'⟩),rfl⟩
 have hoL_Xk : ∀ (e : Fin d) (k : Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_H Xp (e,k)).mpr (hXp_fix e k hk)
 have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
     (∀ e k,oL P (e,k)=g * oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p hoL_P
   classical
   ext m
   by_cases hm0 : m=0
   · subst hm0
     have h1 : (fullCycleType (Φ P)).count 0=0:=Multiset.count_eq_zero.mpr (fun h => by
       rcases _f h with ⟨u,hu⟩;exact (_bC _ u).ne' hu)
     have h2 : ((fullCycleType p).map (g * ·)).count 0=0:=Multiset.count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,hq,h0⟩;rcases _f hq with ⟨u,hu⟩;have hq_pos : 0 < q:=hu ▸ _bC p u
       exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
     rw [h1,h2]
   have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_t]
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
     rw [hfilt,card_product,card_univ,Fintype.card_fin,← _t]
     have hcnt : ((fullCycleType p).map (g * ·)).count (g * q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
         (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [hcnt];ring
   · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1=m) = ∅ := by
       rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact hdvd ⟨oL p e,h.symm⟩
     have hcnt0 : ((fullCycleType p).map (g * ·)).count m=0:=Multiset.count_eq_zero.mpr (fun h => by
       rcases Multiset.mem_map.mp h with ⟨q,_,hq⟩;exact hdvd ⟨q,hq.symm⟩)
     rw [hemp,Finset.card_empty,hcnt0,mul_zero]
 have hfx' : fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d * g - (b.card+c.card - 1)) 1:=by
   classical
   have hX_add : fullCycleType X=fullCycleType x+Multiset.replicate (d * (g - 1)) 1:=by
     ext m
     by_cases hm0 : m=0
     · subst hm0
       have h1 : (fullCycleType X).count 0=0:=Multiset.count_eq_zero.mpr (fun h => by
         rcases _f h with ⟨u,hu⟩;exact (_bC _ u).ne' hu)
       have h2 : (fullCycleType x+Multiset.replicate (d * (g - 1)) 1).count 0=0:=by
         simp only [count_add,Multiset.count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact Multiset.count_eq_zero.mpr (fun h => by
           rcases _f h with ⟨u,hu⟩;exact (_bC _ u).ne' hu)
       rw [h1,h2]
     have hm_pos : 0 < m:=Nat.pos_of_ne_zero hm0;apply Nat.eq_of_mul_eq_mul_left hm_pos;rw [_t,count_add,mul_add,_t]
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
         simp only [Finset.mem_filter,mem_univ,true_and,mem_union,mem_product,
           Finset.mem_singleton,Finset.mem_erase]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk]
       rw [hpart,Finset.card_union_of_disjoint,card_product,card_product,
         Finset.card_singleton,mul_one,card_univ,Fintype.card_fin,
         Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
         Multiset.count_replicate_self,one_mul]
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [mem_product,Finset.mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u=m) =
           (Finset.univ.filter (fun e : Fin d => oL x e=m)) ×ˢ ({z0} : Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [Finset.mem_filter,mem_univ,true_and,mem_product,Finset.mem_singleton]
         by_cases hk : k=z0
         · subst hk;simp [hoL_X0]
         · simp [hk,hoL_Xk e k hk,Ne.symm hm1]
       rw [hfilt,card_product,Finset.card_singleton,mul_one,Multiset.count_replicate,
         if_neg (Ne.symm hm1),mul_zero,add_zero]
   rw [hX_add,hfx,cons_add,← Multiset.replicate_add]
   congr 1
   have hkd : b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum hfx
     have hsumx : (fullCycleType x).sum=d:=by
       simp only [fullCycleType,sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one];have:=_au x;omega
     rw [hsumx] at h1;simp only [Multiset.sum_cons,Multiset.sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have : d - (b.card+c.card - 1)+d * (g - 1)=d * g - (b.card+c.card - 1):=by
     have hdg : d+d * (g - 1)=d * g:=by
       calc d+d * (g - 1)=d * 1+d * (g - 1):=by ring
         _=d * (1+(g - 1)):=by rw [← Nat.mul_add]
         _=d * g:=by congr 1;omega
     omega
   rw [this]
 have hcard_map : (b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 have hmem_w0 : w0 ∈ fullCycleType y:=by rw [hfy];exact hw0
 rcases _f hmem_w0 with ⟨e0,he0⟩
 have hYu : oL Y (φ (e0,z0))=g * w0:=by
   rw [show Y = Φ Yp from rfl,hoL_congr,hoL_Y,he0]
 have hzu : oL X (Y (φ (e0,z0)))=1:=by
   have hlt1 : z0.val+1 < g:=by change 0+1 < g;omega
   have hY_eq : Y (φ (e0,z0)) = φ (e0,⟨1,hlt1⟩):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h : z0.val+1 < g then (e0,⟨z0.val+1,h⟩) else (y e0,z0))=_;rw [dif_pos hlt1]
   rw [hY_eq,show X = Φ Xp from rfl,hoL_congr]
   exact hoL_Xk e0 ⟨1,hlt1⟩ (fun h => by have:=congrArg Fin.val h;change 1=0 at this;omega)
 refine ⟨X,Y,Z,φ (gf,z0),φ (e0,z0),hXYZ',htr',?_,?_,?_,?_,hYu,hzu,?_,?_⟩
 · rw [hcard_map,show X = Φ Xp from rfl,hoL_congr,hoL_X0,hgoL]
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

private lemma _bm (r : ℕ) :
   ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
   k≤ d →
   (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     oL y u0=s1∧oL x (y u0)=1∧y.SameCycle u u0 ∧
     (∀ v : Fin d,∃ w : Fin d,y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin d,∃ w : Fin d,z.SameCycle v w∧x.SameCycle g (y w))) →
   ∃ (x y z : Perm (Fin (d+r))) (g u u0 : Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     oL y u0=s1+r∧oL x (y u0)=1∧y.SameCycle u u0 ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w)) ∧
     (∀ v : Fin (d+r),∃ w : Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero =>
   intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 b c hk h
   rcases ih hk h with ⟨x,y,z,g,u,u0,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyu0,hxu0,
     hyuu0,hyf,hzf⟩
   rcases _bw hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x1:=t * _i x * t;let y1:=t * _i y;let z1:=_i z * t;let g1:=t g.succ
   have hsc_x1 : ∀ a b : Fin (d+r+1),x1.SameCycle a b↔(_i x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x1=t * _i x * t⁻¹ := by simp [x1,t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _i x * t⁻¹) ^ n=t * (_i x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _i x * t⁻¹) ^ n=t * (_i x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hoL_x1 : ∀ a : Fin (d+r),oL x1 (t a.succ)=oL x a:=by
     intro a
     have hcard : (_E x1 (t a.succ)).card=(_E (_i x) a.succ).card:=by
       refine card_bij (fun v _ => t v) ?_ ?_ ?_
       · intro v hv;rw [_l] at hv ⊢;rw [hsc_x1] at hv;simpa [t] using hv
       · intro v1 _ v2 _ hv;exact t.injective hv
       · intro v hv;rw [_l] at hv
         refine ⟨t v,?_,by simp [t]⟩
         rw [_l,hsc_x1];simpa [t] using hv
     rw [oL,hcard,← oL,_p]
   have hfx1' : fullCycleType x1=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     rw [hfx1,hfx]
     have hrep : Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy1' : fullCycleType y1=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy1
     have h2 : fullCycleType y1+{s1+r}=((s1+(r+1))::ₘb)+{s1+r}:=by
       rw [hfy1,show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h2
   have hfz1' : fullCycleType z1=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz1
     have h2 : fullCycleType z1+{s2+r}=((s2+(r+1))::ₘc)+{s2+r}:=by
       rw [hfz1,show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h2
   have hy_face_lift : ∀ e : Fin (d+r),x.SameCycle g (y e)→ x1.SameCycle g1 (y1 e.succ):=by
     intro e he;rw [hsc_x1]
     have h1 : t g1=g.succ:=by simp [g1,t]
     have h2 : t (y1 e.succ)=(y e).succ:=by simp [y1,t,_m]
     rw [h1,h2,_Z];exact he
   have h0_y : y1.SameCycle 0 u.succ:=⟨1,by simp [y1,t,_s]⟩
   have h0_z : z1.SameCycle u.succ 0:=⟨1,by simp [z1,t,_s]⟩
   have hx_u0_oL : oL x1 (y1 u0.succ)=1:=by
     have hy1_eq : y1 u0.succ=t (y u0).succ:=by simp [y1,_m]
     rw [hy1_eq,hoL_x1,hxu0]
   refine ⟨x1,y1,z1,g1,u.succ,u0.succ,hxyz1,htr1,by rw [hoL_x1,hgoL],hfx1',hfy1',hfz1',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,
     by rw [(hy_sc u0 hyuu0).1,hyu0];omega,
     hx_u0_oL,(_j y u u u0).mpr hyuu0,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_y.trans ((_j y u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hyf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_j y u e w).mpr hw1,hy_face_lift w hw2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨w,hw1,hw2⟩;exact ⟨w.succ,h0_z.symm.trans ((_b z u u w).mpr hw1),hy_face_lift w hw2⟩
     · rcases hzf e with ⟨w,hw1,hw2⟩;exact ⟨w.succ,(_b z u e w).mpr hw1,hy_face_lift w hw2⟩

private lemma _V {d w y0 : ℕ} {b c : Multiset ℕ}
   (hw : 2≤ w) (hwy : w < y0) (hk_le : b.card+c.card≤ d)
   (ht : _F d b ((y0 - w)::ₘc)) :
   _D (d+w) (w::ₘb) (y0::ₘc) w:=by
 rcases ht with ⟨x,y,z,g,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
 have hmem : y0 - w ∈ fullCycleType z:=by rw [hfz];exact Multiset.mem_cons_self _ _
 rcases _f hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - w:=by rw [← _d hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+((y0 - w)::ₘc).card - 1:=by
   rw [← _d hu_face,hgoL]
 rcases _bK hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,_,_,_,_⟩;let x1:=_i x * swap (y u).succ (0 : Fin (d+1));let y1:=_i y;let z1:=swap u.succ (0 : Fin (d+1)) * _i z;let g1 : Fin (d+1):=g.succ
 have hL : b.card+((y0 - w)::ₘc).card - 1=b.card+c.card:=by simp
 rw [hL] at hfx hgoL hxu_oL
 have hg1_oL : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_b x (y u) g (y u)).mpr hu_face
   rw [_d hsc_gu,_K (_i x) (_a x (y u)),
     _p,_v,hxu_oL]
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL] at hfx1
   have hsub : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
   have h2 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1,hsub];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1' : fullCycleType z1=(y0 - w+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h2 : fullCycleType z1+{y0 - w}=((y0 - w+1)::ₘc)+{y0 - w}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hz0' : oL z1 0=y0 - w+1:=by rw [hz0,hu_oL]
 have hx1_g0 : x1.SameCycle g1 0:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_b x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_s]⟩
 have hyf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),y1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,by simpa [y1,_s] using hx1_g0⟩ (fun e => ?_) v
   rcases hyf e with ⟨w0,hw1,hw2⟩
   exact ⟨w0.succ,(_Z y e w0).mpr hw1,
     by simpa [y1,_m] using (_b x (y u) g (y w0)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),z1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,by simpa [y1,_s] using hx1_g0⟩ (fun e => ?_) v
   rcases hzf e with ⟨w0,hw1,hw2⟩
   exact ⟨w0.succ,(_j z u e w0).mpr hw1,
     by simpa [y1,_m] using (_b x (y u) g (y w0)).mpr hw2⟩

 rcases _bw hxyz1 htr1 (0 : Fin (d+1)) with
   ⟨hxyz2,htr2,hfx2,hfy2,hfz2,_,hy2_sc,_,hz2_sc⟩
 let t2:=swap (0 : Fin (d+1)).succ (0 : Fin (d+1+1));let x2:=t2 * _i x1 * t2;let y2:=t2 * _i y1;let z2:=_i z1 * t2;let g2:=t2 g1.succ
 have hsc_x2 : ∀ a b : Fin (d+1+1),x2.SameCycle a b↔(_i x1).SameCycle (t2 a) (t2 b):=by
   intro a b
   have hconj : x2=t2 * _i x1 * t2⁻¹ := by simp [x2,t2]
   rw [hconj];constructor
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;have h1 : (t2 * _i x1 * t2⁻¹) ^ n=t2 * (_i x1) ^ n * t2⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t2 hn
     have hti : t2⁻¹ a=t2 a:=by simp [t2]
     rw [hti] at h2;simpa [t2] using h2
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;have h1 : (t2 * _i x1 * t2⁻¹) ^ n=t2 * (_i x1) ^ n * t2⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
     have hti : t2⁻¹ a=t2 a:=by simp [t2]
     rw [hti,hn];simp [t2]
 have hoL_x2 : ∀ a : Fin (d+1),oL x2 (t2 a.succ)=oL x1 a:=by
   intro a
   have hcard : (_E x2 (t2 a.succ)).card=(_E (_i x1) a.succ).card:=by
     refine card_bij (fun v _ => t2 v) ?_ ?_ ?_
     · intro v hv;rw [_l] at hv ⊢;rw [hsc_x2] at hv;simpa [t2] using hv
     · intro v1 _ v2 _ hv;exact t2.injective hv
     · intro v hv;rw [_l] at hv
       refine ⟨t2 v,?_,by simp [t2]⟩
       rw [_l,hsc_x2];simpa [t2] using hv
   rw [oL,hcard,← oL,_p]
 have hx2_fix_y20 : oL x2 (y2 0)=1:=by
   have hy20_eq : y2 0=(0 : Fin (d+1)).succ:=by simp [y2,t2,_s]
   rw [hy20_eq]
   exact (_H x2 _).mpr (by simp [x2,t2,_s])
 have hfx2' : fullCycleType x2 =
     (b.card+c.card+1)::ₘMultiset.replicate (d+1+1 - (b.card+c.card+1)) 1:=by
   rw [hfx2,hfx1']
   have hrep : Multiset.replicate (d+1 - (b.card+c.card+1)) 1+{1} =
       Multiset.replicate (d+1+1 - (b.card+c.card+1)) 1:=by
     rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
   rw [cons_add,hrep]
 have hfy2' : fullCycleType y2=2::ₘb:=by
   rw [hfy1',hy0] at hfy2
   have h2 : fullCycleType y2+{1}=(2::ₘb)+{1}:=by
     rw [hfy2];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz2' : fullCycleType z2=(y0 - w+2)::ₘc:=by
   rw [hfz1',hz0'] at hfz2
   have h2 : fullCycleType z2+{y0 - w+1}=((y0 - w+2)::ₘc)+{y0 - w+1}:=by
     rw [hfz2,show y0 - w+1+1=y0 - w+2 by omega]
     simp only [← singleton_add];abel
   exact add_right_cancel h2
 have h0_y2 : y2.SameCycle 0 (0 : Fin (d+1)).succ:=⟨1,by simp [y2,t2,_s]⟩
 have h0_z2 : z2.SameCycle (0 : Fin (d+1)).succ 0:=⟨1,by simp [z2,t2,_s]⟩
 have hy2_0' : oL y2 0=2:=by
   rw [_d h0_y2,(hy2_sc 0 (SameCycle.refl _ _)).1,hy0]
 have hz2_0' : oL z2 0=y0 - w+2:=by
   rw [← _d h0_z2,(hz2_sc 0 (SameCycle.refl _ _)).1,hz0']
 have hy2_face_lift : ∀ e : Fin (d+1),x1.SameCycle g1 (y1 e)→ x2.SameCycle g2 (y2 e.succ):=by
   intro e he;rw [hsc_x2]
   have h1 : t2 g2=g1.succ:=by simp [g2,t2]
   have h2 : t2 (y2 e.succ)=(y1 e).succ:=by simp [y2,t2,_m]
   rw [h1,h2,_Z];exact he
 have hyf2 : ∀ v : Fin (d+1+1),∃ e : Fin (d+1+1),y2.SameCycle v e∧x2.SameCycle g2 (y2 e):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · rcases hyf1 0 with ⟨w0,hw1,hw2⟩;exact ⟨w0.succ,h0_y2.trans ((_j y1 0 0 w0).mpr hw1),hy2_face_lift w0 hw2⟩
   · rcases hyf1 e with ⟨w0,hw1,hw2⟩;exact ⟨w0.succ,(_j y1 0 e w0).mpr hw1,hy2_face_lift w0 hw2⟩
 have hzf2 : ∀ v : Fin (d+1+1),∃ e : Fin (d+1+1),z2.SameCycle v e∧x2.SameCycle g2 (y2 e):=by
   intro v
   refine Fin.cases ?_ (fun e => ?_) v
   · rcases hzf1 0 with ⟨w0,hw1,hw2⟩;exact ⟨w0.succ,h0_z2.symm.trans ((_b z1 0 0 w0).mpr hw1),hy2_face_lift w0 hw2⟩
   · rcases hzf1 e with ⟨w0,hw1,hw2⟩;exact ⟨w0.succ,(_b z1 0 e w0).mpr hw1,hy2_face_lift w0 hw2⟩
 rcases _bm (w - 2) (by omega : b.card+c.card+1≤ d+1+1)
   ⟨x2,y2,z2,g2,0,0,hxyz2,htr2,by rw [hoL_x2,hg1_oL],hfx2',hfy2',hfz2',
     hy2_0',hz2_0',hy2_0',hx2_fix_y20,SameCycle.refl _ _,hyf2,hzf2⟩ with
   ⟨xf,yf,zf,gf,_,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,_,_,hyuf,hxuf,_,hyff,hzff⟩
 have hdim : d+1+1+(w - 2)=d+w:=by omega
 have hcard : (w::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by
   simp only [card_cons];omega
 have hw_eq : 2+(w - 2)=w:=by omega
 have hy0_eq : y0 - w+2+(w - 2)=y0:=by omega
 rw [hw_eq] at hfyf hyuf;rw [hy0_eq] at hfzf;rw [← hcard] at hgfoL hfxf;exact _Y hdim ⟨xf,yf,zf,gf,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,hyuf,hxuf,hyff,hzff⟩

private lemma _ay (r : ℕ) :
   ∀ {d k s1 s2 w : ℕ} {b c : Multiset ℕ},
   k≤ d →
   (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d - k) 1 ∧
     fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc ∧
     oL y u=s1∧oL z u=s2 ∧
     oL y u0=w∧oL x (y u0)=1 ∧ ¬ y.SameCycle u u0 ∧
     (∀ v : Fin d,∃ e : Fin d,y.SameCycle v e∧x.SameCycle g (y e)) ∧
     (∀ v : Fin d,∃ e : Fin d,z.SameCycle v e∧x.SameCycle g (y e))) →
   ∃ (x y z : Perm (Fin (d+r))) (g u u0 : Fin (d+r)),
     x * y * z=1∧Transitive x y z ∧
     oL x g=k ∧
     fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1 ∧
     fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc ∧
     oL y u=s1+r∧oL z u=s2+r ∧
     oL y u0=w∧oL x (y u0)=1 ∧ ¬ y.SameCycle u u0 ∧
     (∀ v : Fin (d+r),∃ e : Fin (d+r),y.SameCycle v e∧x.SameCycle g (y e)) ∧
     (∀ v : Fin (d+r),∃ e : Fin (d+r),z.SameCycle v e∧x.SameCycle g (y e)):=by
 induction r with
 | zero =>
   intro d k s1 s2 w b c _ h;simpa using h
 | succ r ih =>
   intro d k s1 s2 w b c hk h
   rcases ih hk h with ⟨x,y,z,g,u,u0,hxyz,htr,hgoL,hfx,hfy,hfz,hyu,hzu,hyu0,hxu0,
     hne_sc,hyf,hzf⟩
   rcases _bw hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy_other1,hy_sc,_,hz_sc⟩;let t:=swap u.succ (0 : Fin (d+r+1));let x1:=t * _i x * t;let y1:=t * _i y;let z1:=_i z * t;let g1:=t g.succ
   have hsc_x1 : ∀ a b : Fin (d+r+1),x1.SameCycle a b↔(_i x).SameCycle (t a) (t b):=by
     intro a b
     have hconj : x1=t * _i x * t⁻¹ := by simp [x1,t]
     rw [hconj];constructor
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _i x * t⁻¹) ^ n=t * (_i x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply] at hn;have h2:=congrArg t hn
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti] at h2;simpa [t] using h2
     · rintro ⟨n,hn⟩
       refine ⟨n,?_⟩;have h1 : (t * _i x * t⁻¹) ^ n=t * (_i x) ^ n * t⁻¹ := conj_zpow;rw [h1,Perm.mul_apply,Perm.mul_apply]
       have hti : t⁻¹ a=t a:=by simp [t]
       rw [hti,hn];simp [t]
   have hoL_x1 : ∀ a : Fin (d+r),oL x1 (t a.succ)=oL x a:=by
     intro a
     have hcard : (_E x1 (t a.succ)).card=(_E (_i x) a.succ).card:=by
       refine card_bij (fun v _ => t v) ?_ ?_ ?_
       · intro v hv;rw [_l] at hv ⊢;rw [hsc_x1] at hv;simpa [t] using hv
       · intro v1 _ v2 _ hv;exact t.injective hv
       · intro v hv;rw [_l] at hv
         refine ⟨t v,?_,by simp [t]⟩
         rw [_l,hsc_x1];simpa [t] using hv
     rw [oL,hcard,← oL,_p]
   have hfx1' : fullCycleType x1=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
     rw [hfx1,hfx]
     have hrep : Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by
       rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
     rw [cons_add,hrep]
   have hfy1' : fullCycleType y1=(s1+(r+1))::ₘb:=by
     rw [hfy,hyu] at hfy1
     have h2 : fullCycleType y1+{s1+r}=((s1+(r+1))::ₘb)+{s1+r}:=by
       rw [hfy1,show s1+r+1=s1+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h2
   have hfz1' : fullCycleType z1=(s2+(r+1))::ₘc:=by
     rw [hfz,hzu] at hfz1
     have h2 : fullCycleType z1+{s2+r}=((s2+(r+1))::ₘc)+{s2+r}:=by
       rw [hfz1,show s2+r+1=s2+(r+1) by omega]
       simp only [← singleton_add];abel
     exact add_right_cancel h2
   have hy_face_lift : ∀ e : Fin (d+r),x.SameCycle g (y e)→ x1.SameCycle g1 (y1 e.succ):=by
     intro e he;rw [hsc_x1]
     have h1 : t g1=g.succ:=by simp [g1,t]
     have h2 : t (y1 e.succ)=(y e).succ:=by simp [y1,t,_m]
     rw [h1,h2,_Z];exact he
   have h0_y : y1.SameCycle 0 u.succ:=⟨1,by simp [y1,t,_s]⟩
   have h0_z : z1.SameCycle u.succ 0:=⟨1,by simp [z1,t,_s]⟩
   have hx_u0_oL : oL x1 (y1 u0.succ)=1:=by
     have hy1_eq : y1 u0.succ=t (y u0).succ:=by simp [y1,_m]
     rw [hy1_eq,hoL_x1,hxu0]
   refine ⟨x1,y1,z1,g1,u.succ,u0.succ,hxyz1,htr1,by rw [hoL_x1,hgoL],hfx1',hfy1',hfz1',
     by rw [(hy_sc u (SameCycle.refl _ _)).1,hyu];omega,
     by rw [(hz_sc u (SameCycle.refl _ _)).1,hzu];omega,
     by rw [(hy_other1 u0 hne_sc).1,hyu0],hx_u0_oL,(hy_other1 u0 hne_sc).2,?_,?_⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hyf u with ⟨e0,he1,he2⟩;exact ⟨e0.succ,h0_y.trans ((_j y u u e0).mpr he1),hy_face_lift e0 he2⟩
     · rcases hyf e with ⟨e0,he1,he2⟩;exact ⟨e0.succ,(_j y u e e0).mpr he1,hy_face_lift e0 he2⟩
   · intro v
     refine Fin.cases ?_ (fun e => ?_) v
     · rcases hzf u with ⟨e0,he1,he2⟩;exact ⟨e0.succ,h0_z.symm.trans ((_b z u u e0).mpr he1),hy_face_lift e0 he2⟩
     · rcases hzf e with ⟨e0,he1,he2⟩;exact ⟨e0.succ,(_b z u e e0).mpr he1,hy_face_lift e0 he2⟩

private lemma _aB {d m y0 w : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmy : m < y0) (hL2 : 2≤ b.card+c.card) (hk_le : b.card+c.card≤ d)
   (ht : _D d b ((y0 - m)::ₘc) w) :
   _D (d+m) (m::ₘb) (y0::ₘc) w:=by
 rcases ht with ⟨x,y,z,g,ud,hxyz,htr,hgoL,hfx,hfy,hfz,hyud,hxud,hyf,hzf⟩
 have hL : b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 rw [hL] at hfx hgoL
 have hmem : y0 - m ∈ fullCycleType z:=by rw [hfz];exact Multiset.mem_cons_self _ _
 rcases _f hmem with ⟨u0,hu0⟩;rcases hzf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL z u=y0 - m:=by rw [← _d hu_sc,hu0]
 have hxu_oL : oL x (y u)=b.card+c.card:=by rw [← _d hu_face,hgoL]
 rcases _bK hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,_,_,_,hy_sc1⟩;let x1:=_i x * swap (y u).succ (0 : Fin (d+1));let y1:=_i y;let z1:=swap u.succ (0 : Fin (d+1)) * _i z;let g1 : Fin (d+1):=g.succ
 have hg1_oL : oL x1 g1=b.card+c.card+1:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_b x (y u) g (y u)).mpr hu_face
   rw [_d hsc_gu,_K (_i x) (_a x (y u)),
     _p,_v,hxu_oL]
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL] at hfx1
   have hsub : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
   have h2 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1,hsub];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=1::ₘb:=by
   rw [hfy1,hfy,add_comm,singleton_add]
 have hfz1' : fullCycleType z1=(y0 - m+1)::ₘc:=by
   rw [hfz,hu_oL] at hfz1
   have h2 : fullCycleType z1+{y0 - m}=((y0 - m+1)::ₘc)+{y0 - m}:=by
     rw [hfz1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hz0' : oL z1 0=y0 - m+1:=by rw [hz0,hu_oL]
 have hx1_g0 : x1.SameCycle g1 0:=by
   have hsc_gu : x1.SameCycle g1 (y u).succ:=(_b x (y u) g (y u)).mpr hu_face
   exact hsc_gu.trans ⟨1,by simp [x1,_s]⟩
 have hne_x : ¬ x.SameCycle (y u) (y ud):=fun h => by
   have:=_d h;omega
 have hx1_ud : oL x1 (y1 ud.succ)=1:=by
   have hy1ud : y1 ud.succ=(y ud).succ:=_m y ud;rw [hy1ud]
   have hna : ¬ (_i x).SameCycle (y u).succ (y ud).succ:=fun h =>
     hne_x ((_h x _ _).mp h)
   have hnb : ¬ (_i x).SameCycle (0 : Fin (d+1)) (y ud).succ:=fun h =>
     _a x (y ud) h.symm
   rw [_L (_i x) hna hnb,_p,hxud]
 have hy1_ud : oL y1 ud.succ=w:=by rw [(hy_sc1 ud).1,hyud]
 have hy1_ne0 : ¬ y1.SameCycle 0 ud.succ:=fun h => _a y ud h.symm
 have hyf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),y1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,by simpa [y1,_s] using hx1_g0⟩ (fun e => ?_) v
   rcases hyf e with ⟨w0,hw1,hw2⟩
   exact ⟨w0.succ,(_Z y e w0).mpr hw1,
     by simpa [y1,_m] using (_b x (y u) g (y w0)).mpr hw2⟩
 have hzf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),z1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,by simpa [y1,_s] using hx1_g0⟩ (fun e => ?_) v
   rcases hzf e with ⟨w0,hw1,hw2⟩
   exact ⟨w0.succ,(_j z u e w0).mpr hw1,
     by simpa [y1,_m] using (_b x (y u) g (y w0)).mpr hw2⟩
 rcases _ay (m - 1) (by omega : b.card+c.card+1≤ d+1)
   ⟨x1,y1,z1,g1,0,ud.succ,hxyz1,htr1,hg1_oL,hfx1',hfy1',hfz1',hy0,hz0',
     hy1_ud,hx1_ud,hy1_ne0,hyf1,hzf1⟩ with
   ⟨xf,yf,zf,gf,_,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,_,_,hyuf,hxuf,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have hcard : (m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by
   simp only [card_cons];omega
 have hm_eq : 1+(m - 1)=m:=by omega
 have hy0_eq : y0 - m+1+(m - 1)=y0:=by omega
 rw [hm_eq] at hfyf;rw [hy0_eq] at hfzf;rw [← hcard] at hgfoL hfxf;exact _Y hdim ⟨xf,yf,zf,gf,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,hyuf,hxuf,hyff,hzff⟩

private lemma _aZ {d k : ℕ} (p : Perm (Fin d)) (u0 : Fin d)
   (hcnt : 2≤ (fullCycleType p).count k) (hk : 0 < k) :
   ∃ u : Fin d,oL p u=k ∧ ¬ p.SameCycle u u0:=by
 by_contra hno
 push Not at hno
 have hsub : Finset.univ.filter (fun v : Fin d => oL p v=k) ⊆ _E p u0:=by
   intro v hv;rw [Finset.mem_filter] at hv;exact _l.mpr (hno v hv.2).symm
 have hle:=Finset.card_le_card hsub;rw [← _t p k] at hle
 by_cases hu0 : oL p u0=k
 · change k * (fullCycleType p).count k≤ oL p u0 at hle;rw [hu0] at hle;nlinarith
 · have hemp : Finset.univ.filter (fun v : Fin d => oL p v=k) = ∅ := by
     rw [Finset.eq_empty_iff_forall_notMem];intro v hv;rw [Finset.mem_filter] at hv;have hsc:=hno v hv.2
     exact hu0 (by rw [← _d hsc,hv.2])
   have h0:=_t p k;rw [hemp,Finset.card_empty] at h0;nlinarith

private lemma _ah {d m x0 w : ℕ} {b c : Multiset ℕ}
   (hm : 1≤ m) (hmx : m < x0) (hw_in : w ∈ b) (hL2 : 2≤ b.card+c.card)
   (hk_le : b.card+c.card≤ d)
   (ht : _D d ((x0 - m)::ₘb) c w) :
   _D (d+m) (x0::ₘb) (m::ₘc) w:=by
 rcases ht with ⟨x,y,z,g,ud,hxyz,htr,hgoL,hfx,hfy,hfz,hyud,hxud,hyf,hzf⟩
 have hL : ((x0 - m)::ₘb).card+c.card - 1=b.card+c.card:=by simp
 rw [hL] at hfx hgoL
 have hu_ex : ∃ u : Fin d,oL y u=x0 - m ∧ ¬ y.SameCycle u ud:=by
   by_cases hxw : x0 - m=w
   · have hcnt : 2≤ (fullCycleType y).count (x0 - m):=by
       rw [hfy,Multiset.count_cons_self];have h1 : 1≤ b.count (x0 - m):=Multiset.count_pos.mpr (hxw ▸ hw_in);omega
     exact _aZ y ud hcnt (by omega)
   · have hmem : x0 - m ∈ fullCycleType y:=by rw [hfy];exact Multiset.mem_cons_self _ _
     rcases _f hmem with ⟨u,hu⟩
     exact ⟨u,hu,fun h => hxw (by rw [← hu,_d h,hyud])⟩
 rcases hu_ex with ⟨u0,hu0,hne_u0⟩;rcases hyf u0 with ⟨u,hu_sc,hu_face⟩
 have hu_oL : oL y u=x0 - m:=by rw [← _d hu_sc,hu0]
 have hne_sc : ¬ y.SameCycle u ud:=fun h => hne_u0 (hu_sc.trans h)
 have hxu_oL : oL x (y u)=b.card+c.card:=by rw [← _d hu_face,hgoL]
 rcases _c2 hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy0,hz0,hy_sc0,hy_other1,hy_same1,hz_sc1⟩;let x1:=_i x * swap (y u).succ (0 : Fin (d+1));let y1:=_i y * swap u.succ (0 : Fin (d+1));let z1:=_i z;let g1 : Fin (d+1):=g.succ
 have hg1_sc_yu : x1.SameCycle g1 (y u).succ :=
   (_b x (y u) g (y u)).mpr hu_face
 have hg1_oL : oL x1 g1=b.card+c.card+1:=by
   rw [_d hg1_sc_yu,_K (_i x) (_a x (y u)),
     _p,_v,hxu_oL]
 have hfx1' : fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
   rw [hfx,hxu_oL] at hfx1
   have hsub : d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
   have h2 : fullCycleType x1+{b.card+c.card} =
       ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
     rw [hfx1,hsub];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=(x0 - m+1)::ₘb:=by
   rw [hfy,hu_oL] at hfy1
   have h2 : fullCycleType y1+{x0 - m}=((x0 - m+1)::ₘb)+{x0 - m}:=by
     rw [hfy1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz1' : fullCycleType z1=1::ₘc:=by
   rw [hfz1,hfz,add_comm,singleton_add]
 have hy0' : oL y1 0=x0 - m+1:=by rw [hy0,hu_oL]
 have hne_u_ud : ud≠ u:=fun h => hne_sc (h ▸ SameCycle.refl _ _)
 have hy1_ud_eq : y1 ud.succ=(y ud).succ:=by
   have hne1 : ud.succ≠ u.succ:=fun h => hne_u_ud (Fin.succ_injective _ h);simp [y1,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _),_m]
 have hne_x : ¬ x.SameCycle (y u) (y ud):=fun h => by
   have:=_d h;omega
 have hx1_ud : oL x1 (y1 ud.succ)=1:=by
   rw [hy1_ud_eq]
   have hna : ¬ (_i x).SameCycle (y u).succ (y ud).succ:=fun h =>
     hne_x ((_h x _ _).mp h)
   have hnb : ¬ (_i x).SameCycle (0 : Fin (d+1)) (y ud).succ:=fun h =>
     _a x (y ud) h.symm
   rw [_L (_i x) hna hnb,_p,hxud]
 have hy1_ud_oL : oL y1 ud.succ=w:=by rw [(hy_other1 ud hne_sc).1,hyud]
 have hy1_ud_ne : ¬ y1.SameCycle 0 ud.succ:=fun h => (hy_other1 ud hne_sc).2 (hy_sc0.trans h)
 have h0_face : x1.SameCycle g1 (y1 0):=by
   have hy10 : y1 0=(y u).succ:=by
     change _i y (swap u.succ 0 0)=(y u).succ;rw [swap_apply_right,_m]
   rw [hy10];exact hg1_sc_yu
 have hyf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),y1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,h0_face⟩ (fun i => ?_) v
   rcases hyf i with ⟨e,he_sc,he_face⟩
   by_cases hiu : y.SameCycle u i
   · exact ⟨0,(hy_same1 i hiu).2.symm.trans hy_sc0,h0_face⟩
   · have hene : e≠ u:=fun h => hiu (h ▸ he_sc.symm)
     have hye : y1 e.succ=(y e).succ:=by
       have hne1 : e.succ≠ u.succ:=fun h => hene (Fin.succ_injective _ h);simp [y1,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _),_m]
     refine ⟨e.succ,(_b y u i e).mpr he_sc,?_⟩;rw [hye];exact (_b x (y u) g (y e)).mpr he_face
 have hzf1 : ∀ v : Fin (d+1),∃ e : Fin (d+1),z1.SameCycle v e∧x1.SameCycle g1 (y1 e):=by
   intro v
   refine Fin.cases ⟨0,SameCycle.refl _ _,h0_face⟩ (fun i => ?_) v
   rcases hzf i with ⟨e,he_sc,he_face⟩
   by_cases heu : e=u
   · subst heu
     have hyu1 : y1 e.succ=0:=by
       change _i y (swap e.succ 0 e.succ)=0;rw [swap_apply_left,_s]
     have h0sc : x1.SameCycle g1 0:=hg1_sc_yu.trans ⟨1,by simp [x1,_s]⟩
     refine ⟨e.succ,(hz_sc1 i).2 e |>.mpr he_sc,?_⟩;rw [hyu1];exact h0sc
   · have hye : y1 e.succ=(y e).succ:=by
       have hne1 : e.succ≠ u.succ:=fun h => heu (Fin.succ_injective _ h);simp [y1,swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _),_m]
     refine ⟨e.succ,(hz_sc1 i).2 e |>.mpr he_sc,?_⟩;rw [hye];exact (_b x (y u) g (y e)).mpr he_face
 rcases _ay (m - 1) (by omega : b.card+c.card+1≤ d+1)
   ⟨x1,y1,z1,g1,0,ud.succ,hxyz1,htr1,hg1_oL,hfx1',hfy1',hfz1',hy0',hz0,
     hy1_ud_oL,hx1_ud,hy1_ud_ne,hyf1,hzf1⟩ with
   ⟨xf,yf,zf,gf,_,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,_,_,hyuf,hxuf,_,hyff,hzff⟩
 have hdim : d+1+(m - 1)=d+m:=by omega
 have hcard : (x0::ₘb).card+(m::ₘc).card - 1=b.card+c.card+1:=by
   simp only [card_cons];omega
 have hx0_eq : x0 - m+1+(m - 1)=x0:=by omega
 have hm_eq : 1+(m - 1)=m:=by omega
 rw [hx0_eq] at hfyf;rw [hm_eq] at hfzf;rw [← hcard] at hgfoL hfxf;exact _Y hdim ⟨xf,yf,zf,gf,uf,hxyzf,htrf,hgfoL,hfxf,hfyf,hfzf,hyuf,hxuf,hyff,hzff⟩

private lemma _bj {d w n : ℕ} {b_rem c : Multiset ℕ}
   (hn : b_rem.card+1+c.card=n) (hbr_ne : b_rem≠ 0) (hc2 : 2≤ c.card)
   (hw2 : 2≤ w) (_hbr_pos : ∀ x ∈ b_rem,0 < x) (_hc_pos : ∀ y ∈ c,0 < y)
   (hbsum : w+b_rem.sum=d) (hcsum : c.sum=d) (hn_le : n≤ d)
   (hg1 : ((w::ₘb_rem)+c).gcd=1)
   {m : ℕ} (hm_b : ∀ x ∈ b_rem,m≤ x) (hm_c : ∀ y ∈ c,m≤ y) :
   n - 1≤ d - m:=by
 have hbr_c : 1≤ b_rem.card:=Multiset.card_pos.mpr hbr_ne;have hsb : b_rem.card * m≤ b_rem.sum:=_e hm_b;have hsc : c.card * m≤ c.sum:=_e hm_c
 by_cases hm1 : m≤ 1
 · omega
 · by_cases hm2 : m=2
   · subst hm2
     by_contra hlt
     have hdeq : d=n:=by omega
     have hall2 : ∀ x ∈ (w::ₘb_rem)+c,2 ∣ x:=by
       intro x hx
       have hsum_all : ((w::ₘb_rem)+c).sum=2 * d:=by
         simp only [sum_add,Multiset.sum_cons,hbsum,hcsum];omega
       have hge2 : ∀ y ∈ (w::ₘb_rem)+c,2≤ y:=by
         intro y hy;simp only [mem_add,Multiset.mem_cons] at hy;rcases hy with (rfl | h1) | h2
         · exact hw2
         · exact hm_b y h1
         · exact hm_c y h2
       obtain ⟨t,ht⟩:=Multiset.exists_cons_of_mem hx;have hx2 : 2≤ x:=hge2 x hx
       have ht_ge : t.card * 2≤ t.sum :=
         _e (fun y hy => hge2 y (ht ▸ Multiset.mem_cons_of_mem hy))
       have htc : t.card+1=d:=by
         have:=congrArg Multiset.card ht;simp only [card_add,card_cons] at this;omega
       have hts : x+t.sum=2 * d:=by
         have:=congrArg Multiset.sum ht;rw [hsum_all,Multiset.sum_cons] at this;exact this.symm
       have hx_eq : x=2:=by omega
       rw [hx_eq]
     have hdvd : 2 ∣ ((w::ₘb_rem)+c).gcd:=dvd_gcd.mpr hall2;rw [hg1] at hdvd;omega
   · by_cases hm3 : m=3
     · subst hm3
       have hsum3 : (b_rem.card+c.card) * 3≤ b_rem.sum+c.sum:=by rw [Nat.add_mul];omega
       omega
     · have hm4 : 4≤ m:=by omega
       have h2m_d : 2 * m≤ d:=by
         have:=Nat.mul_le_mul_right m hc2;omega
       by_cases hn4 : n=4
       · omega
       · have hn5 : 5≤ n:=by omega
         have hsum_m : (n - 1) * m≤ 2 * d - 2:=by
           have hbc : b_rem.card+c.card=n - 1:=by omega
           have h1 : (b_rem.card+c.card) * m≤ b_rem.sum+c.sum:=by rw [Nat.add_mul];omega
           rw [hbc] at h1;omega
         have h4 : 4≤ (n - 3) * (m - 2):=by
           have:=Nat.mul_le_mul (show 2≤ n - 3 by omega) (show 2≤ m - 2 by omega);omega
         have hexp : (n - 1) * m=(n - 3) * (m - 2)+2 * (n - 3)+2 * (m - 2)+4:=by
           have hn1 : n - 1=(n - 3)+2:=by omega
           have hm1' : m=(m - 2)+2:=by omega
           conv_lhs => rw [hn1,hm1']
           ring
         omega

private lemma _ce {d n : ℕ} {b_rem c : Multiset ℕ}
   (hn : b_rem.card+1+c.card=n) (hbr_ne : b_rem≠ 0) (hc2 : 2≤ c.card)
   (hbr_pos : ∀ x ∈ b_rem,0 < x) (hc_pos : ∀ y ∈ c,0 < y)
   (hbsum : 2+b_rem.sum=d) (hcsum : c.sum=d) (hn_le : n≤ d)
   (hg1 : ((2::ₘb_rem)+c).gcd=1) (hc3 : ∃ y ∈ c,3≤ y) :
   (∃ v ∈ c,2 < v∧(b_rem+((v - 2)::ₘc.erase v)).gcd * (n - 2)≤ d - 2) ∨
   (∃ u ∈ b_rem,∃ v ∈ c,u < v∧n - 1≤ d - u ∧
     ((2::ₘb_rem.erase u)+((v - u)::ₘc.erase v)).gcd * (n - 2)≤ d - u ∧
     ∃ y ∈ (v - u)::ₘc.erase v,3≤ y) ∨
   (∃ u ∈ c,∃ v ∈ b_rem,u < v∧n - 1≤ d - u ∧
     ((2::ₘ(v - u)::ₘb_rem.erase v)+c.erase u).gcd * (n - 2)≤ d - u ∧
     ∃ y ∈ c.erase u,3≤ y):=by
 have hc_ne : c≠ 0:=Multiset.card_pos.mp (by omega)
 rcases _W hc_ne with ⟨Mc,hMc_in,hMc_ge⟩
 have hMc3 : 3≤ Mc:=by rcases hc3 with ⟨y,hy,hy3⟩;exact le_trans hy3 (hMc_ge y hy)
 set c_rest:=c.erase Mc;have hcr_card : c_rest.card=c.card - 1:=Multiset.card_erase_of_mem hMc_in
 have hcr_ne : c_rest≠ 0:=Multiset.card_pos.mp (by omega)
 have hcr_sum : Mc+c_rest.sum=d:=by
   have:=congrArg Multiset.sum (cons_erase hMc_in);rw [hcsum,Multiset.sum_cons] at this;exact this
 set g1:=(b_rem+((Mc - 2)::ₘc_rest)).gcd
 by_cases hg1_ok : g1 * (n - 2)≤ d - 2
 · exact Or.inl ⟨Mc,hMc_in,by omega,hg1_ok⟩
 · have hg1_ge2 : 2≤ g1:=by
     by_contra hlt
     have h1 : g1≤ 1:=by omega
     have h2:=Nat.mul_le_mul_right (n - 2) h1;simp only [one_mul] at h2;omega
   have hg1_br : ∀ x ∈ b_rem,g1 ∣ x:=fun x hx =>
     gcd_dvd (mem_add.mpr (Or.inl hx))
   have hg1_cr : ∀ y ∈ c_rest,g1 ∣ y:=fun y hy =>
     gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
   have hg1_Mc2 : g1 ∣ (Mc - 2) :=
     gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
   have hg1_ndvd2 : ¬ g1 ∣ 2:=by
     intro hd2
     have hall : ∀ x ∈ (2::ₘb_rem)+c,g1 ∣ x:=by
       intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
       · exact hd2
       · exact hg1_br x h1
       · by_cases hxM : x=Mc
         · rw [hxM]
           have hadd : Mc=(Mc - 2)+2:=by omega
           rw [hadd];exact Nat.dvd_add hg1_Mc2 hd2
         · exact hg1_cr x ((mem_erase_of_ne hxM).mpr h2)
     have hgd : g1 ∣ ((2::ₘb_rem)+c).gcd:=dvd_gcd.mpr hall;rw [hg1] at hgd;have:=Nat.eq_one_of_dvd_one hgd;omega
   have hg1_ge3 : 3≤ g1:=by
     by_contra hlt
     have h2 : g1=2:=by omega
     rw [h2] at hg1_ndvd2;exact hg1_ndvd2 (dvd_refl 2)
   have hbr_ge : ∀ x ∈ b_rem,g1≤ x:=fun x hx => _C (hbr_pos x hx) (hg1_br x hx)
   have hcr_ge : ∀ y ∈ c_rest,g1≤ y:=fun y hy =>
     _C (hc_pos y (mem_of_mem_erase hy)) (hg1_cr y hy)
   have hMc2_ge : g1≤ Mc - 2:=_C (by omega) hg1_Mc2
   rcases _X hbr_ne with ⟨mb,hmb_in,hmb_le⟩;rcases _W hbr_ne with ⟨Mb,hMb_in,hMb_ge⟩;rcases _X hcr_ne with ⟨mc,hmc_in,hmc_le⟩;have hmc_in_c : mc ∈ c:=mem_of_mem_erase hmc_in;have hcr_sum_ge : c_rest.card * g1≤ c_rest.sum:=_e hcr_ge
   by_cases hbr1 : b_rem.card=1
   · have hMb_eq : Mb=d - 2:=by
       rcases card_eq_one.mp hbr1 with ⟨v,hv⟩;rw [hv] at hMb_in hbsum;simp at hMb_in hbsum;omega
     have hmc_lt : mc < Mb:=by
       have:=le_sum_of_mem hmc_in;omega
     have hMc_in_er : Mc ∈ c.erase mc:=by
       by_cases hne : Mc=mc
       · have:=hg1_cr mc hmc_in;rw [← hne] at this
         have hadd : Mc=(Mc - 2)+2:=by omega
         have hd2 : g1 ∣ 2:=(Nat.dvd_add_right hg1_Mc2).mp (hadd ▸ this);exact absurd hd2 hg1_ndvd2
       · exact (mem_erase_of_ne hne).mpr hMc_in
     set g2:=((2::ₘ(Mb - mc)::ₘb_rem.erase Mb)+c.erase mc).gcd;have hg2_dvd2 : g2 ∣ 2:=gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
     have hg2_le2 : g2≤ 2:=Nat.le_of_dvd (by omega) hg2_dvd2
     have hcr_er_sum : mc+(c_rest.erase mc).sum=c_rest.sum:=by
       have:=congrArg Multiset.sum (cons_erase hmc_in);simpa [Multiset.sum_cons] using this
     have hcr_er_ge : (c_rest.card - 1) * g1≤ (c_rest.erase mc).sum:=by
       rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmc_in];exact _e (fun y hy => hcr_ge y (mem_of_mem_erase hy))
     have hcr_er_3 : (c_rest.card - 1) * 3≤ (c_rest.erase mc).sum :=
       le_trans (Nat.mul_le_mul_left _ hg1_ge3) hcr_er_ge
     have hbound : 2 * (n - 2)≤ d - mc:=by omega
     exact Or.inr (Or.inr ⟨mc,hmc_in_c,Mb,hMb_in,hmc_lt,by omega,
       le_trans (Nat.mul_le_mul_right _ hg2_le2) hbound,⟨Mc,hMc_in_er,hMc3⟩⟩)
   · have hbr2 : 2≤ b_rem.card:=by
       have:=Multiset.card_pos.mpr hbr_ne;omega
     by_cases hmb_lt : mb < Mc
     · have hbe : mb+(b_rem.erase mb).sum=d - 2:=by
         have:=congrArg Multiset.sum (cons_erase hmb_in);rw [Multiset.sum_cons] at this;omega
       have hbr_er_3 : (b_rem.card - 1) * 3≤ (b_rem.erase mb).sum:=by
         rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmb_in];exact _e (fun x hx => le_trans hg1_ge3 (hbr_ge x (mem_of_mem_erase hx)))
       have hcr_3 : c_rest.card * 3≤ c_rest.sum :=
         le_trans (Nat.mul_le_mul_left _ hg1_ge3) hcr_sum_ge
       have hgap : n - 1≤ d - mb:=by omega
       set g2:=((2::ₘb_rem.erase mb)+((Mc - mb)::ₘc_rest)).gcd;have hg2_dvd2 : g2 ∣ 2:=gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
       have hg2_le2 : g2≤ 2:=Nat.le_of_dvd (by omega) hg2_dvd2
       have hg2_ok : g2 * (n - 2)≤ d - mb:=by
         by_cases hg2_1 : g2≤ 1
         · have h1:=Nat.mul_le_mul_right (n - 2) hg2_1;simp only [one_mul] at h1;omega
         · have hg2_eq : g2=2:=by omega
           have hcop : Nat.Coprime 2 g1:=by
             rw [Nat.coprime_two_left]
             by_contra hev
             rw [Nat.not_odd_iff_even] at hev;rcases hev with ⟨k,hk⟩
             have hd2 : 2 ∣ g1:=⟨k,by omega⟩
             have hall2 : ∀ x ∈ (2::ₘb_rem)+c,2 ∣ x:=by
               intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
               · exact dvd_refl 2
               · exact dvd_trans hd2 (hg1_br x h1)
               · by_cases hxM : x=Mc
                 · rw [hxM]
                   have hadd : Mc=(Mc - 2)+2:=by omega
                   rw [hadd];exact Nat.dvd_add (dvd_trans hd2 hg1_Mc2) (dvd_refl 2)
                 · exact dvd_trans hd2 (hg1_cr x ((mem_erase_of_ne hxM).mpr h2))
             have h2d : 2 ∣ ((2::ₘb_rem)+c).gcd:=dvd_gcd.mpr hall2;rw [hg1] at h2d;omega
           have h6_br : ∀ x ∈ b_rem.erase mb,2 * g1≤ x:=fun x hx =>
             _C (hbr_pos x (mem_of_mem_erase hx))
               (hcop.mul_dvd_of_dvd_of_dvd
                 (hg2_eq ▸ gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx))))
                 (hg1_br x (mem_of_mem_erase hx)))
           have h6_cr : ∀ y ∈ c_rest,2 * g1≤ y:=fun y hy =>
             _C (hc_pos y (mem_of_mem_erase hy))
               (hcop.mul_dvd_of_dvd_of_dvd
                 (hg2_eq ▸ gcd_dvd (mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy))))
                 (hg1_cr y hy))
           have hs1 : (b_rem.card - 1) * 6≤ (b_rem.erase mb).sum:=by
             have h1 : (b_rem.card - 1) * (2 * g1)≤ (b_rem.erase mb).sum:=by
               rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmb_in];exact _e h6_br
             exact le_trans (Nat.mul_le_mul_left _ (by omega : 6≤ 2 * g1)) h1
           have hs2 : c_rest.card * 6≤ c_rest.sum:=by
             have h1 : c_rest.card * (2 * g1)≤ c_rest.sum:=_e h6_cr
             exact le_trans (Nat.mul_le_mul_left _ (by omega : 6≤ 2 * g1)) h1
           rw [hg2_eq];omega
       rcases exists_mem_of_ne_zero hcr_ne with ⟨y0,hy0⟩
       exact Or.inr (Or.inl ⟨mb,hmb_in,Mc,hMc_in,hmb_lt,hgap,hg2_ok,
         ⟨y0,Multiset.mem_cons_of_mem hy0,le_trans hg1_ge3 (hcr_ge y0 hy0)⟩⟩)
     · have hMc_le_mb : Mc≤ mb:=by omega
       have hmc_lt_Mc : mc < Mc:=by
         have hle:=hMc_ge mc hmc_in_c
         by_contra hge
         have heq : mc=Mc:=by omega
         have hd:=hg1_cr mc hmc_in;rw [heq] at hd
         have hadd : Mc=(Mc - 2)+2:=by omega
         exact hg1_ndvd2 ((Nat.dvd_add_right hg1_Mc2).mp (hadd ▸ hd))
       have hmc_lt_Mb : mc < Mb:=lt_of_lt_of_le hmc_lt_Mc (le_trans hMc_le_mb (hmb_le Mb hMb_in))
       have hMc_in_er : Mc ∈ c.erase mc:=(mem_erase_of_ne (by omega)).mpr hMc_in
       have hbe : Mb+(b_rem.erase Mb).sum=d - 2:=by
         have:=congrArg Multiset.sum (cons_erase hMb_in);rw [Multiset.sum_cons] at this;omega
       have hce : mc+(c_rest.erase mc).sum=c_rest.sum:=by
         have:=congrArg Multiset.sum (cons_erase hmc_in);rw [Multiset.sum_cons] at this;exact this
       have hbr_er_3 : (b_rem.card - 1) * 3≤ (b_rem.erase Mb).sum:=by
         rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hMb_in];exact _e (fun x hx => le_trans hg1_ge3 (hbr_ge x (mem_of_mem_erase hx)))
       have hcr_er_3 : (c_rest.card - 1) * 3≤ (c_rest.erase mc).sum:=by
         rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmc_in];exact _e (fun y hy => le_trans hg1_ge3 (hcr_ge y (mem_of_mem_erase hy)))
       have hgap : n - 1≤ d - mc:=by omega
       set g2:=((2::ₘ(Mb - mc)::ₘb_rem.erase Mb)+c.erase mc).gcd;have hg2_dvd2 : g2 ∣ 2:=gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
       have hg2_ok : g2 * (n - 2)≤ d - mc:=by
         by_cases hg2_1 : g2≤ 1
         · have h1:=Nat.mul_le_mul_right (n - 2) hg2_1;simp only [one_mul] at h1;omega
         · have hg2_eq : g2=2:=by have:=Nat.le_of_dvd (by omega) hg2_dvd2;omega
           have hcop : Nat.Coprime 2 g1:=by
             rw [Nat.coprime_two_left]
             by_contra hev
             rw [Nat.not_odd_iff_even] at hev;rcases hev with ⟨k,hk⟩
             have hd2 : 2 ∣ g1:=⟨k,by omega⟩
             have hall2 : ∀ x ∈ (2::ₘb_rem)+c,2 ∣ x:=by
               intro x hx;simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
               · exact dvd_refl 2
               · exact dvd_trans hd2 (hg1_br x h1)
               · by_cases hxM : x=Mc
                 · rw [hxM]
                   have hadd : Mc=(Mc - 2)+2:=by omega
                   rw [hadd];exact Nat.dvd_add (dvd_trans hd2 hg1_Mc2) (dvd_refl 2)
                 · exact dvd_trans hd2 (hg1_cr x ((mem_erase_of_ne hxM).mpr h2))
             have h2d : 2 ∣ ((2::ₘb_rem)+c).gcd:=dvd_gcd.mpr hall2;rw [hg1] at h2d;omega
           have h6_br : ∀ x ∈ b_rem.erase Mb,2 * g1≤ x:=fun x hx =>
             _C (hbr_pos x (mem_of_mem_erase hx))
               (hcop.mul_dvd_of_dvd_of_dvd
                 (hg2_eq ▸ gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))))
                 (hg1_br x (mem_of_mem_erase hx)))
           have h6_cr : ∀ y ∈ c_rest.erase mc,2 * g1≤ y:=fun y hy => by
             have hy_ermc : y ∈ c.erase mc:=by
               rw [show c_rest=c.erase Mc from rfl,erase_comm] at hy;exact mem_of_mem_erase hy
             exact _C (hc_pos y (mem_of_mem_erase (mem_of_mem_erase hy)))
               (hcop.mul_dvd_of_dvd_of_dvd
                 (hg2_eq ▸ gcd_dvd (mem_add.mpr (Or.inr hy_ermc)))
                 (hg1_cr y (mem_of_mem_erase hy)))
           have hs1 : (b_rem.card - 1) * 6≤ (b_rem.erase Mb).sum:=by
             have h1 : (b_rem.card - 1) * (2 * g1)≤ (b_rem.erase Mb).sum:=by
               rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hMb_in];exact _e h6_br
             exact le_trans (Nat.mul_le_mul_left _ (by omega : 6≤ 2 * g1)) h1
           have hs2 : (c_rest.card - 1) * 6≤ (c_rest.erase mc).sum:=by
             have h1 : (c_rest.card - 1) * (2 * g1)≤ (c_rest.erase mc).sum:=by
               rw [← Nat.pred_eq_sub_one,← Multiset.card_erase_of_mem hmc_in];exact _e h6_cr
             exact le_trans (Nat.mul_le_mul_left _ (by omega : 6≤ 2 * g1)) h1
           rw [hg2_eq];omega
       exact Or.inr (Or.inr ⟨mc,hmc_in_c,Mb,hMb_in,hmc_lt_Mb,hgap,hg2_ok,
         ⟨Mc,hMc_in_er,hMc3⟩⟩)

private lemma _aE :
   ∀ (n : ℕ) {d w : ℕ} {b_rem c : Multiset ℕ},
   b_rem.card+1+c.card=n→ c≠ 0→ w=2→
   (∀ x ∈ b_rem,0 < x)→ (∀ y ∈ c,0 < y) →
   w+b_rem.sum=d→ c.sum=d→ n≤ d →
   ((w::ₘb_rem)+c).gcd * (n - 1)≤ d →
   (3≤ w∨(∃ y ∈ c,3≤ y)∨n=2) →
   _D d (w::ₘb_rem) c w:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro d w b_rem c hn hc0 hw_eq2 hbr_pos hc_pos hbsum hcsum hn_le hgd hcond
   have hw2 : 2≤ w:=by omega
   have hbc_ne : (w::ₘb_rem)+c≠ 0:=by
     intro h;have:=congrArg Multiset.card h;simp at this
   have hbc_pos : ∀ x ∈ (w::ₘb_rem)+c,0 < x:=fun x hx => by
     simp only [mem_add,Multiset.mem_cons] at hx;rcases hx with (rfl | h1) | h2
     · omega
     · exact hbr_pos x h1
     · exact hc_pos x h2
   set g:=((w::ₘb_rem)+c).gcd;have hg_pos : 0 < g:=_Q hbc_ne hbc_pos
   by_cases hg2 : 2≤ g
   · have hgw : g ∣ w:=gcd_dvd (mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
     have hgb : ∀ x ∈ w::ₘb_rem,g ∣ x:=fun x hx =>
       gcd_dvd (mem_add.mpr (Or.inl hx))
     have hgc : ∀ y ∈ c,g ∣ y:=fun y hy =>
       gcd_dvd (mem_add.mpr (Or.inr hy))
     have hdb:=_aI hg_pos hgb;have hdc:=_aI hg_pos hgc
     have hdg : g ∣ d:=by
       rw [← hcsum];exact ⟨(c.map (· / g)).sum,by rw [← hdc.2,mul_comm]⟩
     set b':=(w::ₘb_rem).map (· / g);set c':=c.map (· / g);set d':=d / g
     have hb'sum : b'.sum=d':=by
       apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdb.2,Multiset.sum_cons,hbsum,Nat.div_mul_cancel hdg]
     have hc'sum : c'.sum=d':=by
       apply Nat.eq_of_mul_eq_mul_right hg_pos;rw [hdc.2,hcsum,Nat.div_mul_cancel hdg]
     have hb'pos : ∀ y ∈ b',0 < y:=fun y hy => by
       rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩
       have hxpos : 0 < x:=by
         rcases Multiset.mem_cons.mp hx with rfl | h1
         · omega
         · exact hbr_pos x h1
       exact Nat.div_pos (Nat.le_of_dvd hxpos (hgb x hx)) hg_pos
     have hc'pos : ∀ y ∈ c',0 < y:=fun y hy => by
       rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (Nat.le_of_dvd (hc_pos x hx) (hgc x hx)) hg_pos
     have hgd' : (b'+c').gcd * (b'.card+c'.card - 1)≤ d':=by
       have hgcd1 : (b'+c').gcd=1:=by
         apply Nat.eq_one_of_dvd_one
         have hall : ∀ x ∈ (w::ₘb_rem)+c,g * (b'+c').gcd ∣ x:=by
           intro x hx;have hgx : g ∣ x:=gcd_dvd hx
           have hx_in : x / g ∈ b'+c':=by
             rcases mem_add.mp hx with h | h
             · exact mem_add.mpr (Or.inl (mem_map_of_mem _ h))
             · exact mem_add.mpr (Or.inr (mem_map_of_mem _ h))
           have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
           rwa [Nat.mul_div_cancel' hgx] at h3
         have h5 : g * (b'+c').gcd≤ g:=Nat.le_of_dvd hg_pos (dvd_gcd.mpr hall)
         have hle1 : (b'+c').gcd≤ 1 :=
           Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b'+c').gcd≤ g * 1) hg_pos
         have hpos' : 0 < (b'+c').gcd:=_Q (by simp [b',c']) (fun y hy => by
           rcases mem_add.mp hy with h | h;exact hb'pos y h;exact hc'pos y h)
         have : (b'+c').gcd=1:=by omega
         rw [this]
       rw [hgcd1,one_mul]
       have hcard_eq : b'.card+c'.card=n:=by simp [b',c'];omega
       rw [hcard_eq]
       have : g * (n - 1)≤ g * d':=by rwa [Nat.mul_div_cancel' hdg]
       exact Nat.le_of_mul_le_mul_left this hg_pos
     have hd'_pos : 1≤ d':=Nat.div_pos (Nat.le_of_dvd (by omega) hdg) hg_pos
     have hmt:=_S (b'.card+c'.card) rfl (by simp [b']) (by simp [c',hc0])
       hb'pos hc'pos hb'sum hc'sum hgd'
     have hw'_mem : w / g ∈ b':=mem_map_of_mem _ (Multiset.mem_cons_self _ _);have hinf:=_bn hd'_pos hg2 hw'_mem hmt;rw [hdb.1,hdc.1,Nat.mul_div_cancel' hgw] at hinf;exact _Y (Nat.div_mul_cancel hdg) hinf
   · have hg1 : ((w::ₘb_rem)+c).gcd=1:=by omega
     by_cases hbr0 : b_rem=0
     · subst hbr0
       have hw_eq : w=d:=by simpa using hbsum
       subst hw_eq
       have hcard_c : 1+c.card=n:=by simpa using hn
       by_cases hc1 : c.card=1
       · exfalso;rcases card_eq_one.mp hc1 with ⟨y,hy⟩;rw [hy,Multiset.sum_singleton] at hcsum;subst y
         have hdvd : w ∣ ((w::ₘ(0 : Multiset ℕ))+{w}).gcd:=by
           apply dvd_gcd.mpr;intro x hx;simp at hx;rw [hx]
         rw [hy] at hg1;rw [hg1] at hdvd;have:=Nat.eq_one_of_dvd_one hdvd;omega
       · have hc2 : 2≤ c.card:=by have:=Multiset.card_pos.mpr hc0;omega
         have hex_y2 : ∃ y0 ∈ c,2≤ y0:=by
           by_contra hall1
           push Not at hall1
           have h1 : ∀ y ∈ c,y=1:=fun y hy => by have:=hc_pos y hy;have:=hall1 y hy;omega
           have hcs : c.sum=c.card:=by
             have hrep : c=Multiset.replicate c.card 1:=eq_replicate.mpr ⟨rfl,h1⟩
             conv_lhs => rw [hrep];simp
           omega
         rcases hex_y2 with ⟨y0,hy0_in,hy0_2⟩;set c_er:=c.erase y0
         have hc1_sum : ((y0 - 1)::ₘc_er).sum=w - 1:=by
           have:=congrArg Multiset.sum (cons_erase hy0_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
         have hc1_card : ((y0 - 1)::ₘc_er).card=c.card:=by
           simp only [card_cons,c_er,Multiset.card_erase_of_mem hy0_in,Nat.pred_eq_sub_one];omega
         have hmt:=_S (1+c.card) (by simp [hc1_card])
           (d:=w - 1) (b:={w - 1}) (c:=(y0 - 1)::ₘc_er)
           (by simp) (by simp)
           (fun x hx => by simp at hx;omega)
           (fun y hy => by
             rcases Multiset.mem_cons.mp hy with rfl | h1
             · omega
             · exact hc_pos y (mem_of_mem_erase h1))
           (by simp) hc1_sum
           (by
             have hcard_mt : ({w - 1} : Multiset ℕ).card+((y0 - 1)::ₘc_er).card - 1=c.card:=by
               rw [Multiset.card_singleton,hc1_card];omega
             rw [hcard_mt];set g':=(({w - 1} : Multiset ℕ)+((y0 - 1)::ₘc_er)).gcd
             have hge : ∀ y ∈ (y0 - 1)::ₘc_er,g'≤ y:=fun y hy => by
               have hypos : 0 < y:=by
                 rcases Multiset.mem_cons.mp hy with rfl | h1
                 · omega
                 · exact hc_pos y (mem_of_mem_erase h1)
               exact _C hypos (gcd_dvd (mem_add.mpr (Or.inr hy)))
             have hsm:=_e hge;rw [hc1_card,hc1_sum,mul_comm] at hsm
             exact hsm)
         rcases hmt with ⟨x,y,z,gf,hxyz,htr,hgoL,hfx,hfy,hfz,hyf,hzf⟩
         have hy0_mem_z : y0 - 1 ∈ fullCycleType z:=by rw [hfz];simp
         rcases _f hy0_mem_z with ⟨u,hzu⟩
         have hyu : oL y u=w - 1:=by
           have hm : oL y u ∈ fullCycleType y:=_ab y u;rw [hfy,Multiset.mem_singleton] at hm;exact hm
         rcases _bw hxyz htr u with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,_,_,_⟩;let t:=swap u.succ (0 : Fin (w - 1+1));let x1:=t * _i x * t;let y1:=t * _i y;let z1:=_i z * t
         have hsc_x1 : ∀ a b : Fin (w - 1),x1.SameCycle (t a.succ) (t b.succ)↔x.SameCycle a b:=by
           intro a b
           rw [show x1=t * _i x * t⁻¹ from by simp [x1,t]]
           constructor
           · intro hs
             have h1 : (_i x).SameCycle a.succ b.succ:=by
               rcases hs with ⟨m,hm⟩;refine ⟨m,?_⟩;rw [conj_zpow] at hm;have:=congrArg t hm;simpa [t] using this
             exact (_h x a b).mp h1
           · intro hs;rcases (_h x a b).mpr hs with ⟨m,hm⟩
             exact ⟨m,by rw [conj_zpow];simp [t,hm]⟩
         have hoL_x1 : ∀ a : Fin (w - 1),oL x1 (t a.succ)=oL x a:=by
           intro a
           have hconj : x1=t * _i x * t⁻¹ := by simp [x1,t]
           have horb : _E x1 (t a.succ)=(_E (_i x) a.succ).image t:=by
             ext v;simp only [_l,mem_image]
             constructor
             · intro hv;refine ⟨t v,?_,by simp [t]⟩
               rcases hv with ⟨m,hm⟩;refine ⟨m,?_⟩;rw [hconj,conj_zpow] at hm;have:=congrArg t hm;simpa [t] using this
             · rintro ⟨v0,hv0,rfl⟩;rcases hv0 with ⟨m,hm⟩
               exact ⟨m,by rw [hconj,conj_zpow];simp [t,hm]⟩
           rw [oL,horb,card_image_of_injective _ t.injective];exact _p x a
         have hy1_0 : y1 0=u.succ:=by simp [y1,t,_s]
         have hx1_fix : x1 (y1 0)=y1 0:=by rw [hy1_0];simp [x1,t,_s]
         have hfx1' : fullCycleType x1 =
             (({w} : Multiset ℕ).card+c.card - 1) ::ₘ
               Multiset.replicate (w - 1+1 - (({w} : Multiset ℕ).card+c.card - 1)) 1:=by
           have hc_eq : ({w - 1} : Multiset ℕ).card+((y0 - 1)::ₘc_er).card - 1=c.card:=by
             rw [Multiset.card_singleton,hc1_card];omega
           have hc_eq2 : ({w} : Multiset ℕ).card+c.card - 1=c.card:=by simp
           rw [hfx1,hfx,hc_eq,hc_eq2]
           have hrep : Multiset.replicate (w - 1 - c.card) 1+{1} =
               Multiset.replicate (w - 1+1 - c.card) 1:=by
             rw [add_comm,singleton_add,← Multiset.replicate_succ];congr 1;omega
           rw [cons_add,hrep]
         have hfy1' : fullCycleType y1={w}:=by
           rw [hfy,hyu] at hfy1
           have h2 : fullCycleType y1+{w - 1}={w}+{w - 1}:=by
             rw [hfy1,(by omega : w - 1+1=w)];exact add_comm _ _
           exact add_right_cancel h2
         have hfz1' : fullCycleType z1=c:=by
           rw [hfz,hzu] at hfz1
           have h2 : fullCycleType z1+{y0 - 1}=(y0::ₘc_er)+{y0 - 1}:=by
             rw [hfz1,(by omega : y0 - 1+1=y0)]
             simp only [← singleton_add];abel
           have h3:=add_right_cancel h2;rw [h3];exact cons_erase hy0_in
         have hy1_oL0 : oL y1 0=w:=by
           have hm : oL y1 0 ∈ fullCycleType y1:=_ab y1 0;rw [hfy1',Multiset.mem_singleton] at hm;exact hm
         have hres : _D (w - 1+1) {w} c w:=by
           refine ⟨x1,y1,z1,t gf.succ,0,hxyz1,htr1,?_,hfx1',hfy1',hfz1',hy1_oL0,
             (_H x1 (y1 0)).mpr hx1_fix,?_,?_⟩
           · rw [hoL_x1,hgoL];simp only [Multiset.card_singleton,hc1_card]
           · intro v;rcases hyf u with ⟨e,_,he_face⟩;refine ⟨e.succ,?_,?_⟩
             · have hall_y : ∀ a b : Fin (w - 1+1),y1.SameCycle a b:=by
                 intro a b
                 have hcard_orb : (_E y1 a).card=w - 1+1:=by
                   have:=_ab y1 a;rw [hfy1',Multiset.mem_singleton] at this
                   show oL y1 a=w - 1+1;omega
                 have huniv : _E y1 a=Finset.univ :=
                   Finset.eq_univ_of_card _ (by rw [hcard_orb,Fintype.card_fin])
                 have hb_mem : b ∈ _E y1 a:=by rw [huniv];exact mem_univ b
                 exact _l.mp hb_mem
               exact hall_y v e.succ
             · have hye : y1 e.succ=t (y e).succ:=by simp [y1,_m]
               rw [hye];exact (hsc_x1 gf (y e)).mpr he_face
           · intro v
             refine Fin.cases ?_ (fun i => ?_) v
             · rcases hzf u with ⟨e,he_sc,he_face⟩;refine ⟨e.succ,?_,?_⟩
               · have hu0 : z1.SameCycle u.succ 0:=⟨1,by simp [z1,t,_s]⟩
                 exact hu0.symm.trans ((_b z u u e).mpr he_sc)
               · have hye : y1 e.succ=t (y e).succ:=by simp [y1,_m]
                 rw [hye];exact (hsc_x1 gf (y e)).mpr he_face
             · rcases hzf i with ⟨e,he_sc,he_face⟩;refine ⟨e.succ,(_b z u i e).mpr he_sc,?_⟩
               have hye : y1 e.succ=t (y e).succ:=by simp [y1,_m]
               rw [hye];exact (hsc_x1 gf (y e)).mpr he_face
         exact _Y (by omega) hres
     · by_cases hc1 : c.card=1
       · rcases card_eq_one.mp hc1 with ⟨y0,hy0⟩;rw [hy0,Multiset.sum_singleton] at hcsum;subst y0
         have hw_lt : w < d:=by
           rcases exists_mem_of_ne_zero hbr0 with ⟨x0,hx0⟩;have:=le_sum_of_mem hx0;have:=hbr_pos x0 hx0;omega
         have hmt:=_S (b_rem.card+1) (by simp)
           (d:=d - w) (b:=b_rem) (c:={d - w})
           hbr0 (by simp) hbr_pos (fun y hy => by simp at hy;omega) (by omega) (by simp)
           (by
             have hcard_mt : b_rem.card+({d - w} : Multiset ℕ).card - 1=b_rem.card:=by simp
             rw [hcard_mt];set g':=(b_rem+{d - w}).gcd
             have hge : ∀ x ∈ b_rem,g'≤ x:=fun x hx =>
               _C (hbr_pos x hx) (gcd_dvd (mem_add.mpr (Or.inl hx)))
             have hsm:=_e hge
             rw [mul_comm] at hsm;omega)
         have hbr_le_dw : b_rem.card+(0 : Multiset ℕ).card≤ d - w:=by
           have:=_e (m:=1) (s:=b_rem) (fun x hx => hbr_pos x hx);simp at this ⊢;omega
         have hres:=_V (d:=d - w) (w:=w) (y0:=d)
           (b:=b_rem) (c:=0) hw2 hw_lt hbr_le_dw hmt
         rw [hy0]
         exact _Y (by omega) hres
       · have hc2 : 2≤ c.card:=by have:=Multiset.card_pos.mpr hc0;omega
         have hbr_c : 1≤ b_rem.card:=Multiset.card_pos.mpr hbr0
         have hn4 : 4≤ n:=by omega
         subst hw_eq2
         have hc3 : ∃ y ∈ c,3≤ y:=by
           rcases hcond with h | h | h
           · omega
           · exact h
           · omega
         rcases _ce hn hbr0 hc2 hbr_pos hc_pos hbsum hcsum hn_le hg1 hc3 with
           ⟨v,hv_in,hw_lt_v,hgd_next⟩ |
           ⟨u,hu_in,v,hv_in,hu_lt_v,hgap,hgd_next,hc3_next⟩ |
           ⟨u,hu_in,v,hv_in,hu_lt_v,hgap,hgd_next,hc3_next⟩
         · set c_er:=c.erase v;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hv_in
           have hcer_sum : ((v - 2)::ₘc_er).sum=d - 2:=by
             have:=congrArg Multiset.sum (cons_erase hv_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
           have hmt:=_S (n - 1) (by simp [hcer_card];omega)
             (d:=d - 2) (b:=b_rem) (c:=(v - 2)::ₘc_er)
             hbr0 (by simp) hbr_pos
             (fun y hy => by
               rcases Multiset.mem_cons.mp hy with rfl | h1
               · omega
               · exact hc_pos y (mem_of_mem_erase h1))
             (by omega) hcer_sum
             (by
               have hcard_eq : b_rem.card+((v - 2)::ₘc_er).card - 1=n - 2:=by
                 simp [hcer_card];omega
               rw [hcard_eq];exact hgd_next)
           have hk_le_dw : b_rem.card+c_er.card≤ d - 2:=by
             have hg'_pos : 0 < (b_rem+((v - 2)::ₘc_er)).gcd :=
               _Q (by simp) (fun z hz => by
                 rcases mem_add.mp hz with h | h
                 · exact hbr_pos z h
                 · rcases Multiset.mem_cons.mp h with rfl | h1
                   · omega
                   · exact hc_pos z (mem_of_mem_erase h1))
             have h1:=Nat.mul_le_mul_right (n - 2) (show 1≤ _ from hg'_pos);rw [one_mul] at h1;omega
           have hres:=_V (d:=d - 2) (w:=2) (y0:=v)
             (b:=b_rem) (c:=c_er) (by omega) hw_lt_v hk_le_dw hmt
           have hv_le_d : v≤ d:=hcsum ▸ le_sum_of_mem hv_in
           have hcast:=_Y (by omega : d - 2+2=d) hres
           rw [cons_erase hv_in] at hcast;exact hcast
         · set b_er:=b_rem.erase u;set c_er:=c.erase v;have hber_card : b_er.card=b_rem.card - 1:=Multiset.card_erase_of_mem hu_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hv_in
           have hber_sum : 2+b_er.sum=d - u:=by
             have:=congrArg Multiset.sum (cons_erase hu_in);rw [Multiset.sum_cons] at this;dsimp only [b_er];omega
           have hcer_sum : ((v - u)::ₘc_er).sum=d - u:=by
             have:=congrArg Multiset.sum (cons_erase hv_in);rw [hcsum,Multiset.sum_cons] at this;simp only [Multiset.sum_cons,c_er];omega
           have hsub:=ih (n - 1) (by omega) (d:=d - u) (w:=2) (b_rem:=b_er) (c:=(v - u)::ₘc_er)
             (by simp [hber_card,hcer_card];omega) (by simp) (by omega)
             (fun x hx => hbr_pos x (mem_of_mem_erase hx))
             (fun y hy => by
               rcases Multiset.mem_cons.mp hy with rfl | h1
               · omega
               · exact hc_pos y (mem_of_mem_erase h1))
             hber_sum hcer_sum hgap
             (by rw [show n - 1 - 1=n - 2 by omega];exact hgd_next) (Or.inr (Or.inl hc3_next))
           have hatt:=_aB (d:=d - u) (m:=u) (y0:=v) (w:=2)
             (b:=2::ₘb_er) (c:=c_er) (hbr_pos u hu_in) hu_lt_v
             (by simp [hber_card,hcer_card];omega) (by simp [hber_card,hcer_card];omega) hsub
           have hu_le_d : u≤ d:=by have:=le_sum_of_mem hu_in;omega
           have hcast:=_Y (by omega : d - u+u=d) hatt
           rw [cons_swap u 2 b_er,cons_erase hu_in,cons_erase hv_in] at hcast;exact hcast
         · set b_er:=b_rem.erase v;set c_er:=c.erase u;have hber_card : b_er.card=b_rem.card - 1:=Multiset.card_erase_of_mem hv_in;have hcer_card : c_er.card=c.card - 1:=Multiset.card_erase_of_mem hu_in
           have hcer_ne : c_er≠ 0:=Multiset.card_pos.mp (by omega)
           have hber_sum : 2+((v - u)::ₘb_er).sum=d - u:=by
             have:=congrArg Multiset.sum (cons_erase hv_in);rw [Multiset.sum_cons] at this;simp only [Multiset.sum_cons,b_er];omega
           have hcer_sum : c_er.sum=d - u:=by
             have:=congrArg Multiset.sum (cons_erase hu_in);rw [hcsum,Multiset.sum_cons] at this;dsimp only [c_er];omega
           have hsub:=ih (n - 1) (by omega) (d:=d - u) (w:=2) (b_rem:=(v - u)::ₘb_er) (c:=c_er)
             (by simp [hber_card,hcer_card];omega) hcer_ne (by omega)
             (fun x hx => by
               rcases Multiset.mem_cons.mp hx with rfl | h1
               · omega
               · exact hbr_pos x (mem_of_mem_erase h1))
             (fun y hy => hc_pos y (mem_of_mem_erase hy))
             hber_sum hcer_sum hgap
             (by rw [show n - 1 - 1=n - 2 by omega];exact hgd_next) (Or.inr (Or.inl hc3_next))
           have hsw : 2::ₘ(v - u)::ₘb_er=(v - u)::ₘ2::ₘb_er:=cons_swap _ _ _;rw [hsw] at hsub
           have hatt:=_ah (d:=d - u) (m:=u) (x0:=v) (w:=2)
             (b:=2::ₘb_er) (c:=c_er) (hc_pos u hu_in) hu_lt_v (Multiset.mem_cons_self _ _)
             (by simp [hber_card,hcer_card];omega) (by simp [hber_card,hcer_card];omega) hsub
           have hu_le_d : u≤ d:=hcsum ▸ le_sum_of_mem hu_in
           have hcast:=_Y (by omega : d - u+u=d) hatt
           rw [cons_swap v 2 b_er,cons_erase hv_in,cons_erase hu_in] at hcast;exact hcast

private lemma _b9 {d₁ d₂ p q w₁ w₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hp_card : b₁_rem.card+1+c₁.card=p+1)
   (hq_card : b₂_rem.card+1+c₂.card=q)
   (hd₁_ge : p+1≤ d₁) (_hd₂_ge : q - 1≤ d₂) (hq2 : 2≤ q)
   (ht₁ : _D d₁ (w₁ ::ₘ b₁_rem) c₁ w₁)
   (ht₂ : _F d₂ (w₂ ::ₘ b₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x=p::ₘq::ₘMultiset.replicate ((d₁ - p - 1)+(d₂ - (q - 1))) 1 ∧
     fullCycleType y=(w₁ + w₂)::ₘ(b₁_rem+b₂_rem) ∧
     fullCycleType z=c₁ + c₂ ∧
     x * y * z=1∧Transitive x y z:=by
 rcases ht₁ with ⟨x₁,y₁,z₁,g₁,u₁,hxyz₁,htr₁,_,hfx₁,hfy₁,hfz₁,hyu₁,hxu₁,_,_⟩;rcases ht₂ with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hw₂_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂];exact Multiset.mem_cons_self _ _
 rcases _f hw₂_mem with ⟨u₂0,hu₂0⟩;rcases hyf₂ u₂0 with ⟨u₂,hysc₂,hxsc₂⟩
 have hyu₂ : oL y₂ u₂ = w₂ := by rw [← _d hysc₂,hu₂0]
 have hc1_eq : (w₁ ::ₘ b₁_rem).card+c₁.card - 1=p:=by simp;omega
 have hc2_eq : (w₂ ::ₘ b₂_rem).card+c₂.card - 1=q - 1:=by simp;omega
 have hxu₂ : oL x₂ (y₂ u₂)=q - 1:=by rw [← _d hxsc₂,hgoL₂,hc2_eq]
 rw [hc1_eq] at hfx₁;rw [hc2_eq] at hfx₂;let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr u₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ u₂));let x':=_k x₁ x₂ * swap j₁ j₂;let y':=_k y₁ y₂ * swap i₁ i₂;let z':=_k z₁ z₂;have hxyz' : x' * y' * z'=1:=_aJ hxyz₁ hxyz₂ u₁ u₂;have htr' : Transitive x' y' z':=_aA hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂;have hnot_y : ¬ (_k y₁ y₂).SameCycle i₁ i₂ := _A y₁ y₂ u₁ u₂;have hnot_x : ¬ (_k x₁ x₂).SameCycle j₁ j₂ := _A x₁ x₂ (y₁ u₁) (y₂ u₂)
 have hfy' : fullCycleType y'=(w₁ + w₂)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_B (_k y₁ y₂) hnot_y;rw [_I,_a5,_am,hfy₁,hfy₂,hyu₁,hyu₂] at h
   have h2 : fullCycleType y'+({w₁}+{w₂}) =
       ((w₁ + w₂)::ₘ(b₁_rem+b₂_rem))+({w₁}+{w₂}):=by
     calc fullCycleType y'+({w₁}+{w₂})
         = fullCycleType y'+{w₁,w₂}:=by rfl
       _=(w₁ ::ₘ b₁_rem)+(w₂ ::ₘ b₂_rem)+{w₁ + w₂}:=h
       _=((w₁ + w₂)::ₘ(b₁_rem+b₂_rem))+({w₁}+{w₂}):=by
         simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_k z₁ z₂ from rfl,_I,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=p::ₘq::ₘMultiset.replicate ((d₁ - p - 1)+(d₂ - (q - 1))) 1:=by
   have h:=_B (_k x₁ x₂) hnot_x;rw [_I,_a5,_am,hfx₁,hfx₂,hxu₁,hxu₂] at h
   have hq_add : 1+(q - 1)=q:=by omega
   have hs1_eq : d₁ - p=(d₁ - p - 1)+1:=by omega
   rw [hq_add,hs1_eq,Multiset.replicate_succ] at h
   have h2 : fullCycleType x'+({1}+{q - 1}) =
       (p::ₘq::ₘMultiset.replicate ((d₁ - p - 1)+(d₂ - (q - 1))) 1)+({1}+{q - 1}):=by
     calc fullCycleType x'+({1}+{q - 1})
         = fullCycleType x'+{1,q - 1}:=by rfl
       _=(p::ₘ1::ₘMultiset.replicate (d₁ - p - 1) 1) +
           ((q - 1)::ₘMultiset.replicate (d₂ - (q - 1)) 1)+{q}:=h
       _=(p::ₘq::ₘMultiset.replicate ((d₁ - p - 1)+(d₂ - (q - 1))) 1)+({1}+{q - 1}):=by
         rw [Multiset.replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private def _N {d : ℕ} : List (List (Fin d))→ Perm (Fin d)
 | [] => 1
 | l :: ls => l.formPerm * _N ls

private lemma _bG {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
   (hne : _N L x≠ x) : ∃ l ∈ L,x ∈ l:=by
 induction L with
 | nil => simp [_N] at hne
 | cons l ls ih =>
   by_cases hls : _N ls x=x
   · refine ⟨l,by simp,?_⟩
     by_contra hnot
     have hl : l.formPerm x≠ x:=by
       simpa [_N,Perm.mul_apply,hls] using hne
     exact hl (List.formPerm_apply_of_notMem hnot)
   · rcases ih hls with ⟨l',hl',hxl'⟩;exact ⟨l',List.mem_cons_of_mem _ hl',hxl'⟩

private lemma _bz {d : ℕ} (L : List (List (Fin d)))
   (hnodup : ∀ l ∈ L,l.Nodup) (hlen : ∀ l ∈ L,2≤ l.length)
   (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2)) :
   (_N L).cycleType=(L.map List.length : Multiset ℕ):=by
 induction L with
 | nil => simp [_N]
 | cons l ls ih =>
   rw [pairwise_cons] at hdisj
   have hl_nd : l.Nodup:=hnodup l (by simp)
   have hl_len : 2≤ l.length:=hlen l (by simp)
   have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (_N ls):=by
     intro x
     by_cases hx : x ∈ l
     · right;by_contra hne;rcases _bG ls x hne with ⟨l',hl',hxl'⟩;exact hdisj.1 l' hl' x hx hxl'
     · left;exact List.formPerm_apply_of_notMem hx
   have hcyc : l.formPerm.cycleType={l.length}:=by
     have hc:=(List.isCycle_formPerm hl_nd hl_len).cycleType
     have hcard : l.formPerm.support.card=l.length:=by
       rw [List.support_formPerm_of_nodup l hl_nd
         (by intro x hx;have:=congrArg List.length hx;simp at this;omega)]
       exact List.toFinset_card_of_nodup hl_nd
     rw [hc,hcard]
   have hih:=ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
     (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
   simp only [_N,hdisj_perm.cycleType_mul,hcyc,hih,List.map_cons,
     singleton_add]
   rfl

private def _ai {d : ℕ} (y z : Perm (Fin d)) : List Bool→ Perm (Fin d)
 | [] => 1
 | false :: ps => y * _ai y z ps
 | true :: ps => z * _ai y z ps

private def _bt {d : ℕ} (y z : Perm (Fin d)) : List Bool→ Fin d→ Fin d
 | [],v => v
 | false :: ps,v => y (_bt y z ps v)
 | true :: ps,v => z (_bt y z ps v)

private lemma _b2 {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
   _ai y z ps v=_bt y z ps v:=by
 induction ps with
 | nil => rfl
 | cons b ps ih => cases b <;> simp [_ai,_bt,ih]

private lemma _bS {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
   _ai y z ps ∈ Subgroup.closure ({y,z} : Set (Perm (Fin d))):=by
 induction ps with
 | nil => exact Subgroup.one_mem _
 | cons b ps ih =>
   cases b
   · exact Subgroup.mul_mem _ (subset_closure (by simp)) ih
   · exact Subgroup.mul_mem _ (subset_closure (by simp)) ih

private def _aN {d : ℕ} (fy fz : Fin d→ Fin d) : List Bool→ Fin d→ Fin d
 | [],v => v
 | false :: ps,v => fy (_aN fy fz ps v)
 | true :: ps,v => fz (_aN fy fz ps v)

private lemma _aO {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d→ Fin d)
   (hy : ∀ v,y v=fy v) (hz : ∀ v,z v=fz v) (ps : List Bool) (v : Fin d) :
   _bt y z ps v=_aN fy fz ps v:=by
 induction ps with
 | nil => rfl
 | cons b ps ih => cases b <;> simp [_bt,_aN,hy,hz,ih]

private lemma _a8 {d : ℕ} (p : Perm (Fin d))
   (L : List (List (Fin d))) (hp : p=_N L)
   (hnodup : ∀ l ∈ L,l.Nodup) (hlen : ∀ l ∈ L,2≤ l.length)
   (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2)) :
   fullCycleType p=(L.map List.length : Multiset ℕ) +
     Multiset.replicate (d - (L.map List.length).sum) 1:=by
 subst hp;simp only [fullCycleType,_bz L hnodup hlen hdisj,sum_coe]

private def _bi (d q p s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=q::ₘp::ₘMultiset.replicate s 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u=1∧oL x (y u)=p

private def _bf (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (u₁ u₂ : Fin d),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=b∧fullCycleType z=c ∧
   oL y u₁ = 1∧oL y u₂ = 1∧u₁ ≠ u₂ ∧
   oL x (y u₁)=p∧oL x (y u₂)=q ∧ ¬ x.SameCycle (y u₁) (y u₂)

private lemma _bi.toRealizable {d q p s : ℕ} {b c : Multiset ℕ}
   (h : _bi d q p s b c) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,_,hxyz,htr,hfx,hfy,hfz,_,_⟩;exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩

private lemma _aT {d₁ d₂ p₁ q₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk₂ : b₂_rem.card+1+c₂.card - 1=k₂)
   (h1 : _bf d₁ p₁ q₁ s₁ (1::ₘ1::ₘb₁_rem) c₁)
   (h2 : _F d₂ (w₂ ::ₘ b₂_rem) c₂) :
   _bi (d₁ + d₂) (q₁ + k₂) p₁ (s₁ + (d₂ - k₂))
     (1::ₘ(w₂ + 1)::ₘ(b₁_rem+b₂_rem)) (c₁ + c₂):=by
 rcases h1 with ⟨x₁,y₁,z₁,u₁,u₂,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,
   hyu₁,hyu₂,hne_u,hxu₁,hxu₂,hnx_u⟩
 rcases h2 with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hk2_eq : (w₂ ::ₘ b₂_rem).card+c₂.card - 1=k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂;have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂];exact Multiset.mem_cons_self _ _
 rcases _f hw2_mem with ⟨v₂0,hv₂0⟩;rcases hyf₂ v₂0 with ⟨v₂,hyv₂_sc,hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← _d hyv₂_sc,hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂)=k₂ := by rw [← _d hxv₂_sc,hgoL₂]
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₂);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₂));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ v₂));let x':=_k x₁ x₂ * swap j₁ j₂;let y':=_k y₁ y₂ * swap i₁ i₂;let z':=_k z₁ z₂;have hxyz' : x' * y' * z'=1:=_aJ hxyz₁ hxyz₂ u₂ v₂;have htr' : Transitive x' y' z':=_aA hxyz₁ hxyz₂ htr₁ htr₂ u₂ v₂;have hnot_y : ¬ (_k y₁ y₂).SameCycle i₁ i₂ := _A y₁ y₂ u₂ v₂;have hnot_x : ¬ (_k x₁ x₂).SameCycle j₁ j₂ := _A x₁ x₂ (y₁ u₂) (y₂ v₂)
 have hfy' : fullCycleType y'=1::ₘ(w₂ + 1)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_B (_k y₁ y₂) hnot_y;rw [_I,_a5,_am,hfy₁,hfy₂,hyu₂,hyv₂] at h
   have h2 : fullCycleType y'+({1}+{w₂}) =
       (1::ₘ(w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
     calc fullCycleType y'+({1}+{w₂})
         = fullCycleType y'+{1,w₂}:=by rfl
       _=(1::ₘ1::ₘb₁_rem)+(w₂ ::ₘ b₂_rem)+{1+w₂}:=h
       _=(1::ₘ(w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
         rw [show 1+w₂ = w₂ + 1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_k z₁ z₂ from rfl,_I,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=(q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1:=by
   have h:=_B (_k x₁ x₂) hnot_x;rw [_I,_a5,_am,hfx₁,hfx₂,hxu₂,hxv₂] at h
   have h2 : fullCycleType x'+({q₁}+{k₂}) =
       ((q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1)+({q₁}+{k₂}):=by
     calc fullCycleType x'+({q₁}+{k₂})
         = fullCycleType x'+{q₁,k₂}:=by rfl
       _=(p₁ ::ₘ q₁ ::ₘ Multiset.replicate s₁ 1) +
           (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1)+{q₁ + k₂}:=h
       _=((q₁ + k₂)::ₘp₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1)+({q₁}+{k₂}):=by
         rw [Multiset.replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 let u' : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);have hyu₁_fix : y₁ u₁ = u₁ := (_H y₁ u₁).mp hyu₁;have hyu₂_fix : y₁ u₂ = u₂ := (_H y₁ u₂).mp hyu₂
 have hny1 : ¬ (_k y₁ y₂).SameCycle i₁ u':=by
   rw [_ao];intro hsc;obtain ⟨n,hn⟩:=hsc.exists_nat_pow_eq
   have hfix : ∀ m : ℕ,(y₁ ^ m) u₂ = u₂ := by
     intro m;induction m with
     | zero => simp
     | succ m ih => rw [pow_succ',Perm.mul_apply,ih,hyu₂_fix]
   rw [hfix n] at hn;exact hne_u hn.symm
 have hny2 : ¬ (_k y₁ y₂).SameCycle i₂ u':=fun h =>
   _A y₁ y₂ u₁ v₂ h.symm
 have hyu' : oL y' u'=1:=by
   rw [_L (_k y₁ y₂) hny1 hny2,_a5,hyu₁]
 have hy'_u' : y' u'=finSumFinEquiv (Sum.inl (y₁ u₁)):=by
   have hne1 : u'≠ i₁ := fun h => hny1 (h ▸ SameCycle.refl _ _);have hne2 : u'≠ i₂ := fun h => hny2 (h ▸ SameCycle.refl _ _);change _k y₁ y₂ (swap i₁ i₂ u')=finSumFinEquiv (Sum.inl (y₁ u₁));rw [swap_apply_of_ne_of_ne hne1 hne2,_aF]
 have hnx1 : ¬ (_k x₁ x₂).SameCycle j₁ (y' u'):=by
   rw [hy'_u',_ao];exact fun h => hnx_u h.symm
 have hnx2 : ¬ (_k x₁ x₂).SameCycle j₂ (y' u'):=by
   rw [hy'_u'];exact fun h => _A x₁ x₂ (y₁ u₁) (y₂ v₂) h.symm
 have hxu' : oL x' (y' u')=p₁ := by
   rw [_L (_k x₁ x₂) hnx1 hnx2,hy'_u',_a5,hxu₁]
 exact ⟨x',y',z',u',hxyz',htr',hfx',hfy',hfz',hyu',hxu'⟩

private lemma _aP {d₁ d₂ q₁ p₁ s₁ w₂ k₂ : ℕ}
   {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
   (hk₂ : b₂_rem.card+1+c₂.card - 1=k₂)
   (h1 : _bi d₁ q₁ p₁ s₁ (1::ₘb₁_rem) c₁)
   (h2 : _F d₂ (w₂ ::ₘ b₂_rem) c₂) :
   ∃ x y z : Perm (Fin (d₁ + d₂)),
     fullCycleType x=q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1 ∧
     fullCycleType y=(w₂ + 1)::ₘ(b₁_rem+b₂_rem) ∧
     fullCycleType z=c₁ + c₂ ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h1 with ⟨x₁,y₁,z₁,u₁,hxyz₁,htr₁,hfx₁,hfy₁,hfz₁,hyu₁,hxu₁⟩;rcases h2 with ⟨x₂,y₂,z₂,g₂,hxyz₂,htr₂,hgoL₂,hfx₂,hfy₂,hfz₂,hyf₂,_⟩
 have hk2_eq : (w₂ ::ₘ b₂_rem).card+c₂.card - 1=k₂ := by simpa using hk₂
 rw [hk2_eq] at hgoL₂ hfx₂;have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂];exact Multiset.mem_cons_self _ _
 rcases _f hw2_mem with ⟨v₂0,hv₂0⟩;rcases hyf₂ v₂0 with ⟨v₂,hyv₂_sc,hxv₂_sc⟩
 have hyv₂ : oL y₂ v₂ = w₂ := by rw [← _d hyv₂_sc,hv₂0]
 have hxv₂ : oL x₂ (y₂ v₂)=k₂ := by rw [← _d hxv₂_sc,hgoL₂]
 let i₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl u₁);let i₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr v₂);let j₁ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂ : Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr (y₂ v₂));let x':=_k x₁ x₂ * swap j₁ j₂;let y':=_k y₁ y₂ * swap i₁ i₂;let z':=_k z₁ z₂;have hxyz' : x' * y' * z'=1:=_aJ hxyz₁ hxyz₂ u₁ v₂;have htr' : Transitive x' y' z':=_aA hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂;have hnot_y : ¬ (_k y₁ y₂).SameCycle i₁ i₂ := _A y₁ y₂ u₁ v₂;have hnot_x : ¬ (_k x₁ x₂).SameCycle j₁ j₂ := _A x₁ x₂ (y₁ u₁) (y₂ v₂)
 have hfy' : fullCycleType y'=(w₂ + 1)::ₘ(b₁_rem+b₂_rem):=by
   have h:=_B (_k y₁ y₂) hnot_y;rw [_I,_a5,_am,hfy₁,hfy₂,hyu₁,hyv₂] at h
   have h2 : fullCycleType y'+({1}+{w₂}) =
       ((w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
     calc fullCycleType y'+({1}+{w₂})
         = fullCycleType y'+{1,w₂}:=by rfl
       _=(1::ₘb₁_rem)+(w₂ ::ₘ b₂_rem)+{1+w₂}:=h
       _=((w₂ + 1)::ₘ(b₁_rem+b₂_rem))+({1}+{w₂}):=by
         rw [show 1+w₂ = w₂ + 1 by omega];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz' : fullCycleType z'=c₁ + c₂ := by
   rw [show z'=_k z₁ z₂ from rfl,_I,hfz₁,hfz₂]
 have hfx' : fullCycleType x'=q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1:=by
   have h:=_B (_k x₁ x₂) hnot_x;rw [_I,_a5,_am,hfx₁,hfx₂,hxu₁,hxv₂] at h
   have h2 : fullCycleType x'+({p₁}+{k₂}) =
       (q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1)+({p₁}+{k₂}):=by
     calc fullCycleType x'+({p₁}+{k₂})
         = fullCycleType x'+{p₁,k₂}:=by rfl
       _=(q₁ ::ₘ p₁ ::ₘ Multiset.replicate s₁ 1) +
           (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1)+{p₁ + k₂}:=h
       _=(q₁ ::ₘ (p₁ + k₂)::ₘMultiset.replicate (s₁ + (d₂ - k₂)) 1)+({p₁}+{k₂}):=by
         rw [Multiset.replicate_add];simp only [← singleton_add];abel
   exact add_right_cancel h2
 exact ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩

private lemma _ca {d : ℕ} (x : Perm (Fin d)) (fx : Fin d→ Fin d)
   (hfx_val : ∀ v : Fin d,x v=fx v)
   (u : Fin d) (r : ℕ) (hr : 0 < r)
   (hcyc : (fx^[r]) u=u)
   (hmin : ∀ k : Fin r,0 < k.val→ (fx^[k.val]) u≠ u) :
   oL x u=r∧_E x u=Finset.univ.image (fun k : Fin r => (x^[k.val]) u):=by
 have hfx_iter : ∀ n v,(x^[n]) v=(fx^[n]) v:=by
   intro n;induction n with
   | zero => intro _;rfl
   | succ n ih => intro v;rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];exact hfx_val _
 have hcyc' : (x^[r]) u=u:=by rw [hfx_iter];exact hcyc
 have hmin' : ∀ k : Fin r,0 < k.val→ (x^[k.val]) u≠ u:=fun k hk => by rw [hfx_iter];exact hmin k hk
 have hinj : Function.Injective (fun k : Fin r => (x^[k.val]) u):=by
   intro a b hab
   by_contra hne
   rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
   · have h1 : (x^[b.val - a.val]) ((x^[a.val]) u)=(x^[a.val]) u:=by
       rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_lt hlt)];exact hab.symm
     have h2 : (x^[a.val]) ((x^[b.val - a.val]) u)=(x^[a.val]) u:=by
       rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply];exact h1
     exact hmin' ⟨b.val - a.val,by omega⟩ (show 0 < b.val - a.val by omega)
       ((x.bijective.iterate a.val).1 h2)
   · have h1 : (x^[a.val - b.val]) ((x^[b.val]) u)=(x^[b.val]) u:=by
       rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_lt hlt)];exact hab
     have h2 : (x^[b.val]) ((x^[a.val - b.val]) u)=(x^[b.val]) u:=by
       rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply];exact h1
     exact hmin' ⟨a.val - b.val,by omega⟩ (show 0 < a.val - b.val by omega)
       ((x.bijective.iterate b.val).1 h2)
 have horb : _E x u=Finset.univ.image (fun k : Fin r => (x^[k.val]) u):=by
   ext v;simp only [_l,mem_image,mem_univ,true_and]
   constructor
   · intro hv;obtain ⟨n,rfl⟩:=hv.exists_nat_pow_eq;refine ⟨⟨n % r,Nat.mod_lt n hr⟩,?_⟩
     have hper : ∀ m : ℕ,(x ^ (r * m)) u=u:=by
       have hrpow : (x ^ r) u=u:=by rw [Equiv.Perm.coe_pow];exact hcyc'
       intro m;induction m with
       | zero => simp
       | succ k ih => rw [Nat.mul_succ,pow_add,Perm.mul_apply,hrpow,ih]
     have hdiv : n=n % r+r * (n / r):=(Nat.mod_add_div n r).symm
     conv_rhs => rw [hdiv,pow_add,Perm.mul_apply,hper]
     rw [Equiv.Perm.coe_pow]
   · rintro ⟨k,rfl⟩
     exact ⟨(k.val : ℤ),by rw [zpow_natCast,Equiv.Perm.coe_pow]⟩
 exact ⟨by rw [oL,horb,card_image_of_injective _ hinj,card_univ,Fintype.card_fin],horb⟩

private lemma _cs {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
   (fy fz fx : Fin d→ Fin d) (paths : Fin d→ List Bool)
   (hfy_val : ∀ v : Fin d,y v=fy v)
   (hfz_val : ∀ v : Fin d,z v=fz v)
   (hfx_val : ∀ v : Fin d,x v=fx v)
   (hx_eq : ∀ v : Fin d,fy (fz (fx v))=v)
   (hpaths : ∀ v : Fin d,_aN fy fz (paths v) ⟨0,hd⟩=v) :
   x * y * z=1∧Transitive x y z:=by
 have hmul_yzx : (y * z) * x=1:=Equiv.ext fun v => by
   change y (z (x v))=v;rw [hfx_val,hfz_val,hfy_val];exact hx_eq v
 have hxyz : x * y * z=1:=by
   have hx_inv : x=(y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx;rw [hx_inv,mul_assoc,inv_mul_cancel]
 refine ⟨hxyz,?_⟩;rw [_z hxyz];let u₀ : Fin d:=⟨0,hd⟩;intro i j
 have hgi : _ai y z (paths i) u₀ = i:=by
   rw [_b2,_aO y z fy fz hfy_val hfz_val];exact hpaths i
 have hgj : _ai y z (paths j) u₀ = j:=by
   rw [_b2,_aO y z fy fz hfy_val hfz_val];exact hpaths j
 refine ⟨_ai y z (paths j) * (_ai y z (paths i))⁻¹,
   Subgroup.mul_mem _ (_bS y z (paths j))
     (Subgroup.inv_mem _ (_bS y z (paths i))),?_⟩
 change _ai y z (paths j) ((_ai y z (paths i))⁻¹ i)=j
 have hinv : (_ai y z (paths i))⁻¹ i=u₀ :=
   ((_ai y z (paths i)).symm_apply_eq).mpr hgi.symm
 rw [hinv,hgj]

private lemma _cb {d p q s : ℕ} (hd : 1 < d) (hp : 0 < p) (hq : 0 < q)
   (Ly Lz Lx : List (List (Fin d)))
   (fy fz fx : Fin d→ Fin d) (paths : Fin d→ List Bool)
   (b c : Multiset ℕ)
   (hLy : (∀ l ∈ Ly,l.Nodup)∧(∀ l ∈ Ly,2≤ l.length) ∧
     Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2))
   (hLz : (∀ l ∈ Lz,l.Nodup)∧(∀ l ∈ Lz,2≤ l.length) ∧
     Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2))
   (hLx : (∀ l ∈ Lx,l.Nodup)∧(∀ l ∈ Lx,2≤ l.length) ∧
     Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1,x ∉ l2))
   (hfy_val : ∀ v : Fin d,_N Ly v=fy v)
   (hfz_val : ∀ v : Fin d,_N Lz v=fz v)
   (hfx_val : ∀ v : Fin d,_N Lx v=fx v)
   (hx_eq : ∀ v : Fin d,fy (fz (fx v))=v)
   (hpaths : ∀ v : Fin d,_aN fy fz (paths v) ⟨0,by omega⟩=v)
   (hfx : (Lx.map List.length : Multiset ℕ) +
     Multiset.replicate (d - (Lx.map List.length).sum) 1=p::ₘq::ₘMultiset.replicate s 1)
   (hfy : (Ly.map List.length : Multiset ℕ) +
     Multiset.replicate (d - (Ly.map List.length).sum) 1=b)
   (hfz : (Lz.map List.length : Multiset ℕ) +
     Multiset.replicate (d - (Lz.map List.length).sum) 1=c)
   (hy0 : fy ⟨0,by omega⟩=⟨0,by omega⟩)
   (hy1 : fy ⟨1,hd⟩=⟨1,hd⟩)
   (hxp_cyc : (fx^[p]) ⟨0,by omega⟩=⟨0,by omega⟩)
   (hxp_min : ∀ k : Fin p,0 < k.val→ (fx^[k.val]) ⟨0,by omega⟩≠ ⟨0,by omega⟩)
   (hxq_cyc : (fx^[q]) ⟨1,hd⟩=⟨1,hd⟩)
   (hxq_min : ∀ k : Fin q,0 < k.val→ (fx^[k.val]) ⟨1,hd⟩≠ ⟨1,hd⟩)
   (hnx : ∀ k : Fin p,(fx^[k.val]) ⟨0,by omega⟩≠ ⟨1,hd⟩) :
   _bf d p q s b c:=by
 let y:=_N Ly;let z:=_N Lz;let x:=_N Lx
 let u₁ : Fin d:=⟨0,by omega⟩;let u₂ : Fin d:=⟨1,hd⟩
 have htr:=_cs (by omega) x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
 have hy_u₁ : y u₁ = u₁ := by rw [hfy_val];exact hy0
 have hy_u₂ : y u₂ = u₂ := by rw [hfy_val];exact hy1
 have h1:=_ca x fx hfx_val u₁ p hp hxp_cyc hxp_min;have h2:=_ca x fx hfx_val u₂ q hq hxq_cyc hxq_min
 have hfx_iter : ∀ n v,(x^[n]) v=(fx^[n]) v:=by
   intro n;induction n with
   | zero => intro _;rfl
   | succ n ih => intro v;rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];exact hfx_val _
 have hnx_sc : ¬ x.SameCycle (y u₁) (y u₂):=by
   rw [hy_u₁,hy_u₂];intro hsc;have hmem : u₂ ∈ _E x u₁ := _l.mpr hsc;rw [h1.2,mem_image] at hmem;rcases hmem with ⟨k,_,hk⟩;rw [hfx_iter] at hk;exact hnx k hk
 refine ⟨x,y,z,u₁,u₂,htr.1,htr.2,?_,?_,?_,
   (_H y u₁).mpr hy_u₁,(_H y u₂).mpr hy_u₂,
   by simp [u₁,u₂],by rw [hy_u₁];exact h1.1,by rw [hy_u₂];exact h2.1,hnx_sc⟩
 · rw [_a8 x Lx rfl hLx.1 hLx.2.1 hLx.2.2,hfx]
 · rw [_a8 y Ly rfl hLy.1 hLy.2.1 hLy.2.2,hfy]
 · rw [_a8 z Lz rfl hLz.1 hLz.2.1 hLz.2.2,hfz]

private lemma _bT (a : ℕ) (l : List ℕ) :
   ((a :: l : List ℕ) : Multiset ℕ)=a::ₘ(l : Multiset ℕ):=rfl

private lemma _q {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L,a≤ x) :
   L.length * a≤ L.sum:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _ag {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L,x≤ a) :
   L.sum≤ L.length * a:=by
 induction L with
 | nil => simp
 | cons x t ih =>
   have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy => h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega

private lemma _a6 (L : List ℕ) : List.Forall₂ (· ≤ ·) L L:=by
 induction L with
 | nil => exact List.Forall₂.nil
 | cons _ _ ih => exact List.Forall₂.cons le_rfl ih

private lemma _bA (L : List ℕ) :
   List.Forall₂ (· ≤ ·) (L.map (fun x => x - 1)) L:=by
 induction L with
 | nil => exact List.Forall₂.nil
 | cons x _ ih => exact List.Forall₂.cons (Nat.sub_le x 1) ih

private lemma _av {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
   (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
   List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂):=by
 induction h₁ with
 | nil => exact h₂
 | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma _aw {A B C : List ℕ}
   (h1 : List.Forall₂ (· ≤ ·) A B) (h2 : List.Forall₂ (· ≤ ·) B C) :
   List.Forall₂ (· ≤ ·) A C:=by
 induction h1 generalizing C with
 | nil => cases h2;exact List.Forall₂.nil
 | cons hab _ ih =>
   cases h2 with
   | cons hbc h2p => exact List.Forall₂.cons (le_trans hab hbc) (ih h2p)

private lemma _cl {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
   (h : List.Forall₂ R l m) (n : ℕ) : List.Forall₂ R (l.take n) (m.take n):=by
 induction h generalizing n with
 | nil => simp
 | cons hr _ ih =>
   cases n with
   | zero => simp
   | succ n => exact List.Forall₂.cons hr (ih n)

private lemma _ck {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
   (h : List.Forall₂ R l m) (n : ℕ) : List.Forall₂ R (l.drop n) (m.drop n):=by
 induction h generalizing n with
 | nil => simp
 | cons hr hp ih =>
   cases n with
   | zero => exact List.Forall₂.cons hr hp
   | succ n => exact ih n

private lemma _c5 {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
   (h : List.Forall₂ R l m) (i : ℕ) : List.Forall₂ R (l.eraseIdx i) (m.eraseIdx i):=by
 induction h generalizing i with
 | nil => simp
 | cons hr hp ih =>
   cases i with
   | zero => exact hp
   | succ i => exact List.Forall₂.cons hr (ih i)

private lemma _bb {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
   (h : List.Forall₂ R l m) {i : ℕ} (hi1 : i < l.length) (hi2 : i < m.length) :
   R l[i] m[i]:=by
 induction h generalizing i with
 | nil => simp at hi1
 | cons hr _ ih =>
   cases i with
   | zero => exact hr
   | succ i => exact ih (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

private lemma _aQ {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
   (l[i] :: l.eraseIdx i).Perm l:=by
 induction l generalizing i with
 | nil => simp at hi
 | cons a t ih =>
   cases i with
   | zero => simp
   | succ i =>
     simp only [List.getElem_cons_succ,List.eraseIdx_cons_succ]
     exact (List.Perm.swap a (t[i]'(Nat.lt_of_succ_lt_succ hi)) _).trans
       (List.Perm.cons a (ih (Nat.lt_of_succ_lt_succ hi)))

private lemma _bs {o1 o3 t : ℕ} (ho1 : 2≤ o1) (ho3 : 1≤ o3)
   (ht2 : 2≤ t) (ht_le : t≤ 2 * o1+3 * o3 - 2) :
   ∃ a1 a3 : ℕ,a1≤ o1∧a3≤ o3∧2 * a1+3 * a3=t:=by
 by_cases hpar : t % 2=0
 · by_cases hsm : t / 2≤ o1
   · exact ⟨t / 2,0,hsm,by omega,by omega⟩
   · set k:=(t - 2 * o1+5) / 6
     exact ⟨(t - 6 * k) / 2,2 * k,by omega,by omega,by omega⟩
 · by_cases hsm : (t - 3) / 2≤ o1
   · exact ⟨(t - 3) / 2,1,hsm,by omega,by omega⟩
   · set k:=(t - 3 - 2 * o1+5) / 6
     exact ⟨(t - 3 - 6 * k) / 2,2 * k+1,by omega,by omega,by omega⟩

private lemma _c6 {p q s b1 m cLen W vp dp : ℕ}
   (hcard : 2 * (2 * m+(cLen - m))+s=p+q - b1)
   (hcLen : m≤ cLen) (hval_ge : p - b1 - (s - W)≤ vp) (hPw : vp≤ p)
   (hW_le_s : W≤ s) (hdp_le : dp≤ b1) (hdp_ge : dp=b1∨dp=p - vp) :
   2 * cLen+W+2 * m - vp≤ q - (b1 - dp):=by
 rcases hdp_ge with rfl | rfl <;> omega

private lemma _ct {d : ℕ} {a : Multiset ℕ}
   (ha : Branch d a) (ha4 : 4≤ a.card)
   (hr2 : (a.filter (2≤ ·)).card=2) (h2na : 2 ∉ a) (h3na : 3 ∉ a) :
   ∃ p q s : ℕ,4≤ p∧p≤ q∧2≤ s∧a=p::ₘq::ₘMultiset.replicate s 1 ∧
     p+q+s=d∧a.card=s+2:=by
 have hne : a.filter (2≤ ·)≠ 0:=Multiset.card_pos.mp (by omega)
 rcases exists_mem_of_ne_zero hne with ⟨u,huf⟩
 have her_card : ((a.filter (2≤ ·)).erase u).card=1:=by
   rw [Multiset.card_erase_of_mem huf,hr2];rfl
 rcases card_eq_one.mp her_card with ⟨v,hv_eq⟩
 have hvf : v ∈ a.filter (2≤ ·) :=
   mem_of_mem_erase (hv_eq ▸ Multiset.mem_singleton_self v)
 have hu4 : 4≤ u:=by
   have hua:=(Multiset.mem_filter.mp huf).1;have hu2:=(Multiset.mem_filter.mp huf).2;have h2 : u≠ 2:=fun h => h2na (h ▸ hua);have h3 : u≠ 3:=fun h => h3na (h ▸ hua);omega
 have hv4 : 4≤ v:=by
   have hva:=(Multiset.mem_filter.mp hvf).1;have hv2:=(Multiset.mem_filter.mp hvf).2;have h2 : v≠ 2:=fun h => h2na (h ▸ hva);have h3 : v≠ 3:=fun h => h3na (h ▸ hva);omega
 have hf_eq : a.filter (2≤ ·)=u::ₘ{v}:=by rw [← cons_erase huf,hv_eq]
 have h1_eq : a.filter (fun x => ¬ 2≤ x) =
     Multiset.replicate (a.filter (fun x => ¬ 2≤ x)).card 1:=by
   rw [Multiset.eq_replicate_card];intro x hx;have hxa:=(Multiset.mem_filter.mp hx).1;have hxn:=(Multiset.mem_filter.mp hx).2;have:=ha.1 x hxa;omega
 set s:=(a.filter (fun x => ¬ 2≤ x)).card
 have ha_uv : a=u::ₘv::ₘMultiset.replicate s 1:=by
   have hpart:=(Multiset.filter_add_not (2≤ ·) a).symm;rw [hf_eq,h1_eq] at hpart;simpa [cons_add] using hpart
 by_cases huv : u≤ v
 · refine ⟨u,v,s,hu4,huv,?_,ha_uv,?_,?_⟩
   · have:=congrArg Multiset.card ha_uv;simp at this;omega
   · have:=congrArg Multiset.sum ha_uv;rw [ha.2.1] at this;simp at this;omega
   · have:=congrArg Multiset.card ha_uv;simp at this;omega
 · have ha_vu : a=v::ₘu::ₘMultiset.replicate s 1:=by
     rw [ha_uv,cons_swap]
   refine ⟨v,u,s,hv4,by omega,?_,ha_vu,?_,?_⟩
   · have:=congrArg Multiset.card ha_vu;simp at this;omega
   · have:=congrArg Multiset.sum ha_vu;rw [ha.2.1] at this;simp at this;omega
   · have:=congrArg Multiset.card ha_vu;simp at this;omega

private lemma _g.toRealizable {d p q s : ℕ} {bC bP bQ : List ℕ} {b c : Multiset ℕ}
   (hb : ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ)=b)
   (hc : Multiset.replicate (d / 2) 2=c)
   (h : _g d p q s bC bP bQ) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,_,_,_,_,_,hxyz,htr,hfx,hfy,hfz,_⟩
 exact ⟨x,y,z,hfx,by rw [hfy,hb],by rw [hfz,hc],hxyz,htr⟩

private lemma _g.add_white_leaf_p {d p q s : ℕ} {bC bP bQ : List ℕ}
   (hCne : bC≠ []) (hd2 : 2≤ d)
   (h : _g d p q s bC bP bQ) :
   ∃ x y z : Perm (Fin (d+1)),
     fullCycleType x=(p+1)::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=1::ₘ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
     fullCycleType z=3::ₘMultiset.replicate (d / 2 - 1) 2 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd_even,
   hfp,_,_,hmC,_,_,_,hiC,_,_⟩
 have huC_ne : uC≠ []:=by intro h0;rw [h0] at hmC;exact hCne hmC.symm
 rcases exists_cons_of_ne_nil huC_ne with ⟨u0,rest,huC_eq⟩;rcases (hiC u0 (huC_eq ▸ List.mem_cons_self)).1 with ⟨a,_,hxa⟩
 have hza : oL z a=2:=by
   have hmem : oL z a ∈ fullCycleType z:=_ab z a;rw [hfz,Multiset.mem_replicate] at hmem;exact hmem.2
 have hxya : oL x (y a)=p:=by rw [_d hxa,hfp]
 rcases _bK hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,_,_,_,_,_,_⟩;let x1:=_i x * swap (y a).succ (0 : Fin (d+1));let y1:=_i y;let z1:=swap a.succ (0 : Fin (d+1)) * _i z
 have hfx1' : fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [hxya,hfx] at h1
   have h2 : fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfy1' : fullCycleType y1=1::ₘ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ):=by
   rw [hfy1,hfy];simp only [← singleton_add];abel
 have hfz1' : fullCycleType z1=3::ₘMultiset.replicate (d / 2 - 1) 2:=by
   have h1:=hfz1;rw [hza,hfz] at h1
   have hsub : d / 2=(d / 2 - 1)+1:=by omega
   rw [hsub,Multiset.replicate_succ] at h1
   have h2 : fullCycleType z1+{2}=(3::ₘMultiset.replicate (d / 2 - 1) 2)+{2}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 exact ⟨x1,y1,z1,hfx1',hfy1',hfz1',hxyz1,htr1⟩

private lemma _aR {L : List ℕ} (hpos : ∀ x ∈ L,1≤ x) :
   (L.filter (fun x => decide (Even x))).length≤ L.sum - L.length ∧
   Even (L.sum - L.length - (L.filter (fun x => decide (Even x))).length):=by
 have hid:=_ax hpos
 have hle : L.length≤ L.sum:=by
   have:=_q (L:=L) (a:=1) hpos;omega
 refine ⟨by omega,?_⟩
 refine ⟨(L.map (fun x => (x - 1) / 2)).sum,?_⟩;omega

private lemma _af {C : List ℕ} (hC2 : ∀ x ∈ C,2≤ x) :
   (C.filter (fun x => decide (Odd x))).length≤ C.sum - 2 * C.length ∧
   2 * C.length≤ C.sum:=by
 induction C with
 | nil => simp
 | cons a t ih =>
   have ha:=hC2 a (List.mem_cons_self);have ⟨ho,hs⟩:=ih (fun x hx => hC2 x (List.mem_cons_of_mem _ hx))
   by_cases hao : Odd a
   · have ha3 : 3≤ a:=by rcases hao with ⟨k,rfl⟩;omega
     simp [hao];omega
   · simp [hao];omega

private lemma _a1 {p q s : ℕ} {C Q : List ℕ}
   (hp1 : 1≤ p) (hClen : C.length=p) (hC2 : ∀ x ∈ C,2≤ x)
   (hCge3 : ∃ x ∈ C,3≤ x) (hQ1 : ∀ x ∈ Q,1≤ x)
   (hQodd_pos : 1≤ (Q.filter (fun x => decide (Odd x))).length)
   (hCodd_le : (C.filter (fun x => decide (Odd x))).length ≤
     (Q.filter (fun x => decide (Odd x))).length)
   (hcard : 2 * (C.length+Q.length)+s=p+q)
   (hsum : C.sum+Q.sum=p+q+s) :
   _g (p+q+s) p q s C [] Q:=by
 have hCne : C≠ []:=by intro h0;rw [h0] at hClen;simp at hClen;omega
 have hQne : Q≠ []:=by intro h0;rw [h0] at hQodd_pos;simp at hQodd_pos
 have ⟨hCodd_le_ex,hC2len⟩:=_af hC2
 have hCex_pos : 1≤ C.sum - 2 * C.length:=by
   rcases hCge3 with ⟨x,hxC,hx3⟩;rcases List.append_of_mem hxC with ⟨l1,l2,rfl⟩
   have h1:=(_af (C:=l1) (fun y hy => hC2 y (by simp [hy]))).2
   have h2:=(_af (C:=l2) (fun y hy => hC2 y (by simp [hy]))).2
   simp only [sum_append,List.sum_cons,length_append,length_cons] at *
   omega
 have ⟨hfeQ_le,hfeQ_ev⟩:=_aR hQ1;have hfoeQ:=_ar Q
 have hQlen_le_sum : Q.length≤ Q.sum:=by
   have:=_q (L:=Q) (a:=1) hQ1;omega
 set feQ:=(Q.filter (fun x => decide (Even x))).length;set T:=Q.sum - Q.length
 by_cases hcase : T≤ feQ+2 * s
 · refine _aH (lp:=0) (lq:=s) (dpP:=0) (dpQ:=feQ) hCne hC2
     (fun _ h => absurd h (List.not_mem_nil)) hQ1 (zero_add s) (by simp [hClen])
     (by simp [hClen];omega) (fun _ => rfl) (fun h => absurd rfl h)
     (fun h => absurd h hQne) (fun _ => by omega) (by simp) (by simp) (by simp) (by simp)
     le_rfl hfeQ_le hfeQ_ev (by omega) (by simp;omega) (by simp;exact hsum)
 · refine _aH (lp:=0) (lq:=s) (dpP:=0) (dpQ:=T - 2 * s) hCne hC2
     (fun _ h => absurd h (List.not_mem_nil)) hQ1 (zero_add s) (by simp [hClen])
     (by simp [hClen];omega) (fun _ => rfl) (fun h => absurd rfl h)
     (fun h => absurd h hQne) (fun _ => by omega) (by simp) (by simp) (by simp) (by simp)
     (by omega) (by omega)
     (by refine ⟨s,?_⟩;omega) (by omega)
     (by simp;omega) (by simp;exact hsum)

private lemma _b8 (L : List ℕ) (base p : ℕ) (h0 : base≤ p) :
   ∃ ep≤ L.length,
     base+((L.take ep).map (fun x => (x - 1) / 2)).sum+2 * ep≤ p ∧
     (ep=L.length ∨
       p < base+((L.take (ep+1)).map (fun x => (x - 1) / 2)).sum+2 * (ep+1)):=by
 induction L generalizing base with
 | nil => exact ⟨0,le_rfl,by simpa using h0,Or.inl rfl⟩
 | cons a t ih =>
   by_cases h1 : base+(a - 1) / 2+2≤ p
   · rcases ih (base+(a - 1) / 2+2) h1 with ⟨ep,hep,hle,hmax⟩
     refine ⟨ep+1,by simp;omega,by simp only [List.take_succ_cons,List.map_cons,List.sum_cons];omega,?_⟩
     rcases hmax with rfl | hgt
     · exact Or.inl (by simp)
     · exact Or.inr (by simp only [List.take_succ_cons,List.map_cons,List.sum_cons];omega)
   · exact ⟨0,by simp,by simpa using h0,Or.inr (by simp [List.take_succ_cons];omega)⟩

private lemma _aV (L : List ℕ) (f : ℕ → ℕ) (ep : ℕ) :
   ((L.take ep).map f).sum+((L.drop ep).map f).sum=(L.map f).sum:=by
 rw [← sum_append,← map_append,take_append_drop]

private lemma _cq {p q s : ℕ} {O E : List ℕ}
   (hO_odd : ∀ x ∈ O,Odd x) (hO_pos : ∀ x ∈ O,1≤ x)
   (hO_sort : O.Pairwise (· ≤ ·))
   (hO_even : Even O.length) (hb1 : 2≤ O.count 1)
   (hE_ev : ∀ x ∈ E,Even x∧2≤ x)
   (hb1_le : O.count 1≤ O.length / 2)
   (hp_gt : O.length / 2+E.length < p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hcard : 2 * (O.length+E.length)+s=p+q)
   (hsum : O.sum+E.sum=p+q+s) :
   ∃ C P Q : List ℕ,(C ++ P ++ Q).Perm (O ++ E)∧_g (p+q+s) p q s C P Q:=by
 set m:=O.length / 2
 have hm2 : 2≤ m:=by omega
 have hOlen : O.length=2 * m:=by rcases hO_even with ⟨k,hk⟩;omega
 set O_small:=O.take m;set O_big:=O.drop m
 have hOs_len : O_small.length=m:=by simp [O_small,hOlen];omega
 have hOb_len : O_big.length=m:=by simp [O_big,hOlen];omega
 have hOs_odd : ∀ x ∈ O_small,Odd x:=fun x hx => hO_odd x (mem_of_mem_take hx);have hOb_odd : ∀ x ∈ O_big,Odd x:=fun x hx => hO_odd x (mem_of_mem_drop hx)
 have hO_perm : (O_big ++ O_small).Perm O:=by
   exact perm_append_comm.trans (by rw [take_append_drop])
 have hOb_ge3 : ∀ x ∈ O_big,3≤ x:=by
   intro x hx;have hxo:=hOb_odd x hx
   by_contra hlt
   have hx1 : x=1:=by rcases hxo with ⟨k,rfl⟩;omega
   subst hx1
   have hall1_s : ∀ y ∈ O_small,y=1:=by
     intro y hy;rcases getElem_of_mem hy with ⟨i,hi,rfl⟩;rcases getElem_of_mem hx with ⟨j,hj,hxj⟩
     have hij : i < m+j:=by omega
     have hle:=pairwise_iff_getElem.mp hO_sort i (m+j) (by omega) (by omega) hij
     have hi_eq : O_small[i] = O[i]:=getElem_take;have hj_eq : O_big[j] = O[m+j]:=getElem_drop;have hy1:=hO_pos O[i] (getElem_mem _);omega
   have hcnt_s : O_small.count 1=m:=by
     rw [← hOs_len,List.count_eq_length.mpr (fun y hy => (hall1_s y hy).symm)]
   have hcnt_b : 1≤ O_big.count 1:=List.count_pos_iff.mpr hx
   have hcnt_tot : O.count 1=O_small.count 1+O_big.count 1:=by
     rw [← count_append,take_append_drop]
   omega
 have hOs_sum_wt : O_small.sum=m+2 * (O_small.map (fun x => (x - 1) / 2)).sum:=by
   have hid:=_ax (L:=O_small) (fun x hx => hO_pos x (mem_of_mem_take hx))
   have hfe : (O_small.filter (fun x => decide (Even x))).length=0:=by
     rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_even_iff_odd.mpr (hOs_odd x hx)]
   rw [hfe,hOs_len] at hid;omega
 set W:=(O_small.map (fun x => (x - 1) / 2)).sum
 have hOb_sum_ge : 3 * m≤ O_big.sum:=by
   have h1 : ∀ x ∈ O_big,3≤ x:=hOb_ge3;have:=_q (L:=O_big) (a:=3) h1;rw [hOb_len] at this;omega
 have hE_sum_ge : 2 * E.length≤ E.sum:=by
   have h1 : ∀ x ∈ E,2≤ x:=fun x hx => (hE_ev x hx).2;have:=_q (L:=E) (a:=2) h1;omega
 have hO_sum_eq : O_small.sum+O_big.sum=O.sum:=by
   rw [← sum_append,take_append_drop]
 have hW_le_s : W≤ s:=by omega
 have hslack_eq : (O_big.sum - 3 * m)+(E.sum - 2 * E.length)=2 * (s - W):=by omega
 set C:=O_big ++ E
 have hClen : C.length=m+E.length:=by simp [C,hOb_len]
 have hC2 : ∀ x ∈ C,2≤ x:=fun x hx => by
   rcases mem_append.mp hx with h | h
   · have:=hOb_ge3 x h;omega
   · exact (hE_ev x h).2
 have hCne : C≠ []:=by intro h0;rw [h0] at hClen;simp at hClen;omega
 have hCodd : (C.filter (fun x => decide (Odd x))).length=m:=by
   rw [filter_append,length_append]
   have h1 : (O_big.filter (fun x => decide (Odd x))).length=m:=by
     rw [filter_eq_self.mpr (fun x hx => by simp [hOb_odd x hx]),hOb_len]
   have h2 : (E.filter (fun x => decide (Odd x))).length=0:=by
     rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
   omega
 have hperm_split : ∀ (P Q : List ℕ),(P ++ Q).Perm O_small→ (C ++ P ++ Q).Perm (O ++ E):=by
   intro P Q hpq_perm
   have h1 : (C ++ P ++ Q).Perm (O_big ++ (P ++ Q) ++ E):=by
     have h1' : (O_big ++ (E ++ (P ++ Q))).Perm (O_big ++ ((P ++ Q) ++ E)) :=
       List.Perm.append_left O_big perm_append_comm
     simpa only [C,append_assoc] using h1'
   have h2 : (O_big ++ (P ++ Q) ++ E).Perm (O_big ++ O_small ++ E) :=
     List.Perm.append_right E (List.Perm.append_left O_big hpq_perm)
   exact (h1.trans h2).trans (List.Perm.append_right E hO_perm)
 have hcall_wt : ∀ (P Q : List ℕ),(P ++ Q).Perm O_small →
     (P.map (fun x => (x - 1) / 2)).sum+C.length+2 * P.length≤ p →
     (Q.map (fun x => (x - 1) / 2)).sum+C.length+2 * Q.length≤ q →
     ∃ C' P' Q' : List ℕ,(C' ++ P' ++ Q').Perm (O ++ E)∧_g (p+q+s) p q s C' P' Q':=by
   intro P Q hpq_perm hPw hQw;have hPodd : ∀ x ∈ P,Odd x:=fun x hx => hOs_odd x (hpq_perm.subset (mem_append_left Q hx));have hQodd : ∀ x ∈ Q,Odd x:=fun x hx => hOs_odd x (hpq_perm.subset (mem_append_right P hx));have hP1 : ∀ x ∈ P,1≤ x:=fun x hx => hO_pos x (mem_of_mem_take (hpq_perm.subset (mem_append_left Q hx)));have hQ1 : ∀ x ∈ Q,1≤ x:=fun x hx => hO_pos x (mem_of_mem_take (hpq_perm.subset (mem_append_right P hx)))
   have hlen_pq : P.length+Q.length=m:=by
     have:=hpq_perm.length_eq;rw [length_append,hOs_len] at this;exact this
   have hsum_pq : P.sum+Q.sum=O_small.sum:=by
     have:=hpq_perm.sum_eq;rw [sum_append] at this;exact this
   refine ⟨C,P,Q,hperm_split P Q hpq_perm,
     _aK hCne hC2 hP1 hQ1
       (fun hne => by rcases exists_mem_of_ne_nil _ hne with ⟨x,hx⟩;exact ⟨x,hx,hPodd x hx⟩)
       (fun hne => by rcases exists_mem_of_ne_nil _ hne with ⟨x,hx⟩;exact ⟨x,hx,hQodd x hx⟩)
       hPw hQw ?_ (by omega) (by simp [C];omega)⟩
   rw [hCodd,filter_eq_self.mpr (fun x hx => by simp [hPodd x hx]),
     filter_eq_self.mpr (fun x hx => by simp [hQodd x hx])];omega

 rcases _b8 O_small C.length p (by omega) with ⟨ep,hep_le,hPw,hPmax⟩
 by_cases hQw : ((O_small.drop ep).map (fun x => (x - 1) / 2)).sum+C.length+2 * (O_small.drop ep).length≤ q
 · exact hcall_wt (O_small.take ep) (O_small.drop ep) (by rw [take_append_drop])
     (by rw [List.length_take,Nat.min_eq_left hep_le];omega) hQw
 ·
   have hep_lt : ep < m:=by
     by_contra hge
     have hdrop : O_small.drop ep=[]:=List.drop_eq_nil_iff.mpr (by omega)
     rw [hdrop] at hQw;simp at hQw;omega
   have hPgt : p < C.length+((O_small.take (ep+1)).map (fun x => (x - 1) / 2)).sum+2 * (ep+1) :=
     hPmax.resolve_left (by omega)
   set x:=O_small[ep]'(by omega)
   have htake_succ : ((O_small.take (ep+1)).map (fun y => (y - 1) / 2)).sum =
       ((O_small.take ep).map (fun y => (y - 1) / 2)).sum+(x - 1) / 2:=by
     rw [List.take_succ_eq_append_getElem (by omega),map_append,sum_append];simp [x]
   have hsplit_W:=_aV O_small (fun y => (y - 1) / 2) ep
   have hdrop_len : (O_small.drop ep).length=m - ep:=by simp [hOs_len]
   have hstep_gt : s - W+1 < 2+(x - 1) / 2:=by
     rw [htake_succ] at hPgt;rw [hdrop_len] at hQw;omega

   have hx_le3 : x≤ 3:=by
     by_contra hgt3
     have hxo : Odd x:=hOs_odd x (getElem_mem _)
     have hx5 : 5≤ x:=by rcases hxo with ⟨k,hk⟩;omega
     have hcnt1_Os : 2≤ O_small.count 1:=by
       have hcnt_tot : O.count 1=O_small.count 1+O_big.count 1:=by
         rw [← count_append,take_append_drop]
       have hcnt_b : O_big.count 1=0:=List.count_eq_zero.mpr (fun h => by have:=hOb_ge3 1 h;omega)
       omega
     have hm3 : 3≤ m:=by
       have h1_lt : O_small.count 1 < O_small.length:=by
         by_contra hge
         have hall1:=List.count_eq_length.mp (le_antisymm (List.count_le_length (l:=O_small) (a:=1)) (by omega))
         have:=hall1 x (getElem_mem _);omega
       omega
     have hOb_ge_x : ∀ y ∈ O_big,x≤ y:=by
       intro y hy;rcases getElem_of_mem hy with ⟨j,hj,rfl⟩
       have hle:=pairwise_iff_getElem.mp hO_sort ep (m+j) (by omega) (by omega) (by omega)
       have h1 : O_small[ep]'(by omega) = O[ep]'(by omega):=getElem_take
       have h2 : O_big[j] = O[m+j]'(by omega):=getElem_drop
       rw [← h1,← h2] at hle;exact hle
     have hOb_x_sum : m * x≤ O_big.sum:=by
       have:=_q (L:=O_big) (a:=x) hOb_ge_x;rw [hOb_len] at this;exact this
     have h3x : 3 * (x - 3)≤ O_big.sum - 3 * m:=by
       have : 3 * (x - 3)≤ m * (x - 3):=Nat.mul_le_mul_right (x - 3) hm3;simp only [Nat.mul_sub_left_distrib,Nat.mul_comm m 3] at this;omega
     omega

   by_cases hp1 : p=C.length+1
   ·
     have hOb0_eq3 : O_big[0]'(by omega)=3:=by
       have hge:=hOb_ge3 (O_big[0]'(by omega)) (getElem_mem _)
       have hodd:=hOb_odd (O_big[0]'(by omega)) (getElem_mem _)
       rcases exists_cons_of_ne_nil (by intro h0;rw [h0] at hOb_len;simp at hOb_len;omega : O_big≠ []) with ⟨hd,tl,hEq⟩
       have htl_ge : 3 * tl.length≤ tl.sum:=by
         have:=_q (L:=tl) (a:=3) (fun y hy => hOb_ge3 y (hEq ▸ List.mem_cons_of_mem _ hy));omega
       have hlen_tl : tl.length+1=m:=by have:=congrArg List.length hEq;simp at this;omega
       have hsum_tl : hd+tl.sum=O_big.sum:=by have:=congrArg List.sum hEq;simp at this;exact this.symm
       have hhd_eq : O_big[0]'(by omega)=hd:=by simp [hEq]
       rw [hhd_eq] at hge hodd ⊢;rcases hodd with ⟨k,rfl⟩;omega
     have hOs0_eq1 : O_small[0]'(by omega)=1:=by
       have hcnt1_Os : 2≤ O_small.count 1:=by
         have hcnt_tot : O.count 1=O_small.count 1+O_big.count 1:=by
           rw [← count_append,take_append_drop]
         have hcnt_b : O_big.count 1=0:=List.count_eq_zero.mpr (fun h => by have:=hOb_ge3 1 h;omega)
         omega
       have h1mem : 1 ∈ O_small:=List.count_pos_iff.mp (by omega)
       rcases getElem_of_mem h1mem with ⟨j,hj,hj1⟩
       have hle : O_small[0]'(by omega)≤ O_small[j]:=by
         by_cases hj0 : j=0
         · subst hj0;exact le_rfl
         · have h1:=pairwise_iff_getElem.mp hO_sort 0 j (by omega) (by omega) (by omega)
           have ht0 : O_small[0]'(by omega) = O[0]'(by omega):=getElem_take
           have htj : O_small[j] = O[j]'(by omega):=getElem_take
           rw [ht0,htj];exact h1
       have hpos0:=hO_pos (O_small[0]'(by omega)) (mem_of_mem_take (getElem_mem _))
       omega
     rcases exists_cons_of_ne_nil (by intro h0;rw [h0] at hOb_len;simp at hOb_len;omega : O_big≠ []) with ⟨hd_b,tl_b,hOb_eq⟩
     rcases exists_cons_of_ne_nil (by intro h0;rw [h0] at hOs_len;simp at hOs_len;omega : O_small≠ []) with ⟨hd_s,tl_s,hOs_eq⟩
     have hhd_b : hd_b=3:=by rw [← hOb0_eq3];simp [hOb_eq]
     have hhd_s : hd_s=1:=by rw [← hOs0_eq1];simp [hOs_eq]
     subst hhd_b;subst hhd_s;set C':=tl_b ++ E;set Q':=3 :: tl_s
     have hQ'len : Q'.length=m:=by
       have:=congrArg List.length hOs_eq;simp [Q'] at this ⊢;omega
     have hC'len : C'.length=C.length - 1:=by
       have:=congrArg List.length hOb_eq;simp [C',C] at this ⊢;omega
     have hQ'sum : Q'.sum=O_small.sum+2:=by
       have:=congrArg List.sum hOs_eq;simp [Q'] at this ⊢;omega
     have hm3 : 3≤ m:=by
       have hsum_tl : (3 :: tl_b).sum=O_big.sum:=by rw [← hOb_eq]
       have hW1 : 1≤ W:=by omega
       have hcnt1_Os : 2≤ O_small.count 1:=by
         have hcnt_tot : O.count 1=O_small.count 1+O_big.count 1:=by
           rw [← count_append,take_append_drop]
         have hcnt_b : O_big.count 1=0:=List.count_eq_zero.mpr (fun h => by have:=hOb_ge3 1 h;omega)
         omega
       have hne1 : ∃ y ∈ O_small,y≠ 1:=by
         by_contra hall;push Not at hall
         have hW0 : W=0:=by
           have : O_small.map (fun y => (y - 1) / 2)=List.replicate O_small.length 0:=by
             rw [List.eq_replicate_iff];refine ⟨by simp,fun z hz => ?_⟩
             rcases List.mem_map.mp hz with ⟨y,hy,rfl⟩;rw [hall y hy]
           rw [show W=(O_small.map (fun y => (y - 1) / 2)).sum from rfl,this];simp
         omega
       rcases hne1 with ⟨y,hy,hyn1⟩
       have hlt : O_small.count 1 < O_small.length:=by
         by_contra hge
         have:=List.count_eq_length.mp (le_antisymm (List.count_le_length (l:=O_small) (a:=1)) (by omega)) y hy
         exact hyn1 this.symm
       omega
     have hC'ne : C'≠ []:=by intro h0;rw [h0] at hC'len;simp at hC'len;omega
     have hQ'odd : ∀ y ∈ Q',Odd y:=fun y hy => by
       rcases List.mem_cons.mp hy with rfl | hy'
       · exact ⟨1,rfl⟩
       · exact hOs_odd y (hOs_eq ▸ List.mem_cons_of_mem _ hy')
     have hfeQ' : (Q'.filter (fun y => decide (Even y))).length=0:=by
       rw [length_eq_zero_iff,filter_eq_nil_iff];intro y hy;simp [Nat.not_even_iff_odd.mpr (hQ'odd y hy)]
     have hC'odd : (C'.filter (fun y => decide (Odd y))).length=m - 1:=by
       rw [filter_append,length_append]
       have h1 : (tl_b.filter (fun y => decide (Odd y))).length=tl_b.length:=by
         rw [filter_eq_self.mpr (fun y hy => by simp [hOb_odd y (hOb_eq ▸ List.mem_cons_of_mem _ hy)])]
       have h2 : (E.filter (fun y => decide (Odd y))).length=0:=by
         rw [length_eq_zero_iff,filter_eq_nil_iff];intro y hy;simp [Nat.not_odd_iff_even.mpr (hE_ev y hy).1]
       have:=congrArg List.length hOb_eq;simp at this;omega
     have hperm' : (C' ++ [1] ++ Q').Perm (O ++ E):=by
       have h1 : (C' ++ [1] ++ Q').Perm (C ++ O_small):=by
         simp only [C',C,Q',hOb_eq,hOs_eq];rw [append_assoc,append_assoc]
         have hmid : ([1] ++ (3 :: tl_s)).Perm (3 :: (1 :: tl_s)):=by
           simp only [List.singleton_append];exact List.Perm.swap 3 1 tl_s
         exact (List.Perm.append_left tl_b (List.Perm.append_left E hmid)).trans
           (by rw [← append_assoc];exact perm_middle)
       exact h1.trans (by have:=hperm_split O_small [] (by simp);simpa using this)
     refine ⟨C',[1],Q',hperm',
       _aH (lp:=0) (lq:=s) (dpP:=0) (dpQ:=2) hC'ne
         (fun y hy => by
           rcases mem_append.mp hy with h | h
           · have:=hOb_ge3 y (hOb_eq ▸ List.mem_cons_of_mem _ h);omega
           · exact (hE_ev y h).2)
         (fun y hy => by simp at hy;omega)
         (fun y hy => by
           rcases List.mem_cons.mp hy with rfl | hy'
           · omega
           · exact hO_pos y (mem_of_mem_take (hOs_eq ▸ List.mem_cons_of_mem _ hy')))
         (zero_add s) (by simp;omega) (by simp [hQ'len];omega)
         (fun h => absurd h (by simp)) (fun _ => by simp)
         (fun h => absurd h (by simp [Q'])) (fun _ => by omega)
         (by decide) (by simp) (by simp) (by simp)
         (by omega) (by omega)
         (by refine ⟨W,?_⟩;omega) (by omega)
         (by simp [hC'odd,hQ'len];omega)
         (by have:=congrArg List.sum hOb_eq;simp [C'] at this ⊢;omega)⟩
   ·

     set O_rev:=O_small.reverse;have hOrev_perm : O_rev.Perm O_small:=List.reverse_perm O_small
     have hOrev_len : O_rev.length=m:=by simp [O_rev,hOs_len]
     have hOrev_W : (O_rev.map (fun y => (y - 1) / 2)).sum=W:=by
       simpa [W] using (hOrev_perm.map (fun y => (y - 1) / 2)).sum_eq
     rcases _b8 O_rev C.length p (by omega) with ⟨ep2,hep2_le,hPw2,hPmax2⟩
     by_cases hQw2 : ((O_rev.drop ep2).map (fun y => (y - 1) / 2)).sum+C.length+2 * (O_rev.drop ep2).length≤ q
     · exact hcall_wt (O_rev.take ep2) (O_rev.drop ep2)
         ((by rw [take_append_drop] : (O_rev.take ep2 ++ O_rev.drop ep2).Perm O_rev).trans hOrev_perm)
         (by rw [List.length_take,Nat.min_eq_left hep2_le];omega) hQw2
     ·
       have hOs_le3 : ∀ y ∈ O_small,y≤ 3:=by
         intro y hy
         by_contra hgt3
         have hyo:=hOs_odd y hy
         have hy5 : 5≤ y:=by rcases hyo with ⟨k,rfl⟩;omega
         have hOb_ge_y : ∀ z ∈ O_big,y≤ z:=by
           intro z hz;rcases getElem_of_mem hy with ⟨i,hi,rfl⟩;rcases getElem_of_mem hz with ⟨j,hj,rfl⟩
           have hle:=pairwise_iff_getElem.mp hO_sort i (m+j) (by omega) (by omega) (by omega)
           have h1 : O_small[i] = O[i]'(by omega):=getElem_take
           have h2 : O_big[j] = O[m+j]'(by omega):=getElem_drop
           rw [← h1,← h2] at hle;exact hle
         have hOb_y_sum : m * y≤ O_big.sum:=by
           have:=_q (L:=O_big) (a:=y) hOb_ge_y;rw [hOb_len] at this;exact this
         have : 2 * (y - 3)≤ m * (y - 3):=Nat.mul_le_mul_right (y - 3) hm2;simp only [Nat.mul_sub_left_distrib,Nat.mul_comm m 3] at this;omega

       set o1:=O_small.count 1;set o3:=O_small.count 3
       have ho1_ge2 : 2≤ o1:=by
         have hcnt_tot : O.count 1=O_small.count 1+O_big.count 1:=by
           rw [← count_append,take_append_drop]
         have hcnt_b : O_big.count 1=0:=List.count_eq_zero.mpr (fun h => by have:=hOb_ge3 1 h;omega)
         omega
       have hOs_13 : O_small.Perm (List.replicate o1 1 ++ List.replicate o3 3):=by
         rw [List.perm_iff_count];intro z;rw [count_append,List.count_replicate,List.count_replicate]
         by_cases hz1 : z=1
         · subst hz1;simp [o1]
         · by_cases hz3 : z=3
           · subst hz3;simp [o3]
           · have hzn : z ∉ O_small:=fun hzm => by
               have hzo:=hOs_odd z hzm;have hzle:=hOs_le3 z hzm;rcases hzo with ⟨k,rfl⟩;omega
             simp [List.count_eq_zero.mpr hzn,Ne.symm hz1,Ne.symm hz3]
       have ho13_len : o1+o3=m:=by
         have:=hOs_13.length_eq;simp [hOs_len] at this;omega
       have hW_eq_o3 : W=o3:=by
         have:=(hOs_13.map (fun y => (y - 1) / 2)).sum_eq;simp at this;exact this
       have ho3_ge1 : 1≤ o3:=by
         clear hOs_13 hOrev_perm hOrev_W hPmax2 hQw2 hPw2 hPmax hQw hPw hperm_split hcall_wt;omega

       set t:=p - C.length
       have ht_ge2 : 2≤ t:=by
         clear hOs_13 hOrev_perm hOrev_W hPmax2 hQw2 hPw2 hPmax hQw hPw hperm_split hcall_wt;omega
       have ht_le : t≤ 2 * o1+3 * o3 - 2:=by
         clear hOs_13 hOrev_perm hOrev_W hPmax2 hQw2 hPw2 hPmax hQw hPw hperm_split hcall_wt;omega
       rcases _bs ho1_ge2 ho3_ge1 ht_ge2 ht_le with ⟨a1,a3,ha1,ha3,hhit⟩;set P:=List.replicate a1 1 ++ List.replicate a3 3;set Q:=List.replicate (o1 - a1) 1 ++ List.replicate (o3 - a3) 3
       have hPQ_perm : (P ++ Q).Perm O_small:=by
         have h1 : (P ++ Q).Perm (List.replicate o1 1 ++ List.replicate o3 3):=by
           rw [List.perm_iff_count];intro z;simp only [P,Q,count_append,List.count_replicate]
           split_ifs <;> omega
         exact h1.trans hOs_13.symm
       exact hcall_wt P Q hPQ_perm
         (by simp [P];omega) (by simp [Q];omega)

private lemma _bl {d p q s : ℕ} {b c : Multiset ℕ}
   (hb : Branch d b) (hc : Branch d c)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hd_eq : p+q+s=d) (hbc_sum : b.card+c.card=p+q)
   (hb1 : 2≤ b.count 1) (hc_all2 : ∀ y ∈ c,y=2) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hc_rep : c=Multiset.replicate c.card 2:=_b0 hc_all2
 have hd_2k : d=2 * c.card:=by
   have:=congrArg Multiset.sum hc_rep;rw [hc.2.1,Multiset.sum_replicate,smul_eq_mul] at this;omega
 have h2b_s : 2 * b.card+s=p+q:=by omega
 set L:=b.sort (· ≤ ·);have hL_coe : (L : Multiset ℕ)=b:=Multiset.sort_eq b (· ≤ ·);have hL_pos : ∀ x ∈ L,1≤ x:=fun x hx => hb.1 x (hL_coe ▸ Multiset.mem_coe.mpr hx);have hL_sort : L.Pairwise (· ≤ ·):=Multiset.pairwise_sort b (· ≤ ·);set O:=L.filter (fun x => decide (Odd x));set E:=L.filter (fun x => decide (Even x));have hOE_perm : L.Perm (O ++ E):=_aC L
 have hO_odd : ∀ x ∈ O,Odd x:=fun x hx => by
   have:=(List.mem_filter.mp hx).2;simpa using this
 have hO_pos : ∀ x ∈ O,1≤ x:=fun x hx => hL_pos x (List.mem_of_mem_filter hx);have hO_sort : O.Pairwise (· ≤ ·):=hL_sort.filter _
 have hE_ev : ∀ x ∈ E,Even x∧2≤ x:=fun x hx => by
   have hev : Even x:=by have:=(List.mem_filter.mp hx).2;simpa using this
   have hpos:=hL_pos x (List.mem_of_mem_filter hx)
   rcases hev with ⟨k,rfl⟩;exact ⟨⟨k,rfl⟩,by omega⟩
 have hOE_len : O.length+E.length=b.card:=by
   have:=hOE_perm.length_eq;rw [length_append] at this
   have h1 : L.length=b.card:=by rw [← coe_card,hL_coe]
   omega
 have hOE_sum : O.sum+E.sum=d:=by
   have:=hOE_perm.sum_eq;rw [sum_append] at this
   have h1 : L.sum=d:=by rw [← sum_coe,hL_coe,hb.2.1]
   omega
 have hO_even : Even O.length:=by
   have hmod : b.sum % 2=(b.filter Odd).card % 2:=_aa b
   have hO_card : O.length=(b.filter Odd).card:=by
     have : (O : Multiset ℕ)=b.filter Odd:=by
       rw [← hL_coe];simp [O,Multiset.filter_coe]
     rw [← coe_card,this]
   rw [hb.2.1] at hmod
   exact Nat.even_iff.mpr (by omega)
 have hb1_O : O.count 1=b.count 1:=by
   have hL1 : L.count 1=b.count 1:=by rw [← Multiset.coe_count,hL_coe]
   have hE1 : E.count 1=0:=List.count_eq_zero.mpr (fun h => by have:=(hE_ev 1 h).2;omega)
   have:=hOE_perm.count_eq 1;rw [count_append,hE1,add_zero] at this;omega
 have hfinish : ∀ (C P Q : List ℕ),(C ++ P ++ Q).Perm (O ++ E) →
     _g (p+q+s) p q s C P Q →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=b∧fullCycleType z=c ∧
       x * y * z=1∧Transitive x y z:=by
   intro C P Q hperm hC2
   have hb_eq : ((C ++ P ++ Q : List ℕ) : Multiset ℕ)=b:=by
     rw [← hL_coe];exact coe_eq_coe.mpr (hperm.trans hOE_perm.symm)
   have hc_eq : Multiset.replicate ((p+q+s) / 2) 2=c:=by
     rw [hc_rep,show (p+q+s) / 2=c.card by omega]
   exact _U hd_eq (hC2.toRealizable hb_eq hc_eq)
 set m:=O.length / 2
 have hOlen : O.length=2 * m:=by rcases hO_even with ⟨k,hk⟩;omega
 by_cases hb1_le : O.count 1≤ m
 · by_cases hp_le : m+E.length≤ p
   · by_cases hp_eq : m+E.length=p
     ·
       set O_big:=O.drop m;set O_small:=O.take m
       have hOs_len : O_small.length=m:=by simp [O_small,hOlen];omega
       have hOb_len : O_big.length=m:=by simp [O_big,hOlen];omega
       have hOb_ge3 : ∀ x ∈ O_big,3≤ x:=by
         intro x hx;have hxo:=hO_odd x (mem_of_mem_drop hx)
         by_contra hlt
         have hx1 : x=1:=by rcases hxo with ⟨k,rfl⟩;omega
         subst hx1
         have hall1_s : ∀ y ∈ O_small,y=1:=by
           intro y hy;rcases getElem_of_mem hy with ⟨i,hi,rfl⟩;rcases getElem_of_mem hx with ⟨j,hj,hxj⟩
           have hle:=pairwise_iff_getElem.mp hO_sort i (m+j) (by omega) (by omega) (by omega)
           have hi_eq : O_small[i] = O[i]'(by omega):=getElem_take
           have hj_eq : O_big[j] = O[m+j]'(by omega):=getElem_drop
           have hy1:=hO_pos (O[i]'(by omega)) (getElem_mem _)
           omega
         have hcnt_s : O_small.count 1=m:=by
           rw [← hOs_len,List.count_eq_length.mpr (fun y hy => (hall1_s y hy).symm)]
         have hcnt_b : 1≤ O_big.count 1:=List.count_pos_iff.mpr hx
         have hcnt_tot : O.count 1=O_small.count 1+O_big.count 1:=by
           rw [← count_append,take_append_drop]
         omega
       set C:=O_big ++ E
       have hC_perm : (C ++ [] ++ O_small).Perm (O ++ E):=by
         simp only [C,append_nil]
         have h1 : (O_big ++ E ++ O_small).Perm (O_big ++ O_small ++ E):=by
           rw [append_assoc,append_assoc];exact List.Perm.append_left O_big perm_append_comm
         have h2 : (O_big ++ O_small).Perm O :=
           perm_append_comm.trans (by rw [take_append_drop])
         exact h1.trans (List.Perm.append_right E h2)
       have hOb_ne : O_big≠ []:=by intro h0;have:=congrArg List.length h0;simp [O_big,hOlen] at this;omega
       rcases exists_mem_of_ne_nil _ hOb_ne with ⟨x0,hx0⟩
       have hCodd : (C.filter (fun x => decide (Odd x))).length=m:=by
         rw [filter_append,length_append]
         have h1 : (O_big.filter (fun x => decide (Odd x))).length=O_big.length:=by
           rw [filter_eq_self.mpr (fun x hx => by simp [hO_odd x (mem_of_mem_drop hx)])]
         have h2 : (E.filter (fun x => decide (Odd x))).length=0:=by
           rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
         omega
       have hQodd : (O_small.filter (fun x => decide (Odd x))).length=m:=by
         rw [filter_eq_self.mpr (fun x hx => by simp [hO_odd x (mem_of_mem_take hx)])]
         exact hOs_len
       have hsum_CQ : C.sum+O_small.sum=p+q+s:=by
         have:=hC_perm.sum_eq;simp at this;omega
       exact hfinish C [] O_small hC_perm
         (_a1 (by omega) (by simp [C,hOb_len];omega)
           (fun x hx => by
       rcases mem_append.mp hx with h | h
       · have:=hOb_ge3 x h;omega
       · exact (hE_ev x h).2)
           ⟨x0,mem_append_left E hx0,hOb_ge3 x0 hx0⟩
           (fun x hx => hO_pos x (mem_of_mem_take hx))
           (by omega) (by omega) (by simp [C,hOb_len,hOs_len];omega) hsum_CQ)
     · rcases _cq hO_odd hO_pos hO_sort hO_even (by omega) hE_ev hb1_le (by omega) hpq hs2
         (by omega) (by omega) with ⟨C,P,Q,hperm,hC2⟩
       exact hfinish C P Q hperm hC2
   ·
     set O_big:=O.drop m;set O_small:=O.take m
     have hOs_len : O_small.length=m:=by simp [O_small,hOlen];omega
     have hOb_len : O_big.length=m:=by simp [O_big,hOlen];omega
     have hOb_ge3 : ∀ x ∈ O_big,3≤ x:=by
       intro x hx;have hxo:=hO_odd x (mem_of_mem_drop hx)
       by_contra hlt
       have hx1 : x=1:=by rcases hxo with ⟨k,rfl⟩;omega
       subst hx1
       have hall1_s : ∀ y ∈ O_small,y=1:=by
         intro y hy;rcases getElem_of_mem hy with ⟨i,hi,rfl⟩;rcases getElem_of_mem hx with ⟨j,hj,hxj⟩
         have hle:=pairwise_iff_getElem.mp hO_sort i (m+j) (by omega) (by omega) (by omega)
         have hi_eq : O_small[i] = O[i]'(by omega):=getElem_take
         have hj_eq : O_big[j] = O[m+j]'(by omega):=getElem_drop
         have hy1:=hO_pos (O[i]'(by omega)) (getElem_mem _)
         omega
       have hcnt_s : O_small.count 1=m:=by
         rw [← hOs_len,List.count_eq_length.mpr (fun y hy => (hall1_s y hy).symm)]
       have hcnt_b : 1≤ O_big.count 1:=List.count_pos_iff.mpr hx
       have hcnt_tot : O.count 1=O_small.count 1+O_big.count 1:=by
         rw [← count_append,take_append_drop]
       omega
     set pool:=O_big ++ E;set C:=pool.take p;set Q:=O_small ++ pool.drop p
     have hpool_len : pool.length=m+E.length:=by simp [pool,hOb_len]
     have hOb_ne : O_big≠ []:=by intro h0;rw [h0] at hOb_len;simp at hOb_len;omega
     rcases exists_cons_of_ne_nil hOb_ne with ⟨x0,tl0,hOb_eq⟩
     have hx0_C : x0 ∈ C:=by
       have hpool_eq : pool=x0 :: (tl0 ++ E):=by simp [pool,hOb_eq]
       rw [show C=pool.take p from rfl,hpool_eq,show p=(p - 1)+1 by omega,List.take_succ_cons]
       exact List.mem_cons_self
     have hC_perm : (C ++ [] ++ Q).Perm (O ++ E):=by
       simp only [append_nil,Q]
       have h1 : (C ++ (O_small ++ pool.drop p)).Perm (O_small ++ (C ++ pool.drop p)):=by
         rw [← append_assoc]
         exact List.Perm.append_right (pool.drop p) perm_append_comm |>.trans (by rw [append_assoc])
       rw [show C ++ pool.drop p=pool from take_append_drop p pool] at h1
       exact h1.trans (by
         simp only [pool,← append_assoc]
         exact List.Perm.append_right E (by rw [take_append_drop]))
     have hCodd_le : (C.filter (fun x => decide (Odd x))).length≤ m:=by
       have h1 : (C.filter (fun x => decide (Odd x))).length≤ (pool.filter (fun x => decide (Odd x))).length:=by
         have hp : C ++ pool.drop p=pool:=take_append_drop p pool;have hlen:=congrArg (fun l => (l.filter (fun x => decide (Odd x))).length) hp;rw [filter_append,length_append] at hlen;omega
       have h2 : (pool.filter (fun x => decide (Odd x))).length=m:=by
         rw [show pool=O_big ++ E from rfl,filter_append,length_append]
         have ha : (O_big.filter (fun x => decide (Odd x))).length=O_big.length:=by
           rw [filter_eq_self.mpr (fun x hx => by simp [hO_odd x (mem_of_mem_drop hx)])]
         have hb' : (E.filter (fun x => decide (Odd x))).length=0:=by
           rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
         omega
       omega
     have hQodd_ge : m≤ (Q.filter (fun x => decide (Odd x))).length:=by
       rw [show Q=O_small ++ pool.drop p from rfl,filter_append,length_append]
       have h1 : (O_small.filter (fun x => decide (Odd x))).length=m:=by
         rw [filter_eq_self.mpr (fun x hx => by simp [hO_odd x (mem_of_mem_take hx)])]
         exact hOs_len
       omega
     have hsum_CQ : C.sum+Q.sum=p+q+s:=by
       have:=hC_perm.sum_eq;simp at this;omega
     have hcard_CQ : 2 * (C.length+Q.length)+s=p+q:=by
       have:=hC_perm.length_eq;simp at this;omega
     exact hfinish C [] Q hC_perm
       (_a1 (by omega) (by simp [C];omega)
         (fun x hx => by
           have hp:=mem_of_mem_take hx;rcases mem_append.mp hp with h | h
           · have:=hOb_ge3 x h;omega
           · exact (hE_ev x h).2)
         ⟨x0,hx0_C,hOb_ge3 x0 (by rw [hOb_eq];exact List.mem_cons_self)⟩
         (fun x hx => by
           rcases mem_append.mp hx with h | h
           · exact hO_pos x (mem_of_mem_take h)
           · rcases mem_append.mp (mem_of_mem_drop h) with h1 | h1
             · exact hO_pos x (mem_of_mem_drop h1)
             · have:=(hE_ev x h1).2;omega)
         (by omega) (by omega) hcard_CQ hsum_CQ)
 ·
   set O1:=O.filter (fun x => decide (x=1));set O3:=O.filter (fun x => decide (3≤ x))
   have hO_split : O.Perm (O1 ++ O3):=by
     have hgen : ∀ L : List ℕ,(∀ x ∈ L,Odd x) →
         L.Perm (L.filter (fun x => decide (x=1)) ++ L.filter (fun x => decide (3≤ x))):=by
       intro L hL;induction L with
       | nil => simp
       | cons a t ih =>
         have ha:=hL a List.mem_cons_self;have ht:=ih (fun x hx => hL x (List.mem_cons_of_mem _ hx));rcases ha with ⟨k,rfl⟩
         by_cases hk : k=0
         · subst hk;simp;exact ht
         · have h3 : decide (3≤ 2 * k+1)=true:=decide_eq_true (by omega)
           have hne1 : decide (2 * k+1=1)=false:=decide_eq_false (by omega)
           simp only [List.filter_cons,h3,hne1,↓reduceIte];exact (List.Perm.cons (2 * k+1) ht).trans perm_middle.symm
     exact hgen O hO_odd
   have hO1_len : O1.length=O.count 1:=by
     rw [List.count_eq_length_filter]
     exact congrArg List.length (List.filter_congr (fun x _ => by by_cases hx : x=1 <;> simp [hx]))
   have hO1_all1 : ∀ x ∈ O1,x=1:=fun x hx => by
     have:=(List.mem_filter.mp hx).2;simpa using this
   have hO3_ge3 : ∀ x ∈ O3,3≤ x:=fun x hx => by
     have:=(List.mem_filter.mp hx).2;simpa using this
   have hO3_odd : ∀ x ∈ O3,Odd x:=fun x hx => hO_odd x (List.mem_of_mem_filter hx);set pool:=O3 ++ E
   have hpool_2 : ∀ x ∈ pool,2≤ x:=fun x hx => by
     rcases mem_append.mp hx with h | h
     · have:=hO3_ge3 x h;omega
     · exact (hE_ev x h).2
   have hpool_len_eq : O1.length+pool.length=b.card:=by
     have:=hO_split.length_eq;simp [pool] at this ⊢;omega
   have hpool_sum_eq : O1.sum+pool.sum=d:=by
     have:=hO_split.sum_eq;simp [pool] at this ⊢;omega
   have hO1_sum : O1.sum=O1.length:=by
     have h1 : O1=List.replicate O1.length 1:=List.eq_replicate_iff.mpr ⟨rfl,hO1_all1⟩;have h2:=congrArg List.sum h1;simpa using h2
   have hpool_ge3 : ∃ x ∈ pool,3≤ x:=by
     by_contra hall;push Not at hall
     have hpool_all2 : ∀ x ∈ pool,x=2:=fun x hx => by
       have:=hpool_2 x hx;have:=hall x hx;omega
     have hps : pool.sum=2 * pool.length:=by
       have h1 : pool=List.replicate pool.length 2:=List.eq_replicate_iff.mpr ⟨rfl,hpool_all2⟩;have h2:=congrArg List.sum h1;simp at h2;omega
     omega
   rcases hpool_ge3 with ⟨x_big,hx_big_mem,hx_big3⟩
   have hpool_perm_big : pool.Perm (x_big :: pool.erase x_big) :=
     List.perm_cons_erase hx_big_mem
   set pool':=x_big :: pool.erase x_big
   have hpool'_perm : (O1 ++ pool').Perm (O ++ E):=by
     have h1 : (O1 ++ pool').Perm (O1 ++ pool):=List.Perm.append_left O1 hpool_perm_big.symm
     have h2 : (O1 ++ pool).Perm ((O1 ++ O3) ++ E):=by simp [pool,append_assoc]
     exact h1.trans (h2.trans (List.Perm.append_right E hO_split.symm))
   by_cases hp_le : p≤ pool'.length
   · set C:=pool'.take p;set Q:=O1 ++ pool'.drop p
     have hC_perm : (C ++ [] ++ Q).Perm (O ++ E):=by
       simp only [append_nil,Q]
       have h1 : (C ++ (O1 ++ pool'.drop p)).Perm (O1 ++ (C ++ pool'.drop p)):=by
         rw [← append_assoc]
         exact (List.Perm.append_right (pool'.drop p) perm_append_comm).trans (by rw [append_assoc])
       rw [show C ++ pool'.drop p=pool' from take_append_drop p pool'] at h1;exact h1.trans hpool'_perm
     have hx_big_C : x_big ∈ C:=by
       rw [show C=pool'.take p from rfl,show p=(p - 1)+1 by omega,List.take_succ_cons]
       exact List.mem_cons_self
     have hCodd_le : (C.filter (fun x => decide (Odd x))).length≤ O3.length:=by
       have h1 : (C.filter (fun x => decide (Odd x))).length≤ (pool'.filter (fun x => decide (Odd x))).length:=by
         have hp : C ++ pool'.drop p=pool':=take_append_drop p pool';have hlen:=congrArg (fun l => (l.filter (fun x => decide (Odd x))).length) hp;rw [filter_append,length_append] at hlen;omega
       have h2 : (pool'.filter (fun x => decide (Odd x))).length=(pool.filter (fun x => decide (Odd x))).length :=
         (hpool_perm_big.filter _).length_eq.symm
       have h3 : (pool.filter (fun x => decide (Odd x))).length=O3.length:=by
         rw [show pool=O3 ++ E from rfl,filter_append,length_append]
         have ha : (O3.filter (fun x => decide (Odd x))).length=O3.length:=by
           rw [filter_eq_self.mpr (fun x hx => by simp [hO3_odd x hx])]
         have hb' : (E.filter (fun x => decide (Odd x))).length=0:=by
           rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
         omega
       omega
     have hQodd_ge : O1.length≤ (Q.filter (fun x => decide (Odd x))).length:=by
       rw [show Q=O1 ++ pool'.drop p from rfl,filter_append,length_append]
       have h1 : (O1.filter (fun x => decide (Odd x))).length=O1.length:=by
         rw [filter_eq_self.mpr (fun x hx => by rw [hO1_all1 x hx];decide)]
       omega
     have hO3_lt : O3.length < O1.length:=by
       have:=hO_split.length_eq;rw [length_append] at this;omega
     have hsum_CQ : C.sum+Q.sum=p+q+s:=by
       have:=hC_perm.sum_eq;simp at this;omega
     have hcard_CQ : 2 * (C.length+Q.length)+s=p+q:=by
       have:=hC_perm.length_eq;simp at this;omega
     exact hfinish C [] Q hC_perm
       (_a1 (by omega) (by simp [C];omega)
         (fun x hx => hpool_2 x (hpool_perm_big.symm.subset (mem_of_mem_take hx)))
         ⟨x_big,hx_big_C,hx_big3⟩
         (fun x hx => by
           rcases mem_append.mp hx with h | h
           · rw [hO1_all1 x h]
           · have:=hpool_2 x (hpool_perm_big.symm.subset (mem_of_mem_drop h));omega)
         (by omega) (by omega) hcard_CQ hsum_CQ)
   ·
     set ep:=min O1.length ((p - pool'.length) / 2);set P:=List.replicate ep 1;set Q:=List.replicate (O1.length - ep) 1
     have hPQ_O1 : (P ++ Q).Perm O1:=by
       have h1 : O1=List.replicate O1.length 1:=List.eq_replicate_iff.mpr ⟨rfl,hO1_all1⟩
       rw [h1,show P ++ Q=List.replicate (ep+(O1.length - ep)) 1 by rw [← List.replicate_add],
         Nat.add_sub_of_le (Nat.min_le_left _ _)]
     have hC_perm : (pool' ++ P ++ Q).Perm (O ++ E):=by
       rw [append_assoc];exact ((List.Perm.append_left pool' hPQ_O1).trans perm_append_comm).trans hpool'_perm
     have hpool'_odd : (pool'.filter (fun x => decide (Odd x))).length=O3.length:=by
       have h2 : (pool'.filter (fun x => decide (Odd x))).length=(pool.filter (fun x => decide (Odd x))).length :=
         (hpool_perm_big.filter _).length_eq.symm
       rw [h2,show pool=O3 ++ E from rfl,filter_append,length_append]
       have ha : (O3.filter (fun x => decide (Odd x))).length=O3.length:=by
         rw [filter_eq_self.mpr (fun x hx => by simp [hO3_odd x hx])]
       have hb' : (E.filter (fun x => decide (Odd x))).length=0:=by
         rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
       omega
     have hO3_lt : O3.length < O1.length:=by
       have:=hO_split.length_eq;rw [length_append] at this;omega
     have hpool'_len : pool'.length=pool.length:=hpool_perm_big.length_eq.symm
     have hsum_CPQ : pool'.sum+P.sum+Q.sum=p+q+s:=by
       have:=hC_perm.sum_eq;simp at this;omega
     have hcard_CPQ : 2 * (pool'.length+P.length+Q.length)+s=p+q:=by
       have:=hC_perm.length_eq;simp at this;omega
     have hPodd_len : (P.filter (fun x => decide (Odd x))).length=ep:=by
       rw [filter_eq_self.mpr (fun x hx => by rw [List.eq_of_mem_replicate hx];decide)];simp [P]
     have hQodd_len : (Q.filter (fun x => decide (Odd x))).length=O1.length - ep:=by
       rw [filter_eq_self.mpr (fun x hx => by rw [List.eq_of_mem_replicate hx];decide)];simp [Q]
     have hP_wt : (P.map (fun x => (x - 1) / 2)).sum+pool'.length+2 * P.length≤ p:=by
       simp [P,ep];omega
     have hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum+pool'.length+2 * Q.length≤ q:=by
       simp only [Q,List.map_replicate,List.sum_replicate,smul_eq_mul,length_replicate]
       have : (1 - 1) / 2=0:=by decide
       rw [this,mul_zero,zero_add];have hlen_p : P.length=ep:=length_replicate;have hlen_q : Q.length=O1.length - ep:=length_replicate;rw [hlen_p,hlen_q] at hcard_CPQ;omega
     exact hfinish pool' P Q hC_perm
       (_aK (by simp [pool']) (fun x hx => hpool_2 x (hpool_perm_big.symm.subset hx))
         (fun x hx => by rw [List.eq_of_mem_replicate hx])
         (fun x hx => by rw [List.eq_of_mem_replicate hx])
         (fun hne => by rcases exists_mem_of_ne_nil _ hne with ⟨x,hx⟩;exact ⟨x,hx,by rw [List.eq_of_mem_replicate hx];exact ⟨0,rfl⟩⟩)
         (fun hne => by rcases exists_mem_of_ne_nil _ hne with ⟨x,hx⟩;exact ⟨x,hx,by rw [List.eq_of_mem_replicate hx];exact ⟨0,rfl⟩⟩)
         hP_wt hQ_wt (by omega) hcard_CPQ hsum_CPQ)

private def _w (d p q s r : ℕ) (bC bP bQ : List ℕ) : Prop :=
 ∃ (x y z : Perm (Fin d)) (fp fq : Fin d) (uC uP uQ : List (Fin d)),
   x * y * z=1∧Transitive x y z ∧
   fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y=((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
   fullCycleType z=Multiset.replicate ((d - r) / 2) 2+Multiset.replicate r 1 ∧
   2 * ((d - r) / 2)+r=d ∧
   oL x fp=p∧oL x fq=q ∧ ¬ x.SameCycle fp fq ∧
   uC.map (oL y)=bC∧uP.map (oL y)=bP∧uQ.map (oL y)=bQ ∧
   (uC ++ uP ++ uQ).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
   (∀ u ∈ uC,(∃ a,y.SameCycle u a∧x.SameCycle (y a) fp) ∧
              (∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)) ∧
   (∀ u ∈ uP,∃ a,y.SameCycle u a∧x.SameCycle (y a) fp) ∧
   (∀ u ∈ uQ,∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)

private lemma _g.toLeaves {d p q s : ℕ} {bC bP bQ : List ℕ}
   (h : _g d p q s bC bP bQ) : _w d p q s 0 bC bP bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 exact ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,by simpa using hfz,by omega,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩

private lemma _w.swap_pq {d p q s r : ℕ} {bC bP bQ : List ℕ}
   (h : _w d p q s r bC bP bQ) : _w d q p s r bC bQ bP:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 refine ⟨x,y,z,fq,fp,uC,uQ,uP,hxyz,htr,?_,?_,hfz,hd2,hfq,hfp,
   fun h => hne h.symm,hmC,hmQ,hmP,?_,fun u hu => ⟨(hiC u hu).2,(hiC u hu).1⟩,hiQ,hiP⟩
 · rw [hfx,cons_swap]
 · rw [hfy]
   have hperm : (bC ++ bP ++ bQ).Perm (bC ++ bQ ++ bP):=by
     rw [append_assoc,append_assoc];exact List.Perm.append_left bC perm_append_comm
   exact coe_eq_coe.mpr hperm
 · have hperm : (uC ++ uP ++ uQ).Perm (uC ++ uQ ++ uP):=by
     rw [append_assoc,append_assoc];exact List.Perm.append_left uC perm_append_comm
   exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma _w.perm {d p q s r : ℕ} {bC bC' bP bP' bQ bQ' : List ℕ}
   (hC : bC.Perm bC') (hP : bP.Perm bP') (hQ : bQ.Perm bQ')
   (h : _w d p q s r bC bP bQ) : _w d p q s r bC' bP' bQ':=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 have liftPerm : ∀ {b b' : List ℕ},b.Perm b' →
     ∀ {u : List (Fin d)},u.map (oL y)=b→ ∃ u' : List (Fin d),u.Perm u'∧u'.map (oL y)=b':=by
   intro b b' hp
   induction hp with
   | nil => intro u hm;exact ⟨[],by cases u <;> simp_all,by simp⟩
   | cons a _ ih =>
     intro u hm
     cases u with
     | nil => simp at hm
     | cons u0 us =>
       simp only [List.map_cons,List.cons.injEq] at hm;rcases ih hm.2 with ⟨us',hus',hmap⟩
       exact ⟨u0 :: us',hus'.cons u0,by simp [hm.1,hmap]⟩
   | swap a b l =>
     intro u hm
     cases u with
     | nil => simp at hm
     | cons u0 us =>
       cases us with
       | nil => simp at hm
       | cons u1 us' =>
         simp only [List.map_cons,List.cons.injEq] at hm
         exact ⟨u1 :: u0 :: us',List.Perm.swap u1 u0 us',by simp [hm.1,hm.2.1,hm.2.2]⟩
   | trans _ _ ih1 ih2 =>
     intro u hm;rcases ih1 hm with ⟨u1,hu1,hm1⟩;rcases ih2 hm1 with ⟨u2,hu2,hm2⟩;exact ⟨u2,hu1.trans hu2,hm2⟩
 rcases liftPerm hC hmC with ⟨uC',huC',hmC'⟩;rcases liftPerm hP hmP with ⟨uP',huP',hmP'⟩;rcases liftPerm hQ hmQ with ⟨uQ',huQ',hmQ'⟩
 refine ⟨x,y,z,fp,fq,uC',uP',uQ',hxyz,htr,hfx,?_,hfz,hd2,hfp,hfq,hne,
   hmC',hmP',hmQ',?_,fun u hu => hiC u (huC'.symm.subset hu),
   fun u hu => hiP u (huP'.symm.subset hu),fun u hu => hiQ u (huQ'.symm.subset hu)⟩
 · rw [hfy];exact coe_eq_coe.mpr ((hC.append hP).append hQ)
 · exact (((huC'.append huP').append huQ').pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma _w.toRealizable {d p q s r : ℕ} {bC bP bQ : List ℕ} {b c : Multiset ℕ}
   (hb : ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ)=b)
   (hc : Multiset.replicate ((d - r) / 2) 2+Multiset.replicate r 1=c)
   (h : _w d p q s r bC bP bQ) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,_,_,_,_,_,hxyz,htr,hfx,hfy,hfz,_⟩
 exact ⟨x,y,z,hfx,by rw [hfy,hb],by rw [hfz,hc],hxyz,htr⟩

private lemma _bp {d p q s r : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
   (hxyz : x * y * z=1) (htr : Transitive x y z)
   (hfx : fullCycleType x=p::ₘq::ₘMultiset.replicate s 1)
   (hfz : fullCycleType z=Multiset.replicate ((d - r) / 2) 2+Multiset.replicate r 1)
   (hd2 : 2 * ((d - r) / 2)+r=d)
   (hfp : oL x fp=p) (hfq : oL x fq=q) (hne : ¬ x.SameCycle fp fq)
   (hxa : x.SameCycle (y a) fp) :
   ∃ (x1 y1 z1 : Perm (Fin (d+1))),
     x1 * y1 * z1=1∧Transitive x1 y1 z1 ∧
     fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y1+{oL y a}=fullCycleType y+{oL y a+1} ∧
     fullCycleType z1=Multiset.replicate (((d+1) - (r+1)) / 2) 2+Multiset.replicate (r+1) 1 ∧
     oL x1 fp.succ=p+1∧oL x1 fq.succ=q ∧ ¬ x1.SameCycle fp.succ fq.succ ∧
     (∀ e : Fin d,oL y1 e.succ=if y.SameCycle a e then oL y e+1 else oL y e) ∧
     (∀ e1 e2 : Fin d,y1.SameCycle e1.succ e2.succ↔y.SameCycle e1 e2) ∧
     (∀ e : Fin d,x.SameCycle (y e) fp→ x1.SameCycle (y1 e.succ) fp.succ) ∧
     (∀ e : Fin d,x.SameCycle (y e) fq→ x1.SameCycle (y1 e.succ) fq.succ):=by
 rcases _c2 hxyz htr a with ⟨hxyz1,htr1,hfx1,hfy1,hfz1,hy1_0,_,_,hy1_other,hy1_same,_⟩;let x1:=_i x * swap (y a).succ (0 : Fin (d+1));let y1:=_i y * swap a.succ (0 : Fin (d+1));let z1:=_i z
 have hx1_sc : ∀ i j : Fin d,x1.SameCycle i.succ j.succ↔x.SameCycle i j :=
   fun i j => _b x (y a) i j
 have hy1_sc : ∀ i j : Fin d,y1.SameCycle i.succ j.succ↔y.SameCycle i j :=
   fun i j => _b y a i j
 have hx1_0_fp : x1.SameCycle 0 fp.succ:=by
   have h1 : x1.SameCycle (y a).succ 0 :=
     (_y (_i x) (_a x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
 have hx1_fp : oL x1 fp.succ=p+1:=by
   have hsc : x1.SameCycle (y a).succ fp.succ:=(hx1_sc (y a) fp).mpr hxa
   rw [← _d hsc,_K (_i x) (_a x (y a)),
     _p,_v,_d hxa,hfp]
 have hx1_fq : oL x1 fq.succ=q:=by
   have hnq : ¬ (_i x).SameCycle (y a).succ fq.succ:=fun hc =>
     hne (hxa.symm.trans ((_h x (y a) fq).mp hc))
   rw [_L (_i x) hnq (fun hc => _a x fq hc.symm),
     _p,hfq]
 have hfx1' : fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=hfx1;rw [_d hxa,hfp,hfx] at h1
   have h2 : fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
     rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have hfz1' : fullCycleType z1 =
     Multiset.replicate (((d+1) - (r+1)) / 2) 2+Multiset.replicate (r+1) 1:=by
   rw [show (d+1) - (r+1)=d - r by omega,hfz1,hfz,Multiset.replicate_succ]
   simp only [← singleton_add];abel
 have hy1_oL : ∀ e : Fin d,oL y1 e.succ=if y.SameCycle a e then oL y e+1 else oL y e:=by
   intro e
   by_cases hsc : y.SameCycle a e
   · simp only [hsc,↓reduceIte];have hsc1 : y1.SameCycle a.succ e.succ:=(hy1_sc a e).mpr hsc
     have hsc0 : y1.SameCycle a.succ 0 :=
       (_y (_i y) (_a y a) 0).mpr (Or.inr (SameCycle.refl _ 0))
     rw [← _d hsc1,_d hsc0,hy1_0,_d hsc]
   · simp only [hsc,↓reduceIte];exact (hy1_other e hsc).1
 have hinc_p : ∀ e : Fin d,x.SameCycle (y e) fp→ x1.SameCycle (y1 e.succ) fp.succ:=by
   intro e hxe
   by_cases hea : e=a
   · subst hea
     have hy1_a : y1 e.succ=0:=by
       change _i y (swap e.succ (0 : Fin (d+1)) e.succ)=0;rw [swap_apply_left,_s]
     rw [hy1_a];exact hx1_0_fp
   · have hy1_e : y1 e.succ=(y e).succ:=by
       change _i y (swap a.succ (0 : Fin (d+1)) e.succ)=(y e).succ;rw [swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero _),_m]
     rw [hy1_e];exact (hx1_sc (y e) fp).mpr hxe
 have hinc_q : ∀ e : Fin d,x.SameCycle (y e) fq→ x1.SameCycle (y1 e.succ) fq.succ:=by
   intro e hxe;have hea : e≠ a:=fun h => hne (hxa.symm.trans (h ▸ hxe))
   have hy1_e : y1 e.succ=(y e).succ:=by
     change _i y (swap a.succ (0 : Fin (d+1)) e.succ)=(y e).succ;rw [swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero _),_m]
   rw [hy1_e];exact (hx1_sc (y e) fq).mpr hxe
 exact ⟨x1,y1,z1,hxyz1,htr1,hfx1',hfy1,hfz1',hx1_fp,hx1_fq,
   fun hc => hne ((hx1_sc fp fq).mp hc),hy1_oL,hy1_sc,hinc_p,hinc_q⟩

private lemma _w.add_leaf_C_p {d p q s r w : ℕ} {bC bP bQ : List ℕ}
   (h : _w d p q s r (w :: bC) bP bQ) :
   _w (d+1) (p+1) q s (r+1) ((w+1) :: bC) bP bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 cases uC with
 | nil => simp at hmC
 | cons u0 us =>
   simp only [List.map_cons,List.cons.injEq] at hmC;rcases (hiC u0 (List.mem_cons_self)).1 with ⟨a,hya,hxa⟩
   rcases _bp hxyz htr hfx hfz hd2 hfp hfq hne hxa with
     ⟨x1,y1,z1,hxyz1,htr1,hfx1,hfy1,hfz1,hfp1,hfq1,hne1,hy1_oL,hy1_sc,hinc_p,hinc_q⟩
   have hoLa : oL y a=w:=by rw [← _d hya,hmC.1]
   have hfy1' : fullCycleType y1=((((w+1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ):=by
     rw [hoLa,hfy] at hfy1
     have h2 : fullCycleType y1+{w}=((((w+1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
       rw [hfy1];simp only [cons_append,_bT,← singleton_add];abel
     exact add_right_cancel h2
   have hpw_head : ∀ v ∈ us ++ uP ++ uQ,¬ y.SameCycle a v:=fun v hv hsc => by
     have hpw' : (u0 :: (us ++ uP ++ uQ)).Pairwise (fun a b => ¬ y.SameCycle a b):=by
       simpa [cons_append] using hpw
     have h0 : ¬ y.SameCycle u0 v:=(pairwise_cons.mp hpw').1 v hv;exact h0 (hya.trans hsc)
   have hmap_us : (us.map Fin.succ).map (oL y1)=bC:=by
     rw [← hmC.2,map_map];refine map_congr_left (fun v hv => ?_)
     simp only [Function.comp_def,hy1_oL v,
       hpw_head v (mem_append_left uQ (mem_append_left uP hv)),↓reduceIte]
   have hmap_P : (uP.map Fin.succ).map (oL y1)=bP:=by
     rw [← hmP,map_map];refine map_congr_left (fun v hv => ?_)
     simp only [Function.comp_def,hy1_oL v,
       hpw_head v (mem_append_left uQ (mem_append_right us hv)),↓reduceIte]
   have hmap_Q : (uQ.map Fin.succ).map (oL y1)=bQ:=by
     rw [← hmQ,map_map];refine map_congr_left (fun v hv => ?_);simp only [Function.comp_def,hy1_oL v,hpw_head v (mem_append_right (us ++ uP) hv),↓reduceIte]
   refine ⟨x1,y1,z1,fp.succ,fq.succ,u0.succ :: us.map Fin.succ,uP.map Fin.succ,uQ.map Fin.succ,
     hxyz1,htr1,hfx1,hfy1',hfz1,by omega,hfp1,hfq1,hne1,?_,hmap_P,hmap_Q,?_,?_,?_,?_⟩
   · simp only [List.map_cons,hy1_oL u0,hya.symm,↓reduceIte,hmC.1,hmap_us]
   · have hmap_all : (u0.succ :: us.map Fin.succ) ++ uP.map Fin.succ ++ uQ.map Fin.succ =
         ((u0 :: us) ++ uP ++ uQ).map Fin.succ:=by simp [map_append]
     rw [hmap_all,pairwise_map];exact hpw.imp (fun {e1 e2} hne_sc hsc => hne_sc ((hy1_sc e1 e2).mp hsc))
   · intro u hu
     have hu_mem : ∃ e ∈ (u0 :: us),e.succ=u:=by
       rcases List.mem_cons.mp hu with rfl | hu'
       · exact ⟨u0,List.mem_cons_self,rfl⟩
       · rcases List.mem_map.mp hu' with ⟨e,he,rfl⟩;exact ⟨e,List.mem_cons_of_mem _ he,rfl⟩
     rcases hu_mem with ⟨e,he,rfl⟩;rcases (hiC e he).1 with ⟨c1,hyc1,hxc1⟩;rcases (hiC e he).2 with ⟨c2,hyc2,hxc2⟩
     exact ⟨⟨c1.succ,(hy1_sc e c1).mpr hyc1,hinc_p c1 hxc1⟩,
            ⟨c2.succ,(hy1_sc e c2).mpr hyc2,hinc_q c2 hxc2⟩⟩
   · intro u hu;rcases List.mem_map.mp hu with ⟨e,he,rfl⟩;rcases hiP e he with ⟨c1,hyc1,hxc1⟩;exact ⟨c1.succ,(hy1_sc e c1).mpr hyc1,hinc_p c1 hxc1⟩
   · intro u hu;rcases List.mem_map.mp hu with ⟨e,he,rfl⟩;rcases hiQ e he with ⟨c1,hyc1,hxc1⟩;exact ⟨c1.succ,(hy1_sc e c1).mpr hyc1,hinc_q c1 hxc1⟩

private lemma _w.add_leaf_P {d p q s r w : ℕ} {bC bP bQ : List ℕ}
   (h : _w d p q s r bC (w :: bP) bQ) :
   _w (d+1) (p+1) q s (r+1) bC ((w+1) :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,hxyz,htr,hfx,hfy,hfz,hd2,
   hfp,hfq,hne,hmC,hmP,hmQ,hpw,hiC,hiP,hiQ⟩
 cases uP with
 | nil => simp at hmP
 | cons u0 us =>
   simp only [List.map_cons,List.cons.injEq] at hmP;rcases hiP u0 (List.mem_cons_self) with ⟨a,hya,hxa⟩
   rcases _bp hxyz htr hfx hfz hd2 hfp hfq hne hxa with
     ⟨x1,y1,z1,hxyz1,htr1,hfx1,hfy1,hfz1,hfp1,hfq1,hne1,hy1_oL,hy1_sc,hinc_p,hinc_q⟩
   have hoLa : oL y a=w:=by rw [← _d hya,hmP.1]
   have hfy1' : fullCycleType y1=((bC ++ ((w+1) :: bP) ++ bQ : List ℕ) : Multiset ℕ):=by
     rw [hoLa,hfy] at hfy1
     have h2 : fullCycleType y1+{w}=((bC ++ ((w+1) :: bP) ++ bQ : List ℕ) : Multiset ℕ)+{w}:=by
       rw [hfy1];simp only [← coe_add,_bT,← singleton_add];abel
     exact add_right_cancel h2
   have hpw_rot : (u0 :: (uC ++ us ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2):=by
     have hperm : (uC ++ (u0 :: us) ++ uQ).Perm (u0 :: (uC ++ us ++ uQ)):=by
       rw [append_assoc];have h1 : (uC ++ u0 :: (us ++ uQ)).Perm (u0 :: (uC ++ (us ++ uQ))):=perm_middle;simp only [append_assoc] at h1 ⊢;exact h1
     exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
   have hpw_head : ∀ v ∈ uC ++ us ++ uQ,¬ y.SameCycle a v:=fun v hv hsc =>
     (pairwise_cons.mp hpw_rot).1 v hv (hya.trans hsc)
   have hmap_C : (uC.map Fin.succ).map (oL y1)=bC:=by
     rw [← hmC,map_map];refine map_congr_left (fun v hv => ?_)
     simp only [Function.comp_def,hy1_oL v,
       hpw_head v (mem_append_left uQ (mem_append_left us hv)),↓reduceIte]
   have hmap_us : (us.map Fin.succ).map (oL y1)=bP:=by
     rw [← hmP.2,map_map];refine map_congr_left (fun v hv => ?_)
     simp only [Function.comp_def,hy1_oL v,
       hpw_head v (mem_append_left uQ (mem_append_right uC hv)),↓reduceIte]
   have hmap_Q : (uQ.map Fin.succ).map (oL y1)=bQ:=by
     rw [← hmQ,map_map];refine map_congr_left (fun v hv => ?_);simp only [Function.comp_def,hy1_oL v,hpw_head v (mem_append_right (uC ++ us) hv),↓reduceIte]
   refine ⟨x1,y1,z1,fp.succ,fq.succ,uC.map Fin.succ,u0.succ :: us.map Fin.succ,uQ.map Fin.succ,
     hxyz1,htr1,hfx1,hfy1',hfz1,by omega,hfp1,hfq1,hne1,hmap_C,?_,hmap_Q,?_,?_,?_,?_⟩
   · simp only [List.map_cons,hy1_oL u0,hya.symm,↓reduceIte,hmP.1,hmap_us]
   · have hmap_all : uC.map Fin.succ ++ (u0.succ :: us.map Fin.succ) ++ uQ.map Fin.succ =
         (uC ++ (u0 :: us) ++ uQ).map Fin.succ:=by simp [map_append]
     rw [hmap_all,pairwise_map];exact hpw.imp (fun {e1 e2} hne_sc hsc => hne_sc ((hy1_sc e1 e2).mp hsc))
   · intro u hu;rcases List.mem_map.mp hu with ⟨e,he,rfl⟩;rcases (hiC e he).1 with ⟨c1,hyc1,hxc1⟩;rcases (hiC e he).2 with ⟨c2,hyc2,hxc2⟩
     exact ⟨⟨c1.succ,(hy1_sc e c1).mpr hyc1,hinc_p c1 hxc1⟩,
            ⟨c2.succ,(hy1_sc e c2).mpr hyc2,hinc_q c2 hxc2⟩⟩
   · intro u hu
     have hu_mem : ∃ e ∈ (u0 :: us),e.succ=u:=by
       rcases List.mem_cons.mp hu with rfl | hu'
       · exact ⟨u0,List.mem_cons_self,rfl⟩
       · rcases List.mem_map.mp hu' with ⟨e,he,rfl⟩;exact ⟨e,List.mem_cons_of_mem _ he,rfl⟩
     rcases hu_mem with ⟨e,he,rfl⟩;rcases hiP e he with ⟨c1,hyc1,hxc1⟩;exact ⟨c1.succ,(hy1_sc e c1).mpr hyc1,hinc_p c1 hxc1⟩
   · intro u hu;rcases List.mem_map.mp hu with ⟨e,he,rfl⟩;rcases hiQ e he with ⟨c1,hyc1,hxc1⟩;exact ⟨c1.succ,(hy1_sc e c1).mpr hyc1,hinc_q c1 hxc1⟩

private lemma _w.inc_C_p (k : ℕ) :
   ∀ {d p q s r : ℕ} {bC bC' bP bQ : List ℕ},
   List.Forall₂ (· ≤ ·) bC bC'→ bC'.sum - bC.sum=k →
   _w d p q s r bC bP bQ →
   _w (d+k) (p+k) q s (r+k) bC' bP bQ:=by
 induction k with
 | zero =>
   intro d p q s r bC bC' bP bQ hle hk h
   have heq : bC=bC':=_J hle (by omega)
   subst heq;simpa using h
 | succ k ih =>
   intro d p q s r bC bC' bP bQ hle hk h;have hsum_le:=_r hle
   rcases _ak hle (by omega) with ⟨bMid,rest,w,hle_mid,hsum_mid,hp_mid,hp_end⟩
   have h1:=ih hle_mid (by omega) h
   have h2:=(h1.perm hp_mid (List.Perm.refl _) (List.Perm.refl _)).add_leaf_C_p;exact (h2.perm hp_end.symm (List.Perm.refl _) (List.Perm.refl _))

private lemma _w.inc_C_q {d p q s r k : ℕ} {bC bC' bP bQ : List ℕ}
   (hle : List.Forall₂ (· ≤ ·) bC bC') (hk : bC'.sum - bC.sum=k)
   (h : _w d p q s r bC bP bQ) :
   _w (d+k) p (q+k) s (r+k) bC' bP bQ :=
 (h.swap_pq.inc_C_p k hle hk).swap_pq

private lemma _w.inc_P (k : ℕ) :
   ∀ {d p q s r : ℕ} {bC bP bP' bQ : List ℕ},
   List.Forall₂ (· ≤ ·) bP bP'→ bP'.sum - bP.sum=k →
   _w d p q s r bC bP bQ →
   _w (d+k) (p+k) q s (r+k) bC bP' bQ:=by
 induction k with
 | zero =>
   intro d p q s r bC bP bP' bQ hle hk h
   have heq : bP=bP':=_J hle (by omega)
   subst heq;simpa using h
 | succ k ih =>
   intro d p q s r bC bP bP' bQ hle hk h;have hsum_le:=_r hle
   rcases _ak hle (by omega) with ⟨bMid,rest,w,hle_mid,hsum_mid,hp_mid,hp_end⟩
   have h1:=ih hle_mid (by omega) h
   have h2:=(h1.perm (List.Perm.refl _) hp_mid (List.Perm.refl _)).add_leaf_P;exact (h2.perm (List.Perm.refl _) hp_end.symm (List.Perm.refl _))

private lemma _w.inc_Q {d p q s r k : ℕ} {bC bP bQ bQ' : List ℕ}
   (hle : List.Forall₂ (· ≤ ·) bQ bQ') (hk : bQ'.sum - bQ.sum=k)
   (h : _w d p q s r bC bP bQ) :
   _w (d+k) p (q+k) s (r+k) bC bP bQ' :=
 (h.swap_pq.inc_P k hle hk).swap_pq

private lemma _bM (lo : ℕ) (L : List ℕ) (hge : ∀ x ∈ L,lo≤ x) :
   ∀ (rem : ℕ),rem≤ L.sum - lo * L.length →
   ∃ L' : List ℕ,List.Forall₂ (· ≤ ·) L' L∧(∀ x ∈ L',lo≤ x) ∧
     L.sum - L'.sum=rem∧L'.length=L.length:=by
 induction L with
 | nil =>
   intro rem hrem;simp at hrem;subst hrem
   exact ⟨[],List.Forall₂.nil,by simp,rfl,rfl⟩
 | cons a t ih =>
   intro rem hrem;have ha:=hge a (List.mem_cons_self);have ht_ge : ∀ x ∈ t,lo≤ x:=fun x hx => hge x (List.mem_cons_of_mem _ hx)
   have ht_sum_ge : lo * t.length≤ t.sum:=by
     rw [Nat.mul_comm];exact _q (L:=t) (a:=lo) ht_ge
   set dec:=min rem (a - lo)
   have hrem' : rem - dec≤ t.sum - lo * t.length:=by
     simp only [List.sum_cons,length_cons,Nat.mul_succ] at hrem;omega
   rcases ih ht_ge (rem - dec) hrem' with ⟨t',hle',hge',hsub',hlen'⟩;have ht'_le : t'.sum≤ t.sum:=_r hle'
   refine ⟨(a - dec) :: t',List.Forall₂.cons (by omega) hle',?_,?_,by simp [hlen']⟩
   · intro x hx;rcases List.mem_cons.mp hx with rfl | hx'
     · omega
     · exact hge' x hx'
   · simp only [List.sum_cons];omega

private lemma _b6 (L : List ℕ) (hev : ∀ x ∈ L,Even x∧2≤ x) :
   ∀ (rem : ℕ),Even rem→ rem≤ L.sum - 2 * L.length →
   ∃ L' : List ℕ,List.Forall₂ (· ≤ ·) L' L∧(∀ x ∈ L',Even x∧2≤ x) ∧
     L.sum - L'.sum=rem∧L'.length=L.length:=by
 induction L with
 | nil =>
   intro rem _ hrem;simp at hrem;subst hrem
   exact ⟨[],List.Forall₂.nil,by simp,rfl,rfl⟩
 | cons a t ih =>
   intro rem hrem_ev hrem;have ha:=hev a (List.mem_cons_self);have ht_ev : ∀ x ∈ t,Even x∧2≤ x:=fun x hx => hev x (List.mem_cons_of_mem _ hx)
   have ht_sum_ge : 2 * t.length≤ t.sum:=by
     have:=_q (L:=t) (a:=2) (fun x hx => (ht_ev x hx).2);omega
   set dec:=min rem (a - 2)
   have hdec_ev : Even dec:=by
     by_cases h : rem≤ a - 2
     · simpa [dec,Nat.min_eq_left h] using hrem_ev
     · rw [show dec=a - 2 by omega]
       rcases ha.1 with ⟨k,rfl⟩;refine ⟨k - 1,?_⟩;omega
   have hrem'_ev : Even (rem - dec):=by
     rcases hrem_ev with ⟨r1,hr1⟩;rcases hdec_ev with ⟨r2,hr2⟩;refine ⟨r1 - r2,?_⟩;omega
   have hrem' : rem - dec≤ t.sum - 2 * t.length:=by
     simp only [List.sum_cons,length_cons,Nat.mul_succ] at hrem;omega
   rcases ih ht_ev (rem - dec) hrem'_ev hrem' with ⟨t',hle',hge',hsub',hlen'⟩;have ht'_le : t'.sum≤ t.sum:=_r hle'
   refine ⟨(a - dec) :: t',List.Forall₂.cons (by omega) hle',?_,?_,by simp [hlen']⟩
   · intro x hx;rcases List.mem_cons.mp hx with rfl | hx'
     · rcases ha.1 with ⟨r1,hr1⟩;rcases hdec_ev with ⟨r2,hr2⟩
       exact ⟨⟨r1 - r2,by omega⟩,by omega⟩
     · exact hge' x hx'
   · simp only [List.sum_cons];omega

private lemma _bL (C : List ℕ) (hge2 : ∀ x ∈ C,2≤ x) :
   ∃ C' : List ℕ,List.Forall₂ (· ≤ ·) C' C∧(∀ x ∈ C',Even x∧2≤ x) ∧
     C.sum - C'.sum=(C.filter (fun x => decide (Odd x))).length∧C'.length=C.length:=by
 induction C with
 | nil => exact ⟨[],List.Forall₂.nil,by simp,rfl,rfl⟩
 | cons a t ih =>
   have ha:=hge2 a (List.mem_cons_self);rcases ih (fun x hx => hge2 x (List.mem_cons_of_mem _ hx)) with ⟨t',hle',hev',hsub',hlen'⟩;have ht'_le : t'.sum≤ t.sum:=_r hle'
   by_cases hao : Odd a
   · rcases hao with ⟨k,rfl⟩
     refine ⟨(2 * k) :: t',List.Forall₂.cons (by omega) hle',?_,?_,by simp [hlen']⟩
     · intro x hx;rcases List.mem_cons.mp hx with rfl | hx'
       · exact ⟨⟨k,by omega⟩,by omega⟩
       · exact hev' x hx'
     · simp [show Odd (2 * k+1) from ⟨k,rfl⟩];omega
   · have haev : Even a:=Nat.not_odd_iff_even.mp hao
     refine ⟨a :: t',List.Forall₂.cons le_rfl hle',?_,?_,by simp [hlen']⟩
     · intro x hx;rcases List.mem_cons.mp hx with rfl | hx'
       · exact ⟨haev,ha⟩
       · exact hev' x hx'
     · simp [hao];omega

private lemma _c0 {p q s b1 m ep : ℕ} {O_rem E_dec : List ℕ}
   (hb1 : 2≤ b1) (hpq : p≤ q) (hm1 : 1≤ m) (hOlen : O_rem.length=2 * m)
   (hO_odd : ∀ x ∈ O_rem,Odd x) (hO_ge3 : ∀ x ∈ O_rem,3≤ x)
   (hO_sort : O_rem.Pairwise (· ≤ ·))
   (hE_b1_ge : ∀ x ∈ O_rem.take m,b1 * (x - 3)≤ E_dec.sum - 2 * E_dec.length)
   (hcard : 2 * (O_rem.length+E_dec.length)+s=p+q - b1)
   (hOb_sum_ge : 3 * m≤ (O_rem.drop m).sum)
   (hW_le_s : ((O_rem.take m).map (fun x => (x - 1) / 2)).sum≤ s)
   (hslack_eq : ((O_rem.drop m).sum - 3 * m)+(E_dec.sum - 2 * E_dec.length) =
     2 * (s - ((O_rem.take m).map (fun x => (x - 1) / 2)).sum))
   (hep_le : ep≤ (O_rem.take m).length)
   (hPmax : ep=(O_rem.take m).length ∨
     p < (O_rem.drop m ++ E_dec).length +
       (((O_rem.take m).take (ep+1)).map (fun x => (x - 1) / 2)).sum+2 * (ep+1)) :
   p - b1 - (s - ((O_rem.take m).map (fun x => (x - 1) / 2)).sum) ≤
     (O_rem.drop m ++ E_dec).length +
       (((O_rem.take m).take ep).map (fun x => (x - 1) / 2)).sum+2 * ep:=by
 set O_small:=O_rem.take m;set O_big:=O_rem.drop m;set W:=(O_small.map (fun x => (x - 1) / 2)).sum;set C:=O_big ++ E_dec
 have hOs_len : O_small.length=m:=by simp [O_small,hOlen];omega
 have hOb_len : O_big.length=m:=by simp [O_big,hOlen];omega
 have hClen : C.length=m+E_dec.length:=by simp [C,hOb_len]
 by_cases hep_eq : ep=m
 · have htake : O_small.take ep=O_small:=List.take_of_length_le (by clear * - hep_eq hOs_len;omega)
   rw [htake,hep_eq];clear * - hcard hClen hOlen hpq hW_le_s;omega
 · have hep_lt : ep < m:=by clear * - hep_eq hep_le hOs_len;omega
   have hPgt : p < C.length+((O_small.take (ep+1)).map (fun x => (x - 1) / 2)).sum+2 * (ep+1) :=
     hPmax.resolve_left (by clear * - hep_eq hOs_len;omega)
   set x:=O_small[ep]'(by clear * - hep_lt hOs_len;omega)
   have htake_succ : ((O_small.take (ep+1)).map (fun y => (y - 1) / 2)).sum =
       ((O_small.take ep).map (fun y => (y - 1) / 2)).sum+(x - 1) / 2:=by
     rw [List.take_succ_eq_append_getElem (by clear * - hep_lt hOs_len;omega),map_append,sum_append];simp [x]
   have hxo : Odd x:=hO_odd x (mem_of_mem_take (getElem_mem _));have hx3 : 3≤ x:=hO_ge3 x (mem_of_mem_take (getElem_mem _))
   have hOb_ge_x : ∀ y ∈ O_big,x≤ y:=by
     intro y hy;rcases getElem_of_mem hy with ⟨j,hj,rfl⟩
     have hle:=pairwise_iff_getElem.mp hO_sort ep (m+j)
       (by clear * - hep_lt hOlen;omega) (by clear * - hj hOb_len hOlen;omega) (by clear * - hep_lt;omega)
     have h1 : O_small[ep]'(by clear * - hep_lt hOs_len;omega)=O_rem[ep]'(by clear * - hep_lt hOlen;omega):=getElem_take
     have h2 : O_big[j]=O_rem[m+j]'(by clear * - hj hOb_len hOlen;omega):=getElem_drop
     rw [← h1,← h2] at hle;exact hle
   have hOb_x_sum : m * x≤ O_big.sum:=by
     have:=_q (L:=O_big) (a:=x) hOb_ge_x;rw [hOb_len] at this;exact this
   have hOb_diff : x - 3≤ O_big.sum - 3 * m:=by
     have h1 : 1 * (x - 3)≤ m * (x - 3):=Nat.mul_le_mul_right (x - 3) hm1;simp only [Nat.mul_sub_left_distrib,one_mul,Nat.mul_comm m 3] at h1;clear * - h1 hOb_x_sum hOb_sum_ge;omega
   have hE_diff:=hE_b1_ge x (getElem_mem _);have h2x : 2 * (x - 3)≤ b1 * (x - 3):=Nat.mul_le_mul_right (x - 3) hb1
   have hstep : 2+(x - 1) / 2≤ b1+(s - W)+1:=by
     rcases hxo with ⟨k,hk⟩;clear * - hk hx3 hOb_diff hE_diff h2x hslack_eq hb1;omega
   rw [htake_succ] at hPgt;clear * - hPgt hstep;omega

private lemma _c7 {p q s b1 m ep : ℕ} {O_rem E_orig E_dec : List ℕ}
   (_hb1 : 2≤ b1) (hpq : p≤ q) (hm1 : 1≤ m) (hOlen : O_rem.length=2 * m)
   (hO_odd : ∀ x ∈ O_rem,Odd x) (hO_ge3 : ∀ x ∈ O_rem,3≤ x)
   (hE_ev : ∀ x ∈ E_dec,Even x∧2≤ x)
   (hE_le : List.Forall₂ (· ≤ ·) E_dec E_orig) (hE_sub : E_orig.sum - E_dec.sum=b1)
   (hp_gt : m+E_dec.length+b1 < p)
   (hcard : 2 * (O_rem.length+E_dec.length)+s=p+q - b1)
   (hsum : O_rem.sum+E_dec.sum=p+q - b1+s)
   (hW_le_s : ((O_rem.take m).map (fun x => (x - 1) / 2)).sum≤ s)
   (hep_le : ep≤ (O_rem.take m).length)
   (hPw : (O_rem.drop m ++ E_dec).length +
     (((O_rem.take m).take ep).map (fun x => (x - 1) / 2)).sum+2 * ep≤ p)
   (hval_ge : p - b1 - (s - ((O_rem.take m).map (fun x => (x - 1) / 2)).sum) ≤
     (O_rem.drop m ++ E_dec).length +
       (((O_rem.take m).take ep).map (fun x => (x - 1) / 2)).sum+2 * ep) :
   ∃ (P Q : List ℕ) (dp : ℕ),
     dp≤ b1 ∧
     (P ++ Q).Perm (O_rem.take m) ∧
     List.Forall₂ (· ≤ ·) (O_rem.drop m ++ E_dec) (O_rem.drop m ++ E_orig) ∧
     (O_rem.drop m ++ E_orig).sum - (O_rem.drop m ++ E_dec).sum=b1 ∧
     _g (p+q - b1+s) (p - dp) (q - (b1 - dp)) s (O_rem.drop m ++ E_dec) P Q:=by
 set O_small:=O_rem.take m;set O_big:=O_rem.drop m;set W:=(O_small.map (fun x => (x - 1) / 2)).sum;set C:=O_big ++ E_dec;set val_ep:=C.length+((O_small.take ep).map (fun x => (x - 1) / 2)).sum+2 * ep
 have hOs_len : O_small.length=m:=by simp [O_small,hOlen];omega
 have hOb_len : O_big.length=m:=by simp [O_big,hOlen];omega
 have hClen : C.length=m+E_dec.length:=by simp [C,hOb_len]
 have hCne : C≠ []:=by intro h0;rw [h0] at hClen;simp at hClen;clear * - hClen hm1;omega
 have hO_sum_eq : O_small.sum+O_big.sum=O_rem.sum:=by rw [← sum_append,take_append_drop]
 obtain ⟨dp,hdp_le,hdp_sub,hdp_ge⟩ :
     ∃ dp : ℕ,dp≤ b1∧dp≤ p - val_ep∧(dp=b1∨dp=p - val_ep) :=
   ⟨min b1 (p - val_ep),Nat.min_le_left _ _,Nat.min_le_right _ _,min_choice _ _⟩
 set P:=O_small.take ep;set Q:=O_small.drop ep
 have hP_len : P.length=ep:=by simp [P,hOs_len];clear * - hep_le hOs_len;omega
 have hQ_len : Q.length=m - ep:=by simp [Q,hOs_len]
 have hsplit_W:=_aV O_small (fun y => (y - 1) / 2) ep
 have hCodd : (C.filter (fun x => decide (Odd x))).length=m:=by
   rw [filter_append,length_append]
   have h1 : (O_big.filter (fun x => decide (Odd x))).length=m:=by
     rw [filter_eq_self.mpr (fun x hx => by simp [hO_odd x (mem_of_mem_drop hx)]),hOb_len]
   have h2 : (E_dec.filter (fun x => decide (Odd x))).length=0:=by
     rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
   clear * - h1 h2;omega
 have hPodd : (P.filter (fun x => decide (Odd x))).length=ep:=by
   rw [filter_eq_self.mpr (fun x hx => by simp [hO_odd x (mem_of_mem_take (mem_of_mem_take hx))]),hP_len]
 have hQodd : (Q.filter (fun x => decide (Odd x))).length=m - ep:=by
   rw [filter_eq_self.mpr (fun x hx => by simp [hO_odd x (mem_of_mem_take (mem_of_mem_drop hx))]),hQ_len]
 have hPQ_sum : P.sum+Q.sum=O_small.sum:=by rw [← sum_append,take_append_drop]
 have hval_eq : val_ep=C.length+(P.map (fun x => (x - 1) / 2)).sum+2 * P.length:=by
   simp only [val_ep,P,hP_len]
 have hdim_eq : (p - dp)+(q - (b1 - dp))+s=p+q - b1+s:=by
   have h1 : dp≤ p:=le_trans hdp_sub (Nat.sub_le _ _)
   have h2 : b1≤ q:=by clear * - hp_gt hpq;omega
   clear * - h1 h2 hdp_le;omega
 have hPw_dp : (P.map (fun x => (x - 1) / 2)).sum+C.length+2 * P.length≤ p - dp:=by
   clear * - hval_eq hdp_sub hPw;omega
 have hQw_dp : (Q.map (fun x => (x - 1) / 2)).sum+C.length+2 * Q.length≤ q - (b1 - dp):=by
   have hW_eq : (P.map (fun x => (x - 1) / 2)).sum+(Q.map (fun x => (x - 1) / 2)).sum=W:=hsplit_W
   have hq_lhs : (Q.map (fun x => (x - 1) / 2)).sum+C.length+2 * Q.length =
       2 * C.length+W+2 * m - val_ep:=by
     clear * - hW_eq hval_eq hP_len hQ_len hep_le hOs_len;omega
   rw [hq_lhs]
   exact _c6 (by clear * - hcard hOlen hClen;omega) (by clear * - hClen;omega)
     hval_ge hPw hW_le_s hdp_le hdp_ge
 have hC2_raw : _g ((p - dp)+(q - (b1 - dp))+s) (p - dp) (q - (b1 - dp)) s C P Q :=
   _aK hCne
     (fun x hx => by
       rcases mem_append.mp hx with h | h
       · have:=hO_ge3 x (mem_of_mem_drop h);omega
       · exact (hE_ev x h).2)
     (fun x hx => by have:=hO_ge3 x (mem_of_mem_take (mem_of_mem_take hx));omega)
     (fun x hx => by have:=hO_ge3 x (mem_of_mem_take (mem_of_mem_drop hx));omega)
     (fun hne => by rcases exists_mem_of_ne_nil _ hne with ⟨x,hx⟩;exact ⟨x,hx,hO_odd x (mem_of_mem_take (mem_of_mem_take hx))⟩)
     (fun hne => by rcases exists_mem_of_ne_nil _ hne with ⟨x,hx⟩;exact ⟨x,hx,hO_odd x (mem_of_mem_take (mem_of_mem_drop hx))⟩)
     hPw_dp hQw_dp
     (by clear * - hCodd hPodd hQodd hep_le hOs_len;omega)
     (by clear * - hClen hP_len hQ_len hcard hOlen hdim_eq hep_le hOs_len;omega)
     (by
       have hCsum : C.sum=O_big.sum+E_dec.sum:=sum_append
       clear * - hCsum hPQ_sum hO_sum_eq hsum hdim_eq;omega)
 rw [hdim_eq] at hC2_raw
 have hC_le : List.Forall₂ (· ≤ ·) C (O_big ++ E_orig) :=
   _av (_a6 _) hE_le
 refine ⟨P,Q,dp,hdp_le,by simp [P,Q,take_append_drop],hC_le,?_,hC2_raw⟩
 simp only [C,sum_append];have hEle:=_r hE_le;clear * - hEle hE_sub;omega

private lemma _bZ {p q s b1 : ℕ} {O_rem E_orig E_dec : List ℕ}
   (hb1 : 2≤ b1) (_hs2 : 2≤ s) (hpq : p≤ q)
   (hO_odd : ∀ x ∈ O_rem,Odd x) (hO_ge3 : ∀ x ∈ O_rem,3≤ x)
   (hO_sort : O_rem.Pairwise (· ≤ ·)) (hO_even : Even O_rem.length) (hO_pos : 2≤ O_rem.length)
   (hE_ev : ∀ x ∈ E_dec,Even x∧2≤ x)
   (hE_le : List.Forall₂ (· ≤ ·) E_dec E_orig) (hE_sub : E_orig.sum - E_dec.sum=b1)
   (hE_b1_ge : ∀ x ∈ O_rem.take (O_rem.length / 2),
     b1 * (x - 3)≤ E_dec.sum - 2 * E_dec.length)
   (hp_gt : O_rem.length / 2+E_dec.length+b1 < p)
   (hcard : 2 * (O_rem.length+E_dec.length)+s=p+q - b1)
   (hsum : O_rem.sum+E_dec.sum=p+q - b1+s) :
   ∃ (P Q : List ℕ) (dp : ℕ),
     dp≤ b1 ∧
     (P ++ Q).Perm (O_rem.take (O_rem.length / 2)) ∧
     List.Forall₂ (· ≤ ·) (O_rem.drop (O_rem.length / 2) ++ E_dec)
       (O_rem.drop (O_rem.length / 2) ++ E_orig) ∧
     (O_rem.drop (O_rem.length / 2) ++ E_orig).sum -
       (O_rem.drop (O_rem.length / 2) ++ E_dec).sum=b1 ∧
     _g (p+q - b1+s) (p - dp) (q - (b1 - dp)) s
       (O_rem.drop (O_rem.length / 2) ++ E_dec) P Q:=by
 set m:=O_rem.length / 2
 have hm1 : 1≤ m:=by clear * - hO_pos;omega
 have hOlen : O_rem.length=2 * m:=by rcases hO_even with ⟨k,hk⟩;clear * - hk;omega
 set O_small:=O_rem.take m;set O_big:=O_rem.drop m
 have hOs_len : O_small.length=m:=by simp [O_small,hOlen];omega
 have hOb_len : O_big.length=m:=by simp [O_big,hOlen];omega
 have hOs_odd : ∀ x ∈ O_small,Odd x:=fun x hx => hO_odd x (mem_of_mem_take hx);have hOb_ge3 : ∀ x ∈ O_big,3≤ x:=fun x hx => hO_ge3 x (mem_of_mem_drop hx);have hOs_ge3 : ∀ x ∈ O_small,3≤ x:=fun x hx => hO_ge3 x (mem_of_mem_take hx)
 have hOs_sum_wt : O_small.sum=m+2 * (O_small.map (fun x => (x - 1) / 2)).sum:=by
   have hid:=_ax (L:=O_small) (fun x hx => by have:=hOs_ge3 x hx;omega)
   have hfe : (O_small.filter (fun x => decide (Even x))).length=0:=by
     rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_even_iff_odd.mpr (hOs_odd x hx)]
   rw [hfe,hOs_len] at hid;clear * - hid;omega
 set W:=(O_small.map (fun x => (x - 1) / 2)).sum
 have hOb_sum_ge : 3 * m≤ O_big.sum:=by
   have h1:=_q (L:=O_big) (a:=3) hOb_ge3;rw [hOb_len] at h1;clear * - h1;omega
 have hE_sum_ge : 2 * E_dec.length≤ E_dec.sum:=by
   have h1:=_q (L:=E_dec) (a:=2) (fun x hx => (hE_ev x hx).2);clear * - h1;omega
 have hO_sum_eq : O_small.sum+O_big.sum=O_rem.sum:=by
   rw [← sum_append,take_append_drop]
 have hW_le_s : W≤ s:=by clear * - hOs_sum_wt hOb_sum_ge hE_sum_ge hO_sum_eq hcard hsum hOlen;omega
 have hslack_eq : (O_big.sum - 3 * m)+(E_dec.sum - 2 * E_dec.length)=2 * (s - W):=by
   clear * - hOs_sum_wt hOb_sum_ge hE_sum_ge hO_sum_eq hcard hsum hOlen;omega
 set C:=O_big ++ E_dec
 have hClen : C.length=m+E_dec.length:=by simp [C,hOb_len]
 rcases _b8 O_small C.length p (by clear * - hp_gt hClen;omega) with ⟨ep,hep_le,hPw,hPmax⟩
 have hval_ge:=_c0 hb1 hpq hm1 hOlen hO_odd hO_ge3 hO_sort hE_b1_ge hcard
   hOb_sum_ge hW_le_s hslack_eq hep_le hPmax
 exact _c7 hb1 hpq hm1 hOlen hO_odd hO_ge3 hE_ev hE_le hE_sub hp_gt hcard hsum
   hW_le_s hep_le hPw hval_ge

private lemma _cn {d p q s b1 b2 : ℕ} {b c : Multiset ℕ} {Lc : List ℕ}
   (hp4 : 4≤ p) (_hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hb1 : 2≤ b1) (hb2_eq : b2=c.card+s)
   (hLc_coe : (Lc : Multiset ℕ)=c) (hLc_len : Lc.length=c.card)
   (hLc_sum : Lc.sum=d) (hLc_ge2 : ∀ y ∈ Lc,2≤ y) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hbc_sum : (b1+b2)+c.card=p+q) (_hb_sum_eq : b1+2 * b2=d)
   (hfinish : ∀ {d' : ℕ},d'=d→ ∀ (C P Q : List ℕ),
     ((C ++ P ++ Q : List ℕ) : Multiset ℕ)=c→ _w d' p q s b1 C P Q →
     ∃ x y z : Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=b∧fullCycleType z=c∧x * y * z=1∧Transitive x y z)
   (hoc_le : (Lc.filter (fun y => decide (Odd y))).length≤ b1)
   (hcp : ¬ c.card≤ p) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 set oc:=(Lc.filter (fun y => decide (Odd y))).length;set nq:=c.card - p;set Q0:=Lc.take nq;set C0:=Lc.drop nq
 have hQ0_len : Q0.length=nq:=by simp [Q0,hLc_len];omega
 have hC0_len : C0.length=p:=by simp [C0,hLc_len];omega
 have hQ0_ge2 : ∀ y ∈ Q0,2≤ y:=fun y hy => hLc_ge2 y (mem_of_mem_take hy);have hC0_ge2 : ∀ y ∈ C0,2≤ y:=fun y hy => hLc_ge2 y (mem_of_mem_drop hy)
 have hQ0C0_sum : Q0.sum+C0.sum=d:=by rw [← sum_append,take_append_drop,hLc_sum]
 rcases _bL C0 hC0_ge2 with ⟨C1,hle_C1,hev_C1,hsub_C1,hlen_C1⟩;have hC1_le : C1.sum≤ C0.sum:=_r hle_C1;set ocC:=(C0.filter (fun x => decide (Odd x))).length
 have hocC_le : ocC≤ b1:=by
   have h1 : oc=(Q0.filter (fun x => decide (Odd x))).length+ocC:=by
     have:=congrArg (fun l => (l.filter (fun x => decide (Odd x))).length) (take_append_drop nq Lc);rw [filter_append,length_append] at this;exact this.symm
   omega
 set rem1:=b1 - ocC
 have hQ0_sum_ge : 2 * nq≤ Q0.sum:=by
   have:=_q (L:=Q0) (a:=2) hQ0_ge2;rw [hQ0_len] at this;omega
 have hC1_sum_ge : 2 * p≤ C1.sum:=by
   have:=_q (L:=C1) (a:=2) (fun x hx => (hev_C1 x hx).2);rw [hlen_C1,hC0_len] at this;omega
 set decQ:=min rem1 (Q0.sum - nq)
 rcases _bM 1 Q0 (fun y hy => by have:=hQ0_ge2 y hy;omega) decQ
   (by rw [one_mul,hQ0_len];exact Nat.min_le_right _ _) with ⟨Q1,hle_Q1,hge1_Q1,hsub_Q1,hlen_Q1⟩
 have hQ1_le : Q1.sum≤ Q0.sum:=_r hle_Q1;set decC:=rem1 - decQ
 rcases _bM 2 C1 (fun x hx => (hev_C1 x hx).2) decC (by rw [hlen_C1,hC0_len];omega) with
   ⟨C2,hle_C2,hge2_C2,hsub_C2,hlen_C2⟩
 have hC2_le_C0 : List.Forall₂ (· ≤ ·) C2 C0:=_aw hle_C2 hle_C1;have hC2_le : C2.sum≤ C1.sum:=_r hle_C2
 have hC2_Q1_sum : C2.sum+Q1.sum=2 * b2:=by omega

 have hbuild : ∀ (Cf Qf Co Qo : List ℕ),
     List.Forall₂ (· ≤ ·) Cf Co→ List.Forall₂ (· ≤ ·) Qf Qo →
     (Co ++ Qo).Perm Lc →
     Cf.length=p→ Qf.length=nq →
     (∀ x ∈ Cf,2≤ x)→ (∃ x ∈ Cf,3≤ x)→ (∀ x ∈ Qf,1≤ x) →
     1≤ (Qf.filter (fun x => decide (Odd x))).length →
     (Cf.filter (fun x => decide (Odd x))).length≤ (Qf.filter (fun x => decide (Odd x))).length →
     Cf.sum+Qf.sum=2 * b2 →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=b∧fullCycleType z=c ∧
       x * y * z=1∧Transitive x y z:=by
   intro Cf Qf Co Qo hleC hleQ hperm hlenC hlenQ hC2 hC3 hQ1 hQo1 hCoQ hsum_f;have hCo_ge:=_r hleC;have hQo_ge:=_r hleQ
   have htot_o : Co.sum+Qo.sum=d:=by rw [← sum_append,hperm.sum_eq,hLc_sum]
   have hbase:=_a1 (p:=p) (q:=q - b1) (s:=s) (by omega) hlenC hC2 hC3 hQ1
     hQo1 hCoQ (by omega) (by omega)
   have h1:=hbase.toLeaves.inc_C_q hleC rfl;have h2:=h1.inc_Q hleQ rfl
   have hq_eq : q - b1+(Co.sum - Cf.sum)+(Qo.sum - Qf.sum)=q:=by omega
   have hr_eq : 0+(Co.sum - Cf.sum)+(Qo.sum - Qf.sum)=b1:=by omega
   rw [hq_eq,hr_eq] at h2
   have hcoe : ((Co ++ [] ++ Qo : List ℕ) : Multiset ℕ)=c:=by
     rw [← hLc_coe,append_nil];exact coe_eq_coe.mpr hperm
   exact hfinish (by omega) Co [] Qo hcoe h2

 have hC0Q0_perm : (C0 ++ Q0).Perm Lc:=perm_append_comm.trans (by rw [take_append_drop])
 by_cases hdecC : decC=0
 · have hC2_eq : C2=C1:=_J hle_C2 (by omega)
   have hC2_ev : ∀ x ∈ C2,Even x∧2≤ x:=fun x hx => hev_C1 x (hC2_eq ▸ hx)
   have hC2_odd0 : (C2.filter (fun x => decide (Odd x))).length=0:=by
     rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hC2_ev x hx).1]
   by_cases hQ1_odd : 1≤ (Q1.filter (fun x => decide (Odd x))).length
   · by_cases hC2_ge3 : ∃ x ∈ C2,3≤ x
     · exact hbuild C2 Q1 C0 Q0 hC2_le_C0 hle_Q1 hC0Q0_perm (by omega) (by omega)
         (fun x hx => (hC2_ev x hx).2) hC2_ge3 hge1_Q1 hQ1_odd (by omega) hC2_Q1_sum
     ·
       push Not at hC2_ge3
       have hC2_sum2p : C2.sum=2 * p:=by
         have h1 : ∀ x ∈ C2,x=2:=fun x hx => by have:=(hC2_ev x hx).2;have:=hC2_ge3 x hx;omega
         have h2 : C2=List.replicate C2.length 2:=List.eq_replicate_iff.mpr ⟨rfl,h1⟩;have h3:=congrArg List.sum h2;simp [hlen_C2,hlen_C1,hC0_len] at h3;omega
       have hQ1_ge3 : ∃ i : Fin Q1.length,3≤ Q1[i.val]:=by
         by_contra hall;push Not at hall
         have hle2 : ∀ y ∈ Q1,y≤ 2:=fun y hy => by
           rcases getElem_of_mem hy with ⟨i,hi,rfl⟩;have hlt : Q1[i] < 3:=hall ⟨i,hi⟩;omega
         have hsum_le : Q1.sum≤ 2 * Q1.length:=by
           have:=_ag (L:=Q1) (a:=2) hle2;omega
         omega
       rcases hQ1_ge3 with ⟨⟨qi,hqi⟩,hQqi_ge3⟩
       rcases exists_cons_of_ne_nil (by intro h0;rw [h0] at hlen_C2;simp at hlen_C2;omega : C2≠ []) with ⟨c_hd,c_tl,hC2_cons⟩
       rcases exists_cons_of_ne_nil (by intro h0;rw [h0] at hC0_len;simp at hC0_len;omega : C0≠ []) with ⟨c0_hd,c0_tl,hC0_cons⟩
       have hle_cons : c_hd≤ c0_hd∧List.Forall₂ (· ≤ ·) c_tl c0_tl:=by
         rw [hC2_cons,hC0_cons] at hC2_le_C0;exact List.forall₂_cons.mp hC2_le_C0

       set q_v:=Q1[qi]'hqi
       set q0_v:=Q0[qi]'(by omega)
       have hq_le_q0 : q_v≤ q0_v:=_bb hle_Q1 hqi (by omega)
       set Q1_rest:=Q1.eraseIdx qi;set Q0_rest:=Q0.eraseIdx qi;have hQ1_perm : Q1.Perm (q_v :: Q1_rest):=(_aQ hqi).symm
       have hQ0_perm : Q0.Perm (q0_v :: Q0_rest):=(_aQ (by omega)).symm
       have hle_Qrest : List.Forall₂ (· ≤ ·) Q1_rest Q0_rest:=_c5 hle_Q1 qi;set Cf:=q_v :: c_tl;set Qf:=c_hd :: Q1_rest;set Co:=q0_v :: c0_tl;set Qo:=c0_hd :: Q0_rest
       have hQ1_odd_even : Even (Q1.filter (fun x => decide (Odd x))).length:=by
         have hmod1 : (Q1.sum) % 2=((Q1 : Multiset ℕ).filter Odd).card % 2:=by
           simpa [sum_coe] using _aa (Q1 : Multiset ℕ)
         have hcard_f : (Q1.filter (fun x => decide (Odd x))).length=((Q1 : Multiset ℕ).filter Odd).card:=by
           have : (Q1.filter (fun x => decide (Odd x)) : Multiset ℕ)=(Q1 : Multiset ℕ).filter Odd:=by
             simp [Multiset.filter_coe]
           rw [← coe_card,this]
         exact Nat.even_iff.mpr (by omega)
       have hQ1_odd_ge2 : 2≤ (Q1.filter (fun x => decide (Odd x))).length:=by
         rcases hQ1_odd_even with ⟨k,hk⟩;omega
       have hCf_odd_le : (Cf.filter (fun x => decide (Odd x))).length≤ 1:=by
         have hc_hd_ev : Even c_hd:=(hC2_ev c_hd (by rw [hC2_cons];exact List.mem_cons_self)).1
         have htl_0 : (c_tl.filter (fun x => decide (Odd x))).length=0:=by
           rw [hC2_cons,List.filter_cons,decide_eq_false (Nat.not_odd_iff_even.mpr hc_hd_ev)] at hC2_odd0;simpa using hC2_odd0
         simp only [Cf,List.filter_cons]
         by_cases hqv : Odd q_v <;> simp [hqv,htl_0]
       have hQf_odd_ge1 : 1≤ (Qf.filter (fun x => decide (Odd x))).length:=by
         have h1:=(hQ1_perm.filter (fun x => decide (Odd x))).length_eq
         have hrest_ge1 : 1≤ (Q1_rest.filter (fun x => decide (Odd x))).length:=by
           rw [List.filter_cons] at h1
           by_cases hqv : Odd q_v <;> simp [hqv] at h1 <;> omega
         have hc_hd_ev : Even c_hd:=(hC2_ev c_hd (by rw [hC2_cons];exact List.mem_cons_self)).1
         simp only [Qf,List.filter_cons,decide_eq_false (Nat.not_odd_iff_even.mpr hc_hd_ev)];exact hrest_ge1
       have hperm_sw : (Co ++ Qo).Perm Lc:=by
         have h1 : (Co ++ Qo).Perm (C0 ++ Q0):=by
           rw [hC0_cons]
           have hsw : ((q0_v :: c0_tl) ++ (c0_hd :: Q0_rest)).Perm ((c0_hd :: c0_tl) ++ (q0_v :: Q0_rest)):=by
             rw [cons_append,cons_append];have hm1:=perm_middle (a:=c0_hd) (l₁ := c0_tl) (l₂ := Q0_rest);have hm2:=perm_middle (a:=q0_v) (l₁ := c0_tl) (l₂ := Q0_rest);exact (List.Perm.cons q0_v hm1).trans ((List.Perm.swap c0_hd q0_v _).trans (List.Perm.cons c0_hd hm2.symm))
           exact hsw.trans (List.Perm.append_left _ hQ0_perm.symm)
         exact h1.trans hC0Q0_perm
       have hsum_sw : Cf.sum+Qf.sum=2 * b2:=by
         have h1:=hQ1_perm.sum_eq;have h2:=congrArg List.sum hC2_cons;simp [Cf,Qf] at h1 h2 ⊢;omega
       exact hbuild Cf Qf Co Qo (List.Forall₂.cons hq_le_q0 hle_cons.2) (List.Forall₂.cons hle_cons.1 hle_Qrest)
         hperm_sw (by have:=congrArg List.length hC2_cons;simp [Cf] at this ⊢;omega)
         (by have:=hQ1_perm.length_eq;simp [Qf] at this ⊢;omega)
         (fun x hx => by
           rcases List.mem_cons.mp hx with rfl | hx'
           · omega
           · exact (hC2_ev x (hC2_cons ▸ List.mem_cons_of_mem _ hx')).2)
         ⟨q_v,List.mem_cons_self,hQqi_ge3⟩
         (fun x hx => by
           rcases List.mem_cons.mp hx with rfl | hx'
           · have:=(hC2_ev x (by rw [hC2_cons];exact List.mem_cons_self)).2;omega
           · exact hge1_Q1 x (hQ1_perm.symm.subset (List.mem_cons_of_mem _ hx')))
         hQf_odd_ge1 (by omega) hsum_sw
   ·
     have hQ1_ev : ∀ y ∈ Q1,Even y∧2≤ y:=fun y hy => by
       have hno : ¬ Odd y:=fun ho => by
         have hmem : y ∈ Q1.filter (fun x => decide (Odd x)):=List.mem_filter.mpr ⟨hy,by simp [ho]⟩
         have:=List.length_pos_of_mem hmem;omega
       have hev:=Nat.not_odd_iff_even.mp hno;have h1:=hge1_Q1 y hy
       rcases hev with ⟨k,rfl⟩;exact ⟨⟨k,rfl⟩,by omega⟩
     by_cases hocC_pos : 1≤ ocC
     ·
       rcases _aj hle_C1 (show C0.sum - C1.sum=1+(ocC - 1) by omega) with
         ⟨C_up,hle_1u,hle_u0,hsub_1u,hsub_u0⟩
       rcases exists_cons_of_ne_nil (by intro h0;rw [h0] at hlen_Q1;simp at hlen_Q1;omega : Q1≠ []) with ⟨q_hd,q_tl,hQ1_cons⟩
       rcases exists_cons_of_ne_nil (by intro h0;rw [h0] at hQ0_len;simp at hQ0_len;omega : Q0≠ []) with ⟨q0_hd,q0_tl,hQ0_cons⟩
       have hq_le:=List.forall₂_cons.mp (hQ1_cons ▸ hQ0_cons ▸ hle_Q1);have hqhd_ev:=hQ1_ev q_hd (hQ1_cons ▸ List.mem_cons_self);set Qf:=(q_hd - 1) :: q_tl
       have hCup_sum : C_up.sum=C1.sum+1:=by have:=_r hle_1u;omega
       have hCup_len : C_up.length=p:=by rw [← hle_1u.length_eq,hlen_C1,hC0_len]
       have hCup_ge2 : ∀ x ∈ C_up,2≤ x:=fun x hx => by
         rcases getElem_of_mem hx with ⟨i,hi,rfl⟩
         have h1:=_bb hle_1u (by omega) hi
         have:=(hev_C1 C1[i] (getElem_mem _)).2;omega
       have hCup_odd1 : (C_up.filter (fun x => decide (Odd x))).length=1:=by
         rcases _ak hle_1u (by omega) with ⟨C1',rest,w,hle1',hsum1',hp1',hp_up⟩
         have hC1'_eq : C1=C1':=_J hle1' (by omega)
         rw [(hp_up.filter _).length_eq,List.filter_cons]
         have hrest_ev : ∀ z ∈ rest,Even z:=fun z hz =>
           (hev_C1 z (hp1'.symm.subset (List.mem_cons_of_mem _ hz) |> fun h => hC1'_eq ▸ h)).1
         have hw_ev : Even w:=(hev_C1 w (hC1'_eq ▸ hp1'.symm.subset (List.mem_cons_self))).1
         have hw1_odd : Odd (w+1):=by rcases hw_ev with ⟨k,rfl⟩;exact ⟨k,by omega⟩
         have hrest_0 : (rest.filter (fun x => decide (Odd x))).length=0:=by
           rw [length_eq_zero_iff,filter_eq_nil_iff];intro z hz;simp [Nat.not_odd_iff_even.mpr (hrest_ev z hz)]
         simp [hw1_odd,hrest_0]
       have hCup_ge3 : ∃ x ∈ C_up,3≤ x:=by
         rcases exists_mem_of_ne_nil _ (by intro h0;rw [h0] at hCup_odd1;simp at hCup_odd1 : C_up.filter (fun x => decide (Odd x))≠ []) with ⟨x,hx⟩
         have hxC:=(List.mem_filter.mp hx).1
         have hxo : Odd x:=by have:=(List.mem_filter.mp hx).2;simpa using this
         have hx2:=hCup_ge2 x hxC
         exact ⟨x,hxC,by rcases hxo with ⟨k,rfl⟩;omega⟩
       have hQf_odd1 : 1≤ (Qf.filter (fun x => decide (Odd x))).length:=by
         simp only [Qf,List.filter_cons]
         have ho : Odd (q_hd - 1):=by rcases hqhd_ev.1 with ⟨k,hk⟩;exact ⟨k - 1,by omega⟩
         simp [ho]
       exact hbuild C_up Qf C0 Q0 hle_u0
         (hQ0_cons ▸ List.Forall₂.cons (by omega) hq_le.2) hC0Q0_perm hCup_len
         (by have:=congrArg List.length hQ1_cons;simp [Qf] at this ⊢;omega)
         hCup_ge2 hCup_ge3
         (fun x hx => by
           rcases List.mem_cons.mp hx with rfl | hx'
           · omega
           · exact hge1_Q1 x (hQ1_cons ▸ List.mem_cons_of_mem _ hx'))
         hQf_odd1 (by omega)
         (by have:=congrArg List.sum hQ1_cons;simp [Qf] at this ⊢;omega)
     ·

       have hdecQ_eq : decQ=b1:=by omega
       rcases _aj hle_Q1 (show Q0.sum - Q1.sum=1+(b1 - 1) by omega) with
         ⟨Q_up,hle_1u,hle_u0,hsub_1u,hsub_u0⟩
       have hC0_ge4 : ∃ x ∈ C1,4≤ x:=by

         have hQ0_gt2 : ∃ y ∈ Q0,3≤ y:=by
           by_contra hall;push Not at hall
           have hle2 : ∀ y ∈ Q0,y≤ 2:=fun y hy => by have:=hall y hy;omega
           have hs:=_ag (L:=Q0) (a:=2) hle2;rw [hQ0_len] at hs;have hs1:=_q (L:=Q1) (a:=2) (fun y hy => (hQ1_ev y hy).2);rw [hlen_Q1,hQ0_len] at hs1;omega
         rcases hQ0_gt2 with ⟨y0,hy0,hy0_3⟩
         rcases exists_cons_of_ne_nil (by intro h0;rw [h0] at hC0_len;simp at hC0_len;omega : C0≠ []) with ⟨c0_h,c0_t,hC0_eq⟩
         have hC1_eq_C0 : C1=C0:=_J hle_C1 (by omega)
         have hc0h_ge : y0≤ c0_h:=by
           rcases getElem_of_mem hy0 with ⟨i,hi,rfl⟩
           have hle:=pairwise_iff_getElem.mp hLc_sort i nq (by omega) (by omega) (by omega)
           have h1 : Q0[i]=Lc[i]'(by omega):=getElem_take
           have h2 : c0_h=Lc[nq]'(by omega):=by
             have h0 : C0[0]'(by omega)=Lc[nq]'(by omega):=getElem_drop
             simpa [hC0_eq] using h0
           rw [h1,h2];exact hle
         have hc0h_ev : Even c0_h:=(hev_C1 c0_h (hC1_eq_C0 ▸ hC0_eq ▸ List.mem_cons_self)).1
         exact ⟨c0_h,hC1_eq_C0 ▸ hC0_eq ▸ List.mem_cons_self,by rcases hc0h_ev with ⟨k,rfl⟩;omega⟩
       rcases hC0_ge4 with ⟨c_big,hcb_mem,hcb4⟩
       have hC1_eq_C0 : C1=C0:=_J hle_C1 (by omega)
       rcases List.append_of_mem hcb_mem with ⟨l1,l2,hC1_sp⟩;set C_dn:=l1 ++ (c_big - 1) :: l2
       have hCdn_le : List.Forall₂ (· ≤ ·) C_dn C0:=by
         rw [← hC1_eq_C0,hC1_sp]
         exact _av (_a6 _)
           (List.Forall₂.cons (by omega) (_a6 _))
       have hQup_odd1 : (Q_up.filter (fun x => decide (Odd x))).length=1:=by
         rcases _ak hle_1u (by omega) with ⟨Q1',rest,w,hle1',hsum1',hp1',hp_up⟩
         have hQ1'_eq : Q1=Q1':=_J hle1' (by omega)
         rw [(hp_up.filter _).length_eq,List.filter_cons]
         have hrest_ev : ∀ z ∈ rest,Even z:=fun z hz =>
           (hQ1_ev z (hQ1'_eq ▸ hp1'.symm.subset (List.mem_cons_of_mem _ hz))).1
         have hw_ev : Even w:=(hQ1_ev w (hQ1'_eq ▸ hp1'.symm.subset (List.mem_cons_self))).1
         have hw1_odd : Odd (w+1):=by rcases hw_ev with ⟨k,rfl⟩;exact ⟨k,by omega⟩
         have hrest_0 : (rest.filter (fun x => decide (Odd x))).length=0:=by
           rw [length_eq_zero_iff,filter_eq_nil_iff];intro z hz;simp [Nat.not_odd_iff_even.mpr (hrest_ev z hz)]
         simp [hw1_odd,hrest_0]
       have hCdn_odd1 : (C_dn.filter (fun x => decide (Odd x))).length=1:=by
         have h1_0 : (l1.filter (fun x => decide (Odd x))).length=0:=by
           rw [length_eq_zero_iff,filter_eq_nil_iff];intro z hz;simp [Nat.not_odd_iff_even.mpr (hev_C1 z (hC1_sp ▸ mem_append_left _ hz)).1]
         have h2_0 : (l2.filter (fun x => decide (Odd x))).length=0:=by
           rw [length_eq_zero_iff,filter_eq_nil_iff];intro z hz;simp [Nat.not_odd_iff_even.mpr (hev_C1 z (hC1_sp ▸ mem_append_right _ (List.mem_cons_of_mem _ hz))).1]
         have hcb_ev : Even c_big:=(hev_C1 c_big hcb_mem).1
         have hcb1_odd : Odd (c_big - 1):=by rcases hcb_ev with ⟨k,hk⟩;exact ⟨k - 1,by omega⟩
         simp [C_dn,filter_append,h1_0,h2_0,hcb1_odd]
       have hQup_sum : Q_up.sum=Q1.sum+1:=by have:=_r hle_1u;omega
       have hCdn_sum : C_dn.sum+1=C1.sum:=by
         have:=congrArg List.sum hC1_sp;simp [C_dn] at this ⊢;omega
       exact hbuild C_dn Q_up C0 Q0 hCdn_le hle_u0 hC0Q0_perm
         (by have:=congrArg List.length hC1_sp;simp [C_dn] at this ⊢;omega)
         (by rw [← hle_1u.length_eq,hlen_Q1,hQ0_len])
         (fun x hx => by
           rcases mem_append.mp hx with h1 | h2
           · exact (hev_C1 x (hC1_sp ▸ mem_append_left _ h1)).2
           · rcases List.mem_cons.mp h2 with rfl | h3
             · omega
             · exact (hev_C1 x (hC1_sp ▸ mem_append_right _ (List.mem_cons_of_mem _ h3))).2)
         ⟨c_big - 1,mem_append_right _ (List.mem_cons_self),by omega⟩
         (fun x hx => by
           rcases getElem_of_mem hx with ⟨i,hi,rfl⟩;have hlen_u : Q1.length=Q_up.length:=hle_1u.length_eq
           have h1:=_bb hle_1u (by omega) hi
           have:=hge1_Q1 (Q1[i]'(by omega)) (getElem_mem _);omega)
         (by omega) (by omega) (by omega)
 ·
   have hQ1_sum_nq : Q1.sum=nq:=by omega
   have hQ1_all1 : ∀ x ∈ Q1,x=1:=by
     intro x hx;have hx1:=hge1_Q1 x hx;rcases List.append_of_mem hx with ⟨l1,l2,hEq⟩;have h1:=_q (L:=l1) (a:=1) (fun z hz => hge1_Q1 z (hEq ▸ mem_append_left _ hz));have h2:=_q (L:=l2) (a:=1) (fun z hz => hge1_Q1 z (hEq ▸ mem_append_right _ (List.mem_cons_of_mem _ hz)));have hlen:=congrArg List.length hEq;have hsum:=congrArg List.sum hEq;simp at h1 h2 hlen hsum;omega
   have hQ1_odd_nq : (Q1.filter (fun x => decide (Odd x))).length=nq:=by
     rw [filter_eq_self.mpr (fun x hx => by rw [hQ1_all1 x hx];decide),hlen_Q1,hQ0_len]
   by_cases hpar : decC % 2=0
   · rcases _b6 C1 hev_C1 decC (Nat.even_iff.mpr hpar) (by rw [hlen_C1,hC0_len];omega) with
       ⟨C_ev,hle_ev,hev_ev,hsub_ev,hlen_ev⟩
     have hCev_sum : C_ev.sum=2 * b2 - nq:=by have:=_r hle_ev;omega
     have hCev_odd0 : (C_ev.filter (fun x => decide (Odd x))).length=0:=by
       rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hev_ev x hx).1]
     have hCev_ge3 : ∃ x ∈ C_ev,3≤ x:=by
       by_contra hall;push Not at hall
       have hle2 : ∀ x ∈ C_ev,x≤ 2:=fun x hx => by have:=hall x hx;omega
       have hs:=_ag (L:=C_ev) (a:=2) hle2;rw [hlen_ev,hlen_C1,hC0_len] at hs;clear * - hs hCev_sum hb2_eq hs2 hcp;omega
     exact hbuild C_ev Q1 C0 Q0 (_aw hle_ev hle_C1) hle_Q1 hC0Q0_perm
       (by omega) (by omega) (fun x hx => (hev_ev x hx).2) hCev_ge3 hge1_Q1 (by omega) (by omega) (by omega)
   · rcases _b6 C1 hev_C1 (decC - 1) (Nat.even_iff.mpr (by omega)) (by rw [hlen_C1,hC0_len];omega) with
       ⟨C_ev,hle_ev,hev_ev,hsub_ev,hlen_ev⟩
     have hCev_sum : C_ev.sum=2 * b2 - nq+1:=by have:=_r hle_ev;omega
     have hCev_ge4 : ∃ x ∈ C_ev,4≤ x:=by
       by_contra hall;push Not at hall
       have hle2 : ∀ x ∈ C_ev,x≤ 2:=fun x hx => by
         have h4:=hall x hx;rcases (hev_ev x hx).1 with ⟨k,rfl⟩;omega
       have hs:=_ag (L:=C_ev) (a:=2) hle2;rw [hlen_ev,hlen_C1,hC0_len] at hs;clear * - hs hCev_sum hb2_eq hs2 hcp;omega
     rcases hCev_ge4 with ⟨x_b,hxb_mem,hxb4⟩;rcases List.append_of_mem hxb_mem with ⟨l1,l2,hCev_sp⟩;set C_fin:=l1 ++ (x_b - 1) :: l2
     have hCfin_le : List.Forall₂ (· ≤ ·) C_fin C_ev:=by
       rw [hCev_sp]
       exact _av (_a6 _)
         (List.Forall₂.cons (by omega) (_a6 _))
     have hCfin_odd1 : (C_fin.filter (fun x => decide (Odd x))).length=1:=by
       have h1_0 : (l1.filter (fun x => decide (Odd x))).length=0:=by
         rw [length_eq_zero_iff,filter_eq_nil_iff];intro z hz;simp [Nat.not_odd_iff_even.mpr (hev_ev z (hCev_sp ▸ mem_append_left _ hz)).1]
       have h2_0 : (l2.filter (fun x => decide (Odd x))).length=0:=by
         rw [length_eq_zero_iff,filter_eq_nil_iff];intro z hz;simp [Nat.not_odd_iff_even.mpr (hev_ev z (hCev_sp ▸ mem_append_right _ (List.mem_cons_of_mem _ hz))).1]
       have hxb_odd : Odd (x_b - 1):=by rcases (hev_ev x_b hxb_mem).1 with ⟨k,hk⟩;exact ⟨k - 1,by omega⟩
       simp [C_fin,filter_append,h1_0,h2_0,hxb_odd]
     have hCfin_sum : C_fin.sum+1=C_ev.sum:=by
       have:=congrArg List.sum hCev_sp;simp [C_fin] at this ⊢;omega
     exact hbuild C_fin Q1 C0 Q0 (_aw hCfin_le (_aw hle_ev hle_C1)) hle_Q1 hC0Q0_perm
       (by have:=congrArg List.length hCev_sp;simp [C_fin] at this ⊢;clear * - this hlen_ev hlen_C1 hC0_len;omega)
       (by clear * - hlen_Q1 hQ0_len;omega)
       (fun x hx => by
         rcases mem_append.mp hx with h1 | h2
         · exact (hev_ev x (hCev_sp ▸ mem_append_left _ h1)).2
         · rcases List.mem_cons.mp h2 with rfl | h3
           · omega
           · exact (hev_ev x (hCev_sp ▸ mem_append_right _ (List.mem_cons_of_mem _ h3))).2)
       ⟨x_b - 1,mem_append_right _ (List.mem_cons_self),by omega⟩
       hge1_Q1
       (by clear * - hQ1_odd_nq hcp;omega)
       (by clear * - hCfin_odd1 hQ1_odd_nq hcp;omega)
       (by clear * - hCfin_sum hCev_sum hQ1_sum_nq hcp hb2_eq;omega)

private lemma _cm {d p q s b1 b2 : ℕ} {b c : Multiset ℕ} {Lc : List ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s) (hd_eq : p+q+s=d)
   (hb1 : 2≤ b1) (hb2_eq : b2=c.card+s)
   (hLc_coe : (Lc : Multiset ℕ)=c) (hLc_len : Lc.length=c.card)
   (hLc_sum : Lc.sum=d) (hLc_ge2 : ∀ y ∈ Lc,2≤ y) (hLc_sort : Lc.Pairwise (· ≤ ·))
   (hbc_sum : (b1+b2)+c.card=p+q) (_hb_sum_eq : b1+2 * b2=d)
   (hfinish : ∀ {d' : ℕ},d'=d→ ∀ (C P Q : List ℕ),
     ((C ++ P ++ Q : List ℕ) : Multiset ℕ)=c→ _w d' p q s b1 C P Q →
     ∃ x y z : Perm (Fin d),fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=b∧fullCycleType z=c∧x * y * z=1∧Transitive x y z)
   (hoc_mod : (Lc.filter (fun y => decide (Odd y))).length % 2=b1 % 2)
   (hoc_le : ¬ (Lc.filter (fun y => decide (Odd y))).length≤ b1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 set oc:=(Lc.filter (fun y => decide (Odd y))).length;set O_all:=Lc.filter (fun y => decide (Odd y));set E_all:=Lc.filter (fun y => decide (Even y));have hOE_perm : Lc.Perm (O_all ++ E_all):=_aC Lc;have hO_sort : O_all.Pairwise (· ≤ ·):=hLc_sort.filter _
 have hO_odd : ∀ x ∈ O_all,Odd x:=fun x hx => by have:=(List.mem_filter.mp hx).2;simpa using this
 have hO_ge3 : ∀ x ∈ O_all,3≤ x:=fun x hx => by
   have h2:=hLc_ge2 x (List.mem_of_mem_filter hx);rcases hO_odd x hx with ⟨k,rfl⟩;omega
 have hE_ev : ∀ x ∈ E_all,Even x∧2≤ x:=fun x hx =>
   ⟨by have:=(List.mem_filter.mp hx).2;simpa using this,hLc_ge2 x (List.mem_of_mem_filter hx)⟩
 set k_rem:=oc - b1;set O_rem:=O_all.take k_rem;set O_dec_orig:=O_all.drop k_rem;set O_dec:=O_dec_orig.map (fun x => x - 1);set E_orig:=E_all ++ O_dec_orig;set E_dec:=E_all ++ O_dec;have hOall_len : O_all.length=oc:=rfl
 have hOrem_len : O_rem.length=k_rem:=by simp [O_rem,k_rem,hOall_len]
 have hOdec_len : O_dec_orig.length=b1:=by simp [O_dec_orig,k_rem,hOall_len];omega
 have hOrem_even : Even O_rem.length:=Nat.even_iff.mpr (by omega)
 have hOrem_pos : 2≤ O_rem.length:=by rcases hOrem_even with ⟨k,hk⟩;omega
 have hOrem_odd : ∀ x ∈ O_rem,Odd x:=fun x hx => hO_odd x (mem_of_mem_take hx);have hOrem_ge3 : ∀ x ∈ O_rem,3≤ x:=fun x hx => hO_ge3 x (mem_of_mem_take hx);have hOrem_sort : O_rem.Pairwise (· ≤ ·):=hO_sort.take
 have hEdec_ev : ∀ x ∈ E_dec,Even x∧2≤ x:=fun x hx => by
   rcases mem_append.mp hx with h | h
   · exact hE_ev x h
   · rcases List.mem_map.mp h with ⟨y,hy,rfl⟩;have hyo:=hO_odd y (mem_of_mem_drop hy);have hy3:=hO_ge3 y (mem_of_mem_drop hy)
     rcases hyo with ⟨k,rfl⟩;exact ⟨⟨k,by omega⟩,by omega⟩
 have hOdec_le : List.Forall₂ (· ≤ ·) O_dec O_dec_orig:=_bA O_dec_orig
 have hE_le : List.Forall₂ (· ≤ ·) E_dec E_orig :=
   _av (_a6 _) hOdec_le
 have hOdec_sum : O_dec.sum+b1=O_dec_orig.sum:=by
   have h1 : ∀ L : List ℕ,(∀ x ∈ L,1≤ x)→ (L.map (fun x => x - 1)).sum+L.length=L.sum:=by
     intro L hL;induction L with
     | nil => simp
     | cons a t ih =>
       have ha:=hL a (List.mem_cons_self);have ht:=ih (fun x hx => hL x (List.mem_cons_of_mem _ hx));simp;omega
   have:=h1 O_dec_orig (fun x hx => by have:=hO_ge3 x (mem_of_mem_drop hx);omega)
   rw [hOdec_len] at this;exact this
 have hE_sub : E_orig.sum - E_dec.sum=b1:=by simp [E_orig,E_dec];omega
 have hOrem_Eorig_perm : (O_rem ++ E_orig).Perm Lc:=by
   have h1 : (O_rem ++ E_orig).Perm (O_all ++ E_all):=by
     simp only [E_orig]
     have ha : (O_rem ++ (E_all ++ O_dec_orig)).Perm ((O_rem ++ O_dec_orig) ++ E_all) :=
       (List.Perm.append_left O_rem perm_append_comm).trans (by rw [append_assoc])
     rw [show O_rem ++ O_dec_orig=O_all from take_append_drop k_rem O_all] at ha;exact ha
   exact h1.trans hOE_perm.symm
 have hcard_dec : 2 * (O_rem.length+E_dec.length)+s=p+q - b1:=by
   have h1:=hOrem_Eorig_perm.length_eq;simp [E_orig,E_dec,O_dec] at h1 ⊢;omega
 have hsum_dec : O_rem.sum+E_dec.sum=p+q - b1+s:=by
   have h1:=hOrem_Eorig_perm.sum_eq;simp [E_orig,E_dec] at h1 ⊢;omega
 set m:=O_rem.length / 2
 have hOrem_2m : O_rem.length=2 * m:=by rcases hOrem_even with ⟨k,hk⟩;omega
 set O_small:=O_rem.take m;set O_big:=O_rem.drop m
 have hOb_len : O_big.length=m:=by simp [O_big,hOrem_2m];omega
 have hOs_len : O_small.length=m:=by simp [O_small,hOrem_2m];omega
 have hCbase_le : List.Forall₂ (· ≤ ·) (O_big ++ E_dec) (O_big ++ E_orig) :=
   _av (_a6 _) hE_le
 by_cases hp_le : p≤ m+E_dec.length
 ·
   set pool_d:=O_big ++ E_dec;set pool_o:=O_big ++ E_orig;set Cf:=pool_d.take p;set Qf:=O_small ++ pool_d.drop p;set Co:=pool_o.take p;set Qo:=O_small ++ pool_o.drop p;have hleC : List.Forall₂ (· ≤ ·) Cf Co:=_cl hCbase_le p
   have hleQ : List.Forall₂ (· ≤ ·) Qf Qo :=
     _av (_a6 _) (_ck hCbase_le p)
   have hOb_ne : O_big≠ []:=by intro h0;rw [h0] at hOb_len;simp at hOb_len;omega
   rcases exists_cons_of_ne_nil hOb_ne with ⟨x0,tl0,hOb_eq⟩
   have hx0_C : x0 ∈ Cf:=by
     have hp_eq : pool_d=x0 :: (tl0 ++ E_dec):=by simp [pool_d,hOb_eq]
     rw [show Cf=pool_d.take p from rfl,hp_eq,show p=(p - 1)+1 by omega,List.take_succ_cons]
     exact List.mem_cons_self
   have hCodd_le : (Cf.filter (fun x => decide (Odd x))).length≤ m:=by
     have h1 : (Cf.filter (fun x => decide (Odd x))).length≤ (pool_d.filter (fun x => decide (Odd x))).length:=by
       have hp : Cf ++ pool_d.drop p=pool_d:=take_append_drop p pool_d;have hlen:=congrArg (fun l => (l.filter (fun x => decide (Odd x))).length) hp;rw [filter_append,length_append] at hlen;omega
     have h2 : (pool_d.filter (fun x => decide (Odd x))).length=m:=by
       rw [show pool_d=O_big ++ E_dec from rfl,filter_append,length_append]
       have ha : (O_big.filter (fun x => decide (Odd x))).length=m:=by
         rw [filter_eq_self.mpr (fun x hx => by simp [hOrem_odd x (mem_of_mem_drop hx)]),hOb_len]
       have hb' : (E_dec.filter (fun x => decide (Odd x))).length=0:=by
         rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hEdec_ev x hx).1]
       omega
     omega
   have hQodd_ge : m≤ (Qf.filter (fun x => decide (Odd x))).length:=by
     rw [show Qf=O_small ++ pool_d.drop p from rfl,filter_append,length_append]
     have ha : (O_small.filter (fun x => decide (Odd x))).length=m:=by
       rw [filter_eq_self.mpr (fun x hx => by simp [hOrem_odd x (mem_of_mem_take hx)]),hOs_len]
     omega
   have hCoQo_perm : (Co ++ Qo).Perm Lc:=by
     have h1 : (Co ++ Qo).Perm (O_small ++ (Co ++ pool_o.drop p)):=by
       simp only [Qo,← append_assoc]
       exact (List.Perm.append_right (pool_o.drop p) perm_append_comm).trans (by rw [append_assoc])
     rw [show Co ++ pool_o.drop p=pool_o from take_append_drop p pool_o] at h1
     have h2 : (O_small ++ pool_o).Perm (O_rem ++ E_orig):=by
       simp only [pool_o,← append_assoc]
       exact List.Perm.append_right E_orig (by rw [take_append_drop])
     exact h1.trans (h2.trans hOrem_Eorig_perm)
   have hCfQf_perm : (Cf ++ Qf).Perm (O_rem ++ E_dec):=by
     have h1 : (Cf ++ Qf).Perm (O_small ++ (Cf ++ pool_d.drop p)):=by
       simp only [Qf,← append_assoc]
       exact (List.Perm.append_right (pool_d.drop p) perm_append_comm).trans (by rw [append_assoc])
     rw [show Cf ++ pool_d.drop p=pool_d from take_append_drop p pool_d] at h1
     exact h1.trans (by
       simp only [pool_d,← append_assoc]
       exact List.Perm.append_right E_dec (by rw [take_append_drop]))
   have hx0_Ob : x0 ∈ O_big:=by rw [hOb_eq];exact List.mem_cons_self
   have hbase:=_a1 (p:=p) (q:=q - b1) (s:=s) (C:=Cf) (Q:=Qf) (by omega)
     (by simp [Cf,pool_d,hOb_len];omega)
     (fun x hx => by
       rcases mem_append.mp (mem_of_mem_take hx) with h | h
       · have:=hOrem_ge3 x (mem_of_mem_drop h);omega
       · exact (hEdec_ev x h).2)
     ⟨x0,hx0_C,hOrem_ge3 x0 (mem_of_mem_drop hx0_Ob)⟩
     (fun x hx => by
       rcases mem_append.mp hx with h | h
       · have:=hOrem_ge3 x (mem_of_mem_take h);omega
       · rcases mem_append.mp (mem_of_mem_drop h) with h1 | h1
         · have:=hOrem_ge3 x (mem_of_mem_drop h1);omega
         · have:=(hEdec_ev x h1).2;omega)
     (by omega) (by omega)
     (by have:=hCfQf_perm.length_eq;simp at this;omega)
     (by have:=hCfQf_perm.sum_eq;simp at this;omega)
   have h1:=hbase.toLeaves.inc_C_q hleC rfl;have h2:=h1.inc_Q hleQ rfl;have hCo_ge:=_r hleC;have hQo_ge:=_r hleQ
   have hsum_co : Co.sum+Qo.sum=d:=by rw [← sum_append,hCoQo_perm.sum_eq,hLc_sum]
   have hsum_cf : Cf.sum+Qf.sum=p+q - b1+s:=by rw [← sum_append,hCfQf_perm.sum_eq];simp [hsum_dec]
   have hq_eq : q - b1+(Co.sum - Cf.sum)+(Qo.sum - Qf.sum)=q:=by omega
   have hr_eq : 0+(Co.sum - Cf.sum)+(Qo.sum - Qf.sum)=b1:=by omega
   rw [hq_eq,hr_eq] at h2
   exact hfinish (by omega) Co [] Qo (by rw [← hLc_coe,append_nil];exact coe_eq_coe.mpr hCoQo_perm) h2
 ·
   by_cases hp_close : p≤ m+E_dec.length+b1
   · set dp:=p - (m+E_dec.length);set dq:=b1 - dp;set C_base:=O_big ++ E_dec
     have hOb_ne : O_big≠ []:=by intro h0;rw [h0] at hOb_len;simp at hOb_len;omega
     rcases exists_cons_of_ne_nil hOb_ne with ⟨x0,_,hOb_eq⟩
     have hCodd : (C_base.filter (fun x => decide (Odd x))).length=m:=by
       rw [filter_append,length_append]
       have ha : (O_big.filter (fun x => decide (Odd x))).length=m:=by
         rw [filter_eq_self.mpr (fun x hx => by simp [hOrem_odd x (mem_of_mem_drop hx)]),hOb_len]
       have hb' : (E_dec.filter (fun x => decide (Odd x))).length=0:=by
         rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hEdec_ev x hx).1]
       omega
     have hQodd : (O_small.filter (fun x => decide (Odd x))).length=m:=by
       rw [filter_eq_self.mpr (fun x hx => by simp [hOrem_odd x (mem_of_mem_take hx)]),hOs_len]
     have hx0_Ob : x0 ∈ O_big:=by rw [hOb_eq];exact List.mem_cons_self
     have hdim_eq : (p - dp)+(q - dq)+s=p+q - b1+s:=by
       clear * - hp_le hp_close hcard_dec hOrem_2m hp4 hpq hs2 hb1;omega
     have hbase : _g ((p - dp)+(q - dq)+s) (p - dp) (q - dq) s C_base [] O_small :=
       _a1 (C:=C_base) (Q:=O_small)
         (by clear * - hp_le hp_close hp4 hOrem_pos hOrem_2m;omega)
         (by simp [C_base,hOb_len];clear * - hp_le hp_close;omega)
         (fun x hx => by
           rcases mem_append.mp hx with h | h
           · have:=hOrem_ge3 x (mem_of_mem_drop h);omega
           · exact (hEdec_ev x h).2)
         ⟨x0,mem_append_left E_dec hx0_Ob,hOrem_ge3 x0 (mem_of_mem_drop hx0_Ob)⟩
         (fun x hx => by have:=hOrem_ge3 x (mem_of_mem_take hx);omega)
         (by clear * - hQodd hOrem_pos hOrem_2m;omega)
         (by clear * - hCodd hQodd;omega)
         (by simp [C_base,hOb_len,hOs_len];clear * - hcard_dec hOrem_2m hp_le hp_close hpq hb1;omega)
         (by
           have hsp:=congrArg List.sum (take_append_drop m O_rem);simp only [sum_append] at hsp;change O_small.sum+O_big.sum=O_rem.sum at hsp;simp only [C_base,sum_append]
           clear * - hsp hsum_dec hdim_eq;omega)
     have hsum_diff : (O_big ++ E_orig).sum - C_base.sum=dp+dq:=by
       have hEle:=_r hE_le;simp only [C_base,sum_append];clear * - hEle hE_sub hp_le hp_close;omega
     rcases _aj hCbase_le hsum_diff with ⟨M,hle_CM,hle_MO,hsub_CM,hsub_MO⟩;have h1:=hbase.toLeaves.inc_C_p dp hle_CM hsub_CM;have h2:=h1.inc_C_q hle_MO hsub_MO
     have hp_eq : p - dp+dp=p:=by clear * - hp_le hp_close;omega
     have hq_eq : q - dq+dq=q:=by clear * - hp_le hp_close hcard_dec hOrem_2m hbc_sum hpq hb1;omega
     have hr_eq : 0+dp+dq=b1:=by clear * - hp_le hp_close;omega
     rw [hp_eq,hq_eq,hr_eq] at h2
     have hperm_fin : (O_big ++ E_orig ++ O_small).Perm Lc:=by
       have h1' : (O_big ++ E_orig ++ O_small).Perm (O_big ++ O_small ++ E_orig):=by
         have h : (O_big ++ (E_orig ++ O_small)).Perm (O_big ++ (O_small ++ E_orig)) :=
           List.Perm.append_left O_big perm_append_comm
         simpa only [append_assoc] using h
       have h2' : (O_big ++ O_small).Perm O_rem :=
         perm_append_comm.trans (by rw [take_append_drop])
       exact h1'.trans ((List.Perm.append_right E_orig h2').trans hOrem_Eorig_perm)
     exact hfinish (by clear * - hdim_eq hd_eq hcard_dec hOrem_2m hbc_sum hp_le hp_close hpq hb1;omega)
       (O_big ++ E_orig) [] O_small
       (by rw [← hLc_coe,append_nil];exact coe_eq_coe.mpr hperm_fin) h2
   ·
     have hE_b1_ge : ∀ x ∈ O_small,b1 * (x - 3)≤ E_dec.sum - 2 * E_dec.length:=by
       intro x hx;rcases getElem_of_mem hx with ⟨i,hi,hx_eq⟩
       have hOdec_ge : ∀ y ∈ O_dec,x - 1≤ y:=by
         intro y hy;rcases List.mem_map.mp hy with ⟨z,hz,rfl⟩;rcases getElem_of_mem hz with ⟨j,hj,rfl⟩
         have hle:=pairwise_iff_getElem.mp hO_sort i (k_rem+j) (by omega) (by omega) (by omega)
         have h1 : O_small[i]=O_all[i]'(by omega):=by
           simp only [O_small,O_rem,getElem_take]
         have h2 : O_dec_orig[j]=O_all[k_rem+j]'(by omega):=getElem_drop
         rw [← hx_eq,h1,h2];omega
       have hsum_Odec : b1 * (x - 1)≤ O_dec.sum:=by
         have:=_q (L:=O_dec) (a:=x - 1) hOdec_ge
         rw [show O_dec.length=b1 by simp [O_dec,hOdec_len]] at this;exact this
       have hsum_Eall : 2 * E_all.length≤ E_all.sum:=by
         have:=_q (L:=E_all) (a:=2) (fun y hy => (hE_ev y hy).2);omega
       have hsub_mul : b1 * (x - 3)+2 * b1=b1 * (x - 1):=by
         have hx3 : 3≤ x:=hOrem_ge3 x (mem_of_mem_take hx)
         calc b1 * (x - 3)+2 * b1=b1 * (x - 3)+b1 * 2:=by ring
           _=b1 * ((x - 3)+2):=(Nat.mul_add b1 (x - 3) 2).symm
           _=b1 * (x - 1):=by congr 1;omega
       have hOdec_len' : O_dec.length=b1:=by simp [O_dec,hOdec_len]
       simp only [E_dec,sum_append,length_append,hOdec_len'];clear * - hsum_Odec hsum_Eall hsub_mul;omega
     rcases _bZ hb1 hs2 hpq hOrem_odd hOrem_ge3 hOrem_sort hOrem_even hOrem_pos
       hEdec_ev hE_le hE_sub hE_b1_ge (by clear * - hp_close hOrem_2m;omega) hcard_dec hsum_dec with
       ⟨P_b,Q_b,dp,hdp_le,hPQ_perm,hle_Cb,hsub_Cb,hC2_b⟩
     set dq:=b1 - dp
     have hdiff_b : (O_big ++ E_orig).sum - (O_big ++ E_dec).sum=dp+dq:=by
       change (O_big ++ E_orig).sum - (O_big ++ E_dec).sum=b1 at hsub_Cb;clear * - hsub_Cb hdp_le;omega
     rcases _aj hle_Cb hdiff_b with
       ⟨M,hle_CM,hle_MO,hsub_CM,hsub_MO⟩
     have h1:=hC2_b.toLeaves.inc_C_p dp hle_CM hsub_CM;have h2:=h1.inc_C_q hle_MO hsub_MO
     have hp_eq : p - dp+dp=p:=by clear * - hdp_le hp_close;omega
     have hq_eq : q - dq+dq=q:=by clear * - hdp_le hp_close hpq hbc_sum;omega
     have hr_eq : 0+dp+dq=b1:=by clear * - hdp_le;omega
     rw [hp_eq,hq_eq,hr_eq] at h2
     have hperm_fin : ((O_big ++ E_orig) ++ P_b ++ Q_b).Perm Lc:=by
       have h1' : ((O_big ++ E_orig) ++ P_b ++ Q_b).Perm (O_big ++ (P_b ++ Q_b) ++ E_orig):=by
         have h : (O_big ++ (E_orig ++ (P_b ++ Q_b))).Perm (O_big ++ ((P_b ++ Q_b) ++ E_orig)) :=
           List.Perm.append_left O_big perm_append_comm
         simpa only [append_assoc] using h
       have h2' : (O_big ++ (P_b ++ Q_b)).Perm O_rem :=
         (List.Perm.append_left O_big hPQ_perm).trans (perm_append_comm.trans (by rw [take_append_drop]))
       exact h1'.trans ((List.Perm.append_right E_orig h2').trans hOrem_Eorig_perm)
     exact hfinish (by clear * - hd_eq hdp_le hp_close hpq hbc_sum;omega) (O_big ++ E_orig) P_b Q_b
       (by rw [← hLc_coe];exact coe_eq_coe.mpr hperm_fin) h2

private lemma _bo {d p q s : ℕ} {b c : Multiset ℕ}
   (hb : Branch d b) (hc : Branch d c)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hd_eq : p+q+s=d) (hbc_sum : b.card+c.card=p+q)
   (hb1 : 2≤ b.count 1) (hble2 : ∀ x ∈ b,x≤ 2) (h1nc : 1 ∉ c) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have ⟨hb_card_eq,hb_sum_eq⟩:=_bN hb.1 hble2;rw [hb.2.1] at hb_sum_eq;set b1:=b.count 1;set b2:=b.count 2
 have hb2_eq : b2=c.card+s:=by omega
 have hb_rep : b=Multiset.replicate b2 2+Multiset.replicate b1 1:=by
   ext m
   by_cases hm1 : m=1
   · subst hm1;simp [b1,b2,Multiset.count_replicate]
   · by_cases hm2 : m=2
     · subst hm2;simp [b1,b2,Multiset.count_replicate]
     · have hmnb : m ∉ b:=fun hmb => by have:=hb.1 m hmb;have:=hble2 m hmb;omega
       simp [Multiset.count_eq_zero.mpr hmnb,Multiset.count_replicate,Ne.symm hm1,Ne.symm hm2]
 set Lc:=c.sort (· ≤ ·);have hLc_coe : (Lc : Multiset ℕ)=c:=Multiset.sort_eq c (· ≤ ·)
 have hLc_len : Lc.length=c.card:=by rw [← coe_card,hLc_coe]
 have hLc_sum : Lc.sum=d:=by rw [← sum_coe,hLc_coe,hc.2.1]
 have hLc_ge2 : ∀ y ∈ Lc,2≤ y:=fun y hy => by
   have hyc : y ∈ c:=hLc_coe ▸ Multiset.mem_coe.mpr hy;have:=hc.1 y hyc;have h1 : y≠ 1:=fun h => h1nc (h ▸ hyc);omega
 have hLc_sort : Lc.Pairwise (· ≤ ·):=Multiset.pairwise_sort c (· ≤ ·)
 have hfinish : ∀ {d' : ℕ} (hd' : d'=d) (C P Q : List ℕ),
     ((C ++ P ++ Q : List ℕ) : Multiset ℕ)=c →
     _w d' p q s b1 C P Q →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=b∧fullCycleType z=c ∧
       x * y * z=1∧Transitive x y z:=by
   intro d' hd' C P Q hcpq hL
   have hz_eq : Multiset.replicate ((d' - b1) / 2) 2+Multiset.replicate b1 1=b:=by
     rw [hb_rep,show (d' - b1) / 2=b2 by omega]
   exact _aM (_U hd' (hL.toRealizable hcpq hz_eq))
 set oc:=(Lc.filter (fun y => decide (Odd y))).length
 have hoc_mod : oc % 2=b1 % 2:=by
   have hm:=_aa c
   have hfilt : (Lc.filter (fun y => decide (Odd y)) : Multiset ℕ)=c.filter Odd:=by
     rw [← hLc_coe];simp [Multiset.filter_coe]
   have hcard_oc : oc=(c.filter Odd).card:=by dsimp only [oc];rw [← coe_card,hfilt]
   rw [hc.2.1] at hm;omega
 by_cases hoc_le : oc≤ b1
 · by_cases hcp : c.card≤ p
   ·
     rcases _bL Lc hLc_ge2 with ⟨Lc1,hle1,hev1,hsub1,hlen1⟩;have hLc1_le : Lc1.sum≤ d:=hLc_sum ▸ _r hle1
     rcases _b6 Lc1 hev1 (b1 - oc) (Nat.even_iff.mpr (by omega)) (by omega) with
       ⟨C_ev,hle2,hev2,hsub2,hlen2⟩
     have hC_ev_le_Lc : List.Forall₂ (· ≤ ·) C_ev Lc:=_aw hle2 hle1
     have hC_ev_sum : C_ev.sum=2 * b2:=by
       have:=_r hle2;omega
     set dp:=p - min p (c.card+s);set dq:=b1 - dp
     have hdp_le : dp≤ b1:=by omega
     set p1:=p - dp;set q1:=q - dq
     have hfeC : (C_ev.filter (fun x => decide (Odd x))).length=0:=by
       rw [length_eq_zero_iff,filter_eq_nil_iff];intro x hx;simp [Nat.not_odd_iff_even.mpr (hev2 x hx).1]
     have hC_ne : C_ev≠ []:=by
       intro h0;rw [h0] at hlen2;simp at hlen2
       have : 1≤ c.card:=by
         rcases exists_mem_of_ne_zero (by intro h;rw [h] at hc;have:=hc.2.1;simp at this;omega : c≠ 0) with ⟨y,hy⟩
         exact Multiset.card_pos.mpr (_bx hy)
       omega
     have hbase : _g (p1+q1+s) p1 q1 s C_ev [] [] :=
       _aH (lp:=p1 - c.card) (lq:=q1 - c.card) (dpP:=0) (dpQ:=0)
         hC_ne (fun x hx => (hev2 x hx).2)
         (fun _ h => absurd h (List.not_mem_nil)) (fun _ h => absurd h (List.not_mem_nil))
         (by omega) (by simp [hlen2,hlen1,hLc_len];omega) (by simp [hlen2,hlen1,hLc_len];omega)
         (fun _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) (fun h => absurd rfl h)
         (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
         (by simp [hfeC]) (by simp [hC_ev_sum];omega)
     rcases _aj hC_ev_le_Lc (show Lc.sum - C_ev.sum=dp+dq by omega) with
       ⟨M,hle_CM,hle_ML,hsub_CM,hsub_ML⟩
     have h1:=hbase.toLeaves.inc_C_p dp hle_CM hsub_CM;have h2:=h1.inc_C_q hle_ML hsub_ML
     have hp_eq : p1+dp=p:=by omega
     have hq_eq : q1+dq=q:=by omega
     have hr_eq : 0+dp+dq=b1:=by omega
     rw [hp_eq,hq_eq,hr_eq] at h2
     exact hfinish (by omega) Lc [] [] (by simpa using hLc_coe) h2
   · exact _cn hp4 hpq hs2 hd_eq hb1 hb2_eq hLc_coe hLc_len hLc_sum hLc_ge2 hLc_sort
       (by omega) (by omega) hfinish hoc_le hcp
 · exact _cm hp4 hpq hs2 hd_eq hb1 hb2_eq hLc_coe hLc_len hLc_sum hLc_ge2 hLc_sort
     (by omega) (by omega) hfinish hoc_mod hoc_le

private lemma _bF {m : Multiset ℕ}
   (hpos : ∀ x ∈ m,0 < x) (hle3 : ∀ x ∈ m,x≤ 3) :
   m=Multiset.replicate (m.count 1) 1+Multiset.replicate (m.count 2) 2 +
     Multiset.replicate (m.count 3) 3:=by
 ext x
 simp only [count_add,Multiset.count_replicate]
 by_cases h1 : x=1
 · subst h1;simp
 · by_cases h2 : x=2
   · subst h2;simp
   · by_cases h3 : x=3
     · subst h3;simp
     · simp only [Ne.symm h1,Ne.symm h2,Ne.symm h3,↓reduceIte,add_zero];rw [Multiset.count_eq_zero];intro hmem;have:=hpos x hmem;have:=hle3 x hmem;omega

private lemma _bO {m : Multiset ℕ}
   (hge2 : ∀ x ∈ m,2≤ x) (hle3 : ∀ x ∈ m,x≤ 3) :
   m=Multiset.replicate (m.count 2) 2+Multiset.replicate (m.count 3) 3:=by
 ext x
 simp only [count_add,Multiset.count_replicate]
 by_cases h2 : x=2
 · subst h2;simp
 · by_cases h3 : x=3
   · subst h3;simp
   · simp only [Ne.symm h2,Ne.symm h3,↓reduceIte,add_zero];rw [Multiset.count_eq_zero];intro hmem;have:=hge2 x hmem;have:=hle3 x hmem;omega

private lemma _b3 (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
   (hlo : lo≤ hi) (hhi : P hi) :
   ∃ k,lo≤ k∧k≤ hi∧P k∧(lo < k→ ¬ P (k - 1)):=by
 induction hi with
 | zero => exact ⟨0,by omega,le_rfl,hhi,by omega⟩
 | succ m ih =>
   by_cases hlt : lo≤ m
   · by_cases hm : P m
     · rcases ih hlt hm with ⟨k,h1,h2,h3,h4⟩
       exact ⟨k,h1,by omega,h3,h4⟩
     · exact ⟨m+1,by omega,le_rfl,hhi,fun _ => by simpa using hm⟩
   · exact ⟨m+1,by omega,le_rfl,hhi,by omega⟩

private lemma _bI {b1' s t : ℕ} (hb1 : 1≤ b1') (hs : 2≤ s)
   (ht2 : 2≤ t) (ht_le : 2 * t≤ 2 * b1'+3 * s - 1) (hnot : ¬ (b1'=1∧t % 3=1)) :
   ∃ a1 a3,a1≤ b1'∧a3≤ s∧2 * a1+3 * a3=t:=by
 by_cases hb1_1 : b1'=1
 · by_cases hm0 : t % 3=0
   · exact ⟨0,t / 3,by omega,by omega,by omega⟩
   · exact ⟨1,(t - 2) / 3,by omega,by omega,by omega⟩
 · by_cases hsmall : t≤ 2 * b1'
   · by_cases hev : t % 2=0
     · exact ⟨t / 2,0,by omega,by omega,by omega⟩
     · exact ⟨(t - 3) / 2,1,by omega,by omega,by omega⟩
   · set u:=t - 2 * b1'
     by_cases hm0 : u % 3=0
     · exact ⟨b1',u / 3,le_rfl,by omega,by omega⟩
     · by_cases hm1 : u % 3=1
       · exact ⟨b1' - 1,(u+2) / 3,by omega,by omega,by omega⟩
       · exact ⟨b1' - 2,(u+4) / 3,by omega,by omega,by omega⟩

private lemma _c1 {d p q s : ℕ} {b c : Multiset ℕ}
   (hb : Branch d b) (hc : Branch d c)
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hd_eq : p+q+s=d) (hbc_sum : b.card+c.card=p+q)
   (hb1 : 2≤ b.count 1) (_hb3 : 1≤ b.count 3) (hble3 : ∀ x ∈ b,x≤ 3)
   (h1nc : 1 ∉ c) (hcle3 : ∀ y ∈ c,y≤ 3) (hc3_eq : c.count 3=1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 have hb_cs:=_a7 hb.1 hble3
 have hc_ge2 : ∀ y ∈ c,2≤ y:=fun y hy => by
   have h1:=hc.1 y hy;have hne : y≠ 1:=fun h => h1nc (h ▸ hy);omega
 have hc_cs:=_a7 hc.1 hcle3;have hc1_0 : c.count 1=0:=Multiset.count_eq_zero.mpr h1nc;set b1:=b.count 1;set b2:=b.count 2;set b3:=b.count 3;set c2:=c.count 2
 have hb_eq : b=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 :=
   _bF hb.1 hble3
 have hc_eq : c=3::ₘMultiset.replicate c2 2:=by
   have h1:=_bO hc_ge2 hcle3;rw [hc3_eq,replicate_one,add_comm,singleton_add] at h1;exact h1
 have hd_c : d=2 * c2+3:=by rw [← hc.2.1];omega
 have hd_b : b1+2 * b2+3 * b3=d:=by rw [← hb.2.1];exact hb_cs.2.symm
 have hnb : b1+b2+b3=b.card:=hb_cs.1.symm
 have hnc : c2+1=c.card:=by omega
 set b1':=b1 - 1
 have hb3_eq : b3=b1'+2 * s:=by omega
 set m:=b1'+s
 have hm3 : 3≤ m:=by omega
 have hb3_split : b3=m+s:=by omega
 set p1:=p - 1
 have hp1_3 : 3≤ p1:=by omega
 have hd1_eq : p1+q+s=d - 1:=by omega
 have hcard1 : 2 * (b1'+b2+b3)+s=p1+q:=by omega
 have hsum1 : b1'+2 * b2+3 * b3=p1+q+s:=by omega
 have hfinish : ∀ (C P Q : List ℕ),C≠ [] →
     ((C ++ P ++ Q : List ℕ) : Multiset ℕ) =
       Multiset.replicate b1' 1+Multiset.replicate b2 2+Multiset.replicate b3 3 →
     _g (p1+q+s) p1 q s C P Q →
     ∃ x y z : Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=b∧fullCycleType z=c ∧
       x * y * z=1∧Transitive x y z:=by
   intro C P Q hCne hperm hC2
   have h1:=hC2.add_white_leaf_p hCne (by omega)
   rw [show p1+1=p by omega,hperm,
     show (p1+q+s) / 2 - 1=c2 by omega] at h1
   have hy_eq : 1::ₘ(Multiset.replicate b1' 1+Multiset.replicate b2 2+Multiset.replicate b3 3)=b:=by
     rw [hb_eq,show b1=b1'+1 by omega,Multiset.replicate_succ]
     simp only [← singleton_add];abel
   rw [hy_eq,← hc_eq] at h1
   exact _U (by omega) h1
 set r:=m+b2
 by_cases hp1_le : p1≤ r
 · set C_pool:=List.replicate m 3 ++ List.replicate b2 2;set O_sm:=List.replicate b1' 1 ++ List.replicate s 3;set C:=C_pool.take p1;set Q:=O_sm ++ C_pool.drop p1
   have hClen : C.length=p1:=by simp [C,C_pool];omega
   have hC2_el : ∀ x ∈ C,2≤ x:=fun x hx => by
     rcases mem_append.mp (mem_of_mem_take hx) with h | h
     · rw [List.mem_replicate.mp h |>.2];omega
     · rw [List.mem_replicate.mp h |>.2]
   have h3_in_C : 3 ∈ C:=by
     have hm_eq : m=(m - 1)+1:=by omega
     have hp1_eq : p1=(p1 - 1)+1:=by omega
     simp only [C,C_pool];rw [hm_eq,List.replicate_succ,cons_append,hp1_eq,List.take_succ_cons];exact List.mem_cons_self
   have hQ1_el : ∀ x ∈ Q,1≤ x:=fun x hx => by
     rcases mem_append.mp hx with h | h
     · rcases mem_append.mp h with h1 | h1
       · rw [List.mem_replicate.mp h1 |>.2]
       · rw [List.mem_replicate.mp h1 |>.2];omega
     · rcases mem_append.mp (mem_of_mem_drop h) with h1 | h1
       · rw [List.mem_replicate.mp h1 |>.2];omega
       · rw [List.mem_replicate.mp h1 |>.2];omega
   have hQodd_ge : m≤ (Q.filter (fun x => decide (Odd x))).length:=by
     simp only [Q,O_sm,filter_append,length_append,List.filter_replicate]
     have h3 : decide (Odd (3 : ℕ))=true:=by decide
     simp [h3,m]
   have hCodd_le : (C.filter (fun x => decide (Odd x))).length≤ m:=by
     have hsub:=congrArg (fun l => (l.filter (fun x => decide (Odd x))).length)
       (take_append_drop p1 C_pool)
     rw [filter_append,length_append] at hsub
     have hpool : (C_pool.filter (fun x => decide (Odd x))).length=m:=by
       simp only [C_pool,filter_append,length_append,List.filter_replicate]
       have h3 : decide (Odd (3 : ℕ))=true:=by decide
       have h2 : decide (Odd (2 : ℕ))=false:=by decide
       simp [h3,h2]
     change (C.filter (fun x => decide (Odd x))).length +
       ((C_pool.drop p1).filter (fun x => decide (Odd x))).length =
       (C_pool.filter (fun x => decide (Odd x))).length at hsub
     omega
   have hCQ_perm : (C ++ Q).Perm (O_sm ++ C_pool):=by
     simp only [Q]
     have h1 : (C ++ (O_sm ++ C_pool.drop p1)).Perm (O_sm ++ (C ++ C_pool.drop p1)):=by
       rw [← append_assoc]
       exact (List.Perm.append_right (C_pool.drop p1) perm_append_comm).trans
         (by rw [append_assoc])
     rw [show C ++ C_pool.drop p1=C_pool from take_append_drop p1 C_pool] at h1;exact h1
   have hCQ_mset : ((C ++ [] ++ Q : List ℕ) : Multiset ℕ) =
       Multiset.replicate b1' 1+Multiset.replicate b2 2+Multiset.replicate b3 3:=by
     rw [append_nil,coe_eq_coe.mpr hCQ_perm];simp only [O_sm,C_pool,← coe_add,Multiset.coe_replicate];rw [hb3_split];simp only [Multiset.replicate_add];abel
   have hCQ_len : C.length+Q.length=b1'+b2+b3:=by
     have:=hCQ_perm.length_eq;simp [O_sm,C_pool] at this;omega
   have hCQ_sum : C.sum+Q.sum=p1+q+s:=by
     have:=hCQ_perm.sum_eq;simp [O_sm,C_pool] at this;omega
   exact hfinish C [] Q (by intro h0;rw [h0] at hClen;simp at hClen;omega) hCQ_mset
     (_a1 (by omega) hClen hC2_el ⟨3,h3_in_C,le_rfl⟩ hQ1_el
       (by omega) (by omega) (by omega) hCQ_sum)
 ·
   set t:=p1 - r
   have ht1 : 1≤ t:=by omega
   have ht_ub : 2 * t≤ 2 * b1'+3 * s - 1:=by omega
   by_cases hshift : t=1∨(b1'=1∧t % 3=1)
   · set a3:=t / 3
     have ha3_eq : 3 * a3+1=t:=by rcases hshift with ht_1 | ⟨_,hm⟩ <;> omega
     have ha3_le : a3≤ s:=by rcases hshift with ht_1 | ⟨_,_⟩ <;> omega
     set C:=List.replicate (m - 1) 3 ++ List.replicate b2 2;set P:=List.replicate 1 1 ++ List.replicate a3 3;set Q:=List.replicate (b1' - 1) 1 ++ List.replicate (s+1 - a3) 3
     have hCne : C≠ []:=by intro h0;have:=congrArg List.length h0;simp [C] at this;omega
     have hC2_el : ∀ x ∈ C,2≤ x:=fun x hx => by
       rcases mem_append.mp hx with h | h
       · rw [List.mem_replicate.mp h |>.2];omega
       · rw [List.mem_replicate.mp h |>.2]
     have hP1 : ∀ x ∈ P,1≤ x:=fun x hx => by
       rcases mem_append.mp hx with h | h
       · rw [List.mem_replicate.mp h |>.2]
       · rw [List.mem_replicate.mp h |>.2];omega
     have hQ1 : ∀ x ∈ Q,1≤ x:=fun x hx => by
       rcases mem_append.mp hx with h | h
       · rw [List.mem_replicate.mp h |>.2]
       · rw [List.mem_replicate.mp h |>.2];omega
     have hQlen3 : 3≤ Q.length:=by
       simp only [Q,length_append,length_replicate];rcases hshift with ht_1 | ⟨_,_⟩ <;> omega
     have hfeP : (P.filter (fun x => decide (Even x))).length=0:=by
       have h3 : decide (Even (3 : ℕ))=false:=by decide
       simp [P,h3]
     have hfeQ : (Q.filter (fun x => decide (Even x))).length=0:=by
       have h3 : decide (Even (3 : ℕ))=false:=by decide
       simp [Q,filter_append,h3]
     have hCodd : (C.filter (fun x => decide (Odd x))).length=m - 1:=by
       have h2 : decide (Odd (2 : ℕ))=false:=by decide
       have h3 : decide (Odd (3 : ℕ))=true:=by decide
       simp [C,filter_append,h2,h3]
     have hCPQ_mset : ((C ++ P ++ Q : List ℕ) : Multiset ℕ) =
         Multiset.replicate b1' 1+Multiset.replicate b2 2+Multiset.replicate b3 3:=by
       simp only [C,P,Q,← coe_add,Multiset.coe_replicate]
       have hb1_sp : b1'=1+(b1' - 1):=by omega
       have hb3_sp : b3=(m - 1)+(a3+(s+1 - a3)):=by omega
       conv_rhs => rw [hb1_sp,hb3_sp]
       simp only [Multiset.replicate_add];abel
     exact hfinish C P Q hCne hCPQ_mset
       (_aH (lp:=a3) (lq:=s - a3) (dpP:=0) (dpQ:=2) hCne hC2_el hP1 hQ1
         (by clear * - ha3_le;omega)
         (by simp only [C,P,length_append,length_replicate];clear * - ha3_eq hp1_le hm3;omega)
         (by simp only [C,Q,length_append,length_replicate];clear * - ha3_eq ha3_le hcard1 hb3_eq hp1_le hm3 hb1;omega)
         (fun _ => rfl) (fun _ => by simp only [P,length_append,length_replicate];omega)
         (fun h => by rw [h] at hQlen3;simp at hQlen3) (fun _ => by clear * - hQlen3;omega)
         (by clear * - hfeP;omega)
         (by simp only [P,sum_append,List.sum_replicate,length_append,length_replicate,smul_eq_mul];omega)
         (by refine ⟨a3,?_⟩;simp only [P,sum_append,List.sum_replicate,length_append,length_replicate,smul_eq_mul];omega)
         (by simp only [P,sum_append,List.sum_replicate,length_append,length_replicate,smul_eq_mul];omega)
         (by clear * - hfeQ;omega)
         (by simp only [Q,sum_append,List.sum_replicate,length_append,length_replicate,smul_eq_mul];clear * - ha3_le;omega)
         (by refine ⟨s - a3,?_⟩;simp only [Q,sum_append,List.sum_replicate,length_append,length_replicate,smul_eq_mul];clear * - ha3_le;omega)
         (by simp only [Q,sum_append,List.sum_replicate,length_append,length_replicate,smul_eq_mul];clear * - ha3_le;omega)
         (by rw [hCodd];simp only [P,Q,length_append,length_replicate];clear * - ha3_le hm3 hb1;omega)
         (by simp only [C,P,Q,sum_append,List.sum_replicate,smul_eq_mul];clear * - ha3_le hsum1 hb3_eq hm3 hb1;omega))
   · rcases _bI (by clear * - hb1;omega) hs2 (by clear * - ht1 hshift;omega) ht_ub (by tauto) with
       ⟨a1,a3,ha1,ha3,heq_t⟩
     set C:=List.replicate m 3 ++ List.replicate b2 2;set P:=List.replicate a1 1 ++ List.replicate a3 3;set Q:=List.replicate (b1' - a1) 1 ++ List.replicate (s - a3) 3
     have hCne : C≠ []:=by intro h0;have:=congrArg List.length h0;simp [C] at this;clear * - this hm3;omega
     have hC2_el : ∀ x ∈ C,2≤ x:=fun x hx => by
       rcases mem_append.mp hx with h | h
       · rw [List.mem_replicate.mp h |>.2];omega
       · rw [List.mem_replicate.mp h |>.2]
     have hP1 : ∀ x ∈ P,1≤ x:=fun x hx => by
       rcases mem_append.mp hx with h | h
       · rw [List.mem_replicate.mp h |>.2]
       · rw [List.mem_replicate.mp h |>.2];omega
     have hQ1 : ∀ x ∈ Q,1≤ x:=fun x hx => by
       rcases mem_append.mp hx with h | h
       · rw [List.mem_replicate.mp h |>.2]
       · rw [List.mem_replicate.mp h |>.2];omega
     have hP_odd_all : ∀ x ∈ P,Odd x:=fun x hx => by
       rcases mem_append.mp hx with h | h
       · rw [List.mem_replicate.mp h |>.2];decide
       · rw [List.mem_replicate.mp h |>.2];decide
     have hQ_odd_all : ∀ x ∈ Q,Odd x:=fun x hx => by
       rcases mem_append.mp hx with h | h
       · rw [List.mem_replicate.mp h |>.2];decide
       · rw [List.mem_replicate.mp h |>.2];decide
     have hP_wt : (P.map (fun x => (x - 1) / 2)).sum+C.length+2 * P.length≤ p1:=by
       simp only [P,C,map_append,List.map_replicate,sum_append,List.sum_replicate,
         length_append,length_replicate,smul_eq_mul]
       clear * - heq_t hp1_le;omega
     have hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum+C.length+2 * Q.length≤ q:=by
       simp only [Q,C,map_append,List.map_replicate,sum_append,List.sum_replicate,
         length_append,length_replicate,smul_eq_mul]
       clear * - ha1 ha3 heq_t hcard1 hb3_eq hp1_le;omega
     have hC_odd : (C.filter (fun x => decide (Odd x))).length ≤
         (P.filter (fun x => decide (Odd x))).length +
         (Q.filter (fun x => decide (Odd x))).length:=by
       have h2 : decide (Odd (2 : ℕ))=false:=by decide
       have h3 : decide (Odd (3 : ℕ))=true:=by decide
       simp [C,P,Q,h2,h3];clear * - ha1 ha3;omega
     have hCPQ_mset : ((C ++ P ++ Q : List ℕ) : Multiset ℕ) =
         Multiset.replicate b1' 1+Multiset.replicate b2 2+Multiset.replicate b3 3:=by
       simp only [C,P,Q,← coe_add,Multiset.coe_replicate]
       have hb1_sp : b1'=a1+(b1' - a1):=by clear * - ha1;omega
       have hb3_sp : b3=m+(a3+(s - a3)):=by clear * - ha3 hb3_split;omega
       conv_rhs => rw [hb1_sp,hb3_sp]
       simp only [Multiset.replicate_add];abel
     have hlen_cpq : 2 * (C.length+P.length+Q.length)+s=p1+q:=by
       simp only [C,P,Q,length_append,length_replicate];clear * - ha1 ha3 hcard1 hb3_eq;omega
     have hsum_cpq : C.sum+P.sum+Q.sum=p1+q+s:=by
       simp only [C,P,Q,sum_append,List.sum_replicate,smul_eq_mul];clear * - ha1 ha3 hsum1 hb3_eq;omega
     exact hfinish C P Q hCne hCPQ_mset
       (_aK hCne hC2_el hP1 hQ1
         (fun hne => by rcases exists_mem_of_ne_nil _ hne with ⟨x,hx⟩;exact ⟨x,hx,hP_odd_all x hx⟩)
         (fun hne => by rcases exists_mem_of_ne_nil _ hne with ⟨x,hx⟩;exact ⟨x,hx,hQ_odd_all x hx⟩)
         hP_wt hQ_wt hC_odd hlen_cpq hsum_cpq)

private lemma _co :
   _bf 12 5 5 2 (3::ₘ3::ₘ3::ₘ1::ₘ1::ₘ{1}) (3::ₘ3::ₘ3::ₘ{3}) :=
 _cb (d:=12) (p:=5) (q:=5) (s:=2) (by decide) (by decide) (by decide)
   [[2,11,10],[3,8,6],[4,7,9]]
   [[0,5,6],[1,10,11],[2,3,4],[7,8,9]]
   [[0,6,7,3,5],[1,11,4,8,2]]
   ![0,1,11,8,7,5,3,9,6,4,2,10]
   ![5,10,3,4,2,6,0,8,9,7,11,1]
   ![6,11,1,5,8,0,7,3,2,9,10,4]
   ![[],[true,false,true,true,false,true,true],[true,true,false,true,true],
     [false,true,true],[true,false,true,true],[true],[true,true],
     [false,true,false,true,true],[false,false,true,true],
     [true,false,false,true,true],[false,false,true,true,false,true,true],
     [false,true,true,false,true,true]]
   (3::ₘ3::ₘ3::ₘ1::ₘ1::ₘ{1}) (3::ₘ3::ₘ3::ₘ{3})
   (by decide) (by decide) (by decide)
   (by intro v;fin_cases v <;> decide)
   (by intro v;fin_cases v <;> decide)
   (by intro v;fin_cases v <;> decide)
   (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma _cj :
   _bf 12 5 7 0 (3::ₘ3::ₘ1::ₘ1::ₘ1::ₘ1::ₘ1::ₘ{1}) (3::ₘ3::ₘ3::ₘ{3}) :=
 _cb (d:=12) (p:=5) (q:=7) (s:=0) (by decide) (by decide) (by decide)
   [[3,11,6],[4,8,10]]
   [[0,7,8],[1,2,3],[4,5,6],[9,10,11]]
   [[0,8,6,10,7],[1,3,5,4,9,11,2]]
   ![0,1,2,11,8,5,3,7,10,9,4,6]
   ![7,2,3,1,5,6,4,8,0,10,11,9]
   ![8,3,1,5,9,4,10,0,6,11,7,2]
   ![[],[true,false,false,true,false,true,true],
     [true,true,false,false,true,false,true,true],
     [false,false,true,false,true,true],[false,false,true,true],
     [true,false,false,true,true],[false,true,false,true,true],[true],[true,true],
     [true,true,false,true,true],[false,true,true],[true,false,true,true]]
   (3::ₘ3::ₘ1::ₘ1::ₘ1::ₘ1::ₘ1::ₘ{1}) (3::ₘ3::ₘ3::ₘ{3})
   (by decide) (by decide) (by decide)
   (by intro v;fin_cases v <;> decide)
   (by intro v;fin_cases v <;> decide)
   (by intro v;fin_cases v <;> decide)
   (by decide) (by decide) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma _aW {c1 t : ℕ} (hc1 : 1≤ c1) (ht : 2 * t≤ c1) :
   _F (3 * c1)
     (2::ₘ(Multiset.replicate (c1 - t - 1) 3+Multiset.replicate (3 * t+1) 1))
     (Multiset.replicate c1 3):=by
 set B:=2::ₘ(Multiset.replicate (c1 - t - 1) 3+Multiset.replicate (3 * t+1) 1);set C:=Multiset.replicate c1 3
 have h1_mem : 1 ∈ B+C:=by
   apply mem_add.mpr;left
   exact Multiset.mem_cons_of_mem (mem_add.mpr (Or.inr
     (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩)))
 have hgcd : (B+C).gcd=1:=_O h1_mem
 apply _S (B.card+C.card) rfl (cons_ne_zero)
   (by intro h0;have:=congrArg Multiset.card h0;simp [C] at this;omega)
 · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx'
   · omega
   · rcases mem_add.mp hx' with h | h
     · rw [(Multiset.mem_replicate.mp h).2];omega
     · rw [(Multiset.mem_replicate.mp h).2];omega
 · intro y hy;rw [(Multiset.mem_replicate.mp hy).2];omega
 · simp only [B,Multiset.sum_cons,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
 · simp only [C,Multiset.sum_replicate,smul_eq_mul];omega
 · rw [hgcd,one_mul];simp only [B,C,card_cons,card_add,card_replicate];omega

private lemma _bR {d p q s b1 b3 c3 : ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hp_odd : Odd p) (hq_odd : Odd q)
   (hb1 : 2≤ b1) (hb3 : 1≤ b3) (hc3 : 2≤ c3)
   (hd_eq : p+q+s=d) (hd_b : b1+3 * b3=d) (hd_c : 3 * c3=d)
   (hbc_sum : (b1+b3)+c3=p+q) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z:=by
 have hp5 : 5≤ p:=by rcases hp_odd with ⟨k,rfl⟩;omega
 have hq5 : 5≤ q:=by omega
 set u:=c3 - b3
 have hb1_3u : b1=3 * u:=by omega
 have hu1 : 1≤ u:=by omega
 have hbase_rw1 : (3::ₘ3::ₘ3::ₘ1::ₘ1::ₘ{1} : Multiset ℕ) =
     1::ₘ1::ₘ(Multiset.replicate 1 1+Multiset.replicate 3 3):=by decide
 have hbase_rw2 : (3::ₘ3::ₘ1::ₘ1::ₘ1::ₘ1::ₘ1::ₘ{1} : Multiset ℕ) =
     1::ₘ1::ₘ(Multiset.replicate 4 1+Multiset.replicate 2 3):=by decide
 have hbase_c4 : (3::ₘ3::ₘ3::ₘ{3} : Multiset ℕ)=Multiset.replicate 4 3:=by decide
 by_cases hu_eq1 : u=1
 ·
   have hbase:=_co;rw [hbase_rw1,hbase_c4] at hbase;set ep:=(p - 5) / 2;set eq_:=(q - 5) / 2
   have hp_e : p=5+2 * ep:=by rcases hp_odd with ⟨k,rfl⟩;omega
   have hq_e : q=5+2 * eq_:=by rcases hq_odd with ⟨k,rfl⟩;omega
   by_cases heq0 : eq_=0
   · have hep0 : ep=0:=by omega
     have h1:=(_bi.toRealizable (show _bi 12 5 5 2 _ _ from by
       rcases hbase with ⟨x,y,z,u1,u2,h1,h2,h3,h4,h5,h6,_,_,h9,_,_⟩
       exact ⟨x,y,z,u1,h1,h2,h3,h4,h5,h6,h9⟩))
     have hx_eq : (5::ₘ5::ₘMultiset.replicate 2 1 : Multiset ℕ) =
         p::ₘq::ₘMultiset.replicate s 1:=by
       rw [show p=5 by omega,show q=5 by omega,show s=2 by omega]
     rw [show (1::ₘ1::ₘ(Multiset.replicate 1 1+Multiset.replicate 3 3) : Multiset ℕ) =
       Multiset.replicate b1 1+Multiset.replicate b3 3 by
       rw [show b1=3 by omega,show b3=3 by omega];decide,
       hx_eq,show (4 : ℕ)=c3 by omega] at h1
     exact _U (by omega) h1
   · have hTq:=_aW (c1:=eq_) (t:=0) (by omega) (by omega)
     have hface:=_aT (k₂ := 2 * eq_)
       (by simp;omega) hbase hTq
     by_cases hep0 : ep=0
     · have hr:=hface.toRealizable
       have hy : (1::ₘ(2+1)::ₘ(Multiset.replicate 1 1+Multiset.replicate 3 3 +
           (Multiset.replicate (eq_ - 0 - 1) 3+Multiset.replicate (3 * 0+1) 1))) =
           Multiset.replicate b1 1+Multiset.replicate b3 3:=by
         rw [show b1=1+1+1 by omega,show b3=1+3+(eq_ - 1) by omega]
         simp only [Multiset.replicate_add,replicate_one,← singleton_add];abel
       have hz : Multiset.replicate 4 3+Multiset.replicate eq_ 3=Multiset.replicate c3 3:=by
         rw [← Multiset.replicate_add];congr 1;omega
       rw [show 5+2 * eq_=q by omega,show (5 : ℕ)=p by omega,
         show 2+(3 * eq_ - 2 * eq_)=s by omega,hy,hz] at hr
       exact _U (by omega) hr
     · have hTp:=_aW (c1:=ep) (t:=0) (by omega) (by omega)
       have hr:=_aP (k₂ := 2 * ep) (by simp;omega) hface hTp
       have hx : (5+2 * eq_)::ₘ(5+2 * ep) ::ₘ
           Multiset.replicate (2+(3 * eq_ - 2 * eq_)+(3 * ep - 2 * ep)) 1 =
           p::ₘq::ₘMultiset.replicate s 1:=by
         rw [cons_swap,show 5+2 * ep=p by omega,show 5+2 * eq_=q by omega,
           show 2+(3 * eq_ - 2 * eq_)+(3 * ep - 2 * ep)=s by omega]
       have hy : (2+1)::ₘ((2+1)::ₘ(Multiset.replicate 1 1+Multiset.replicate 3 3 +
           (Multiset.replicate (eq_ - 0 - 1) 3+Multiset.replicate (3 * 0+1) 1)) +
           (Multiset.replicate (ep - 0 - 1) 3+Multiset.replicate (3 * 0+1) 1)) =
           Multiset.replicate b1 1+Multiset.replicate b3 3:=by
         rw [show b1=1+1+1 by omega,show b3=1+1+3+(eq_ - 1)+(ep - 1) by omega]
         simp only [Multiset.replicate_add,replicate_one,← singleton_add];abel
       have hz : Multiset.replicate 4 3+Multiset.replicate eq_ 3+Multiset.replicate ep 3 =
           Multiset.replicate c3 3:=by
         rw [← Multiset.replicate_add,← Multiset.replicate_add];congr 1;omega
       rw [hx,hy,hz] at hr
       exact _U (by omega) hr
 ·
   have hu2 : 2≤ u:=by omega
   have hq9 : 9≤ q:=by rcases hq_odd with ⟨k,rfl⟩;omega
   have hbase:=_cj;rw [hbase_rw2,hbase_c4] at hbase;set ep:=(p - 5) / 2;set eq_:=(q - 7) / 2
   have hp_e : p=5+2 * ep:=by rcases hp_odd with ⟨k,rfl⟩;omega
   have hq_e : q=7+2 * eq_:=by rcases hq_odd with ⟨k,rfl⟩;omega
   have heq1 : 1≤ eq_:=by omega
   have hepeq_sum : ep+eq_=s+3 * (u - 2):=by omega
   have hdu_le : u - 2≤ ep / 3+eq_ / 3:=by omega
   set tp:=min (u - 2) (ep / 3);set tq:=(u - 2) - tp
   have htp_3 : 3 * tp≤ ep:=by omega
   have htq_3 : 3 * tq≤ eq_:=by omega
   set c1p:=ep - tp;set c1q:=eq_ - tq
   have hTq:=_aW (c1:=c1q) (t:=tq) (by omega) (by omega)
   have hface:=_aT (k₂ := 2 * eq_)
     (by simp;omega) hbase hTq
   by_cases hep0 : ep=0
   · have htp0 : tp=0:=by omega
     have hr:=hface.toRealizable
     have hy : (1::ₘ(2+1)::ₘ(Multiset.replicate 4 1+Multiset.replicate 2 3 +
         (Multiset.replicate (c1q - tq - 1) 3+Multiset.replicate (3 * tq+1) 1))) =
         Multiset.replicate b1 1+Multiset.replicate b3 3:=by
       rw [show b1=1+4+(3 * tq+1) by omega,
         show b3=1+2+(c1q - tq - 1) by omega]
       simp only [Multiset.replicate_add,replicate_one,← singleton_add];abel
     have hz : Multiset.replicate 4 3+Multiset.replicate c1q 3=Multiset.replicate c3 3:=by
       rw [← Multiset.replicate_add];congr 1;omega
     rw [show (5 : ℕ)=p by omega,show 7+2 * eq_=q by omega,
       show 0+(3 * c1q - 2 * eq_)=s by omega,hy,hz] at hr
     exact _U (by omega) hr
   · have hTp:=_aW (c1:=c1p) (t:=tp) (by omega) (by omega)
     have hr:=_aP (k₂ := 2 * ep) (by simp;omega) hface hTp
     have hx : (7+2 * eq_)::ₘ(5+2 * ep) ::ₘ
         Multiset.replicate (0+(3 * c1q - 2 * eq_)+(3 * c1p - 2 * ep)) 1 =
         p::ₘq::ₘMultiset.replicate s 1:=by
       rw [cons_swap,show 5+2 * ep=p by omega,show 7+2 * eq_=q by omega,
         show 0+(3 * c1q - 2 * eq_)+(3 * c1p - 2 * ep)=s by omega]
     have hy : (2+1)::ₘ((2+1)::ₘ(Multiset.replicate 4 1+Multiset.replicate 2 3 +
         (Multiset.replicate (c1q - tq - 1) 3+Multiset.replicate (3 * tq+1) 1)) +
         (Multiset.replicate (c1p - tp - 1) 3+Multiset.replicate (3 * tp+1) 1)) =
         Multiset.replicate b1 1+Multiset.replicate b3 3:=by
       rw [show b1=4+(3 * tq+1)+(3 * tp+1) by omega,
         show b3=1+1+2+(c1q - tq - 1)+(c1p - tp - 1) by omega]
       simp only [Multiset.replicate_add,replicate_one,← singleton_add];abel
     have hz : Multiset.replicate 4 3+Multiset.replicate c1q 3+Multiset.replicate c1p 3 =
         Multiset.replicate c3 3:=by
       rw [← Multiset.replicate_add,← Multiset.replicate_add];congr 1;omega
     rw [hx,hy,hz] at hr
     exact _U (by omega) hr

private def _o (n1 n2 _n3 k : ℕ) : ℕ :=
 3 * k - min k n1 - min k (n1+n2)

private def _n (_n1 n2 n3 k : ℕ) : ℕ :=
 k+min k n3+min k (n2+n3)

private lemma _bu {n1 n2 n3 k s : ℕ}
   (hk : k≤ n1+n2+n3)
   (hlo : _o n1 n2 n3 k≤ s) (hhi : s≤ _n n1 n2 n3 k)
   (hpar : 1≤ n2∨(s - k) % 2=0) :
   ∃ a1 a2 a3,a1≤ n1∧a2≤ n2∧a3≤ n3 ∧
     a1+a2+a3=k∧a1+2 * a2+3 * a3=s:=by
 unfold _o at hlo;unfold _n at hhi
 rcases hpar with hn2 | hmod
 · set Δ := s - k;set a3:=max ((Δ - n2+1) / 2) (Δ - k);set a2 := Δ - 2 * a3;set a1:=k - a2 - a3
   exact ⟨a1,a2,a3,by omega,by omega,by omega,by omega,by omega⟩
 · set Δ := s - k
   by_cases hn2 : n2=0
   · exact ⟨k - Δ / 2,0,Δ / 2,by omega,by omega,by omega,by omega,by omega⟩
   · set a3:=max ((Δ - n2+1) / 2) (Δ - k);set a2 := Δ - 2 * a3;set a1:=k - a2 - a3
     exact ⟨a1,a2,a3,by omega,by omega,by omega,by omega,by omega⟩

private lemma _bE {n2 n3 k s : ℕ}
   (hk : k≤ n2+n3)
   (hlo : _o 0 n2 n3 k≤ s) (hhi : s≤ _n 0 n2 n3 k) :
   ∃ e2 e3,e2≤ n2∧e3≤ n3∧e2+e3=k∧2 * e2+3 * e3=s:=by
 unfold _o at hlo;unfold _n at hhi
 exact ⟨k - (s - 2 * k),s - 2 * k,by omega,by omega,by omega,by omega⟩

private lemma _aY {d f1 f2 s b1 b2 b3 c2 c3 k d1 : ℕ}
   (hf1 : 4≤ f1) (hf2 : 4≤ f2) (_hs2 : 2≤ s)
   (hd_eq : f1+f2+s=d)
   (hb1 : 2≤ b1) (hb3 : 1≤ b3) (hc3 : 2≤ c3)
   (hd_b : b1+2 * b2+3 * b3=d) (hd_c : 2 * c2+3 * c3=d)
   (hbc_sum : (b1+b2+b3)+(c2+c3)=f1+f2)
   (hk_b : k≤ (b1 - 1)+b2+(b3 - 1))
   (hk_f : k+2≤ f1) (hk_c : f1 - 2 - k≤ c2+c3 - 2)
   (hBlo : 3+_o (b1 - 1) b2 (b3 - 1) k≤ d1)
   (hBhi : d1≤ 3+_n (b1 - 1) b2 (b3 - 1) k)
   (hpar : 1≤ b2∨(d1 - (k+1)) % 2=0)
   (hClo : 3+_o 0 c2 (c3 - 1) (f1 - 2 - k)≤ d1)
   (hChi : d1≤ 3+_n 0 c2 (c3 - 1) (f1 - 2 - k))
   (hd1_lo : f1+1≤ d1) (hd1_hi : d1≤ f1+s+1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c2 2+Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _bu (s:=d1 - 3) hk_b (by omega) (by omega)
   (hpar.imp id (fun h => by omega)) with
   ⟨a1,a2,a3,ha1,ha2,ha3,hasum_k,hasum_d⟩
 rcases _bE (s:=d1 - 3) (by omega : f1 - 2 - k≤ c2+(c3 - 1)) (by omega) (by omega) with
   ⟨e2,e3,he2,he3,hesum_k,hesum_d⟩
 set b1_rem:=1::ₘ(Multiset.replicate a1 1+Multiset.replicate a2 2+Multiset.replicate a3 3);set c1:=3::ₘ(Multiset.replicate e2 2+Multiset.replicate e3 3)
 set b2_rem:=Multiset.replicate (b1 - 1 - a1) 1+Multiset.replicate (b2 - a2) 2 +
   Multiset.replicate (b3 - 1 - a3) 3
 set c2_m:=Multiset.replicate (c2 - e2) 2+Multiset.replicate (c3 - 1 - e3) 3
 have ht1 : _D d1 (2::ₘb1_rem) c1 2:=by
   have h1_mem : 1 ∈ (2::ₘb1_rem)+c1 :=
     mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
   have hgcd:=_O h1_mem;apply _aE (f1+1)
   · simp only [b1_rem,c1,card_cons,card_add,card_replicate];omega
   · exact cons_ne_zero
   · omega
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx'
     · omega
     · rcases mem_add.mp hx' with h12 | h3
       · rcases mem_add.mp h12 with h1 | h2
         · rw [(Multiset.mem_replicate.mp h1).2];omega
         · rw [(Multiset.mem_replicate.mp h2).2];omega
       · rw [(Multiset.mem_replicate.mp h3).2];omega
   · intro y hy;rcases Multiset.mem_cons.mp hy with rfl | hy'
     · omega
     · rcases mem_add.mp hy' with h2 | h3
       · rw [(Multiset.mem_replicate.mp h2).2];omega
       · rw [(Multiset.mem_replicate.mp h3).2];omega
   · simp only [b1_rem,Multiset.sum_cons,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
   · simp only [c1,Multiset.sum_cons,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
   · exact hd1_lo
   · rw [hgcd,one_mul];omega
   · exact Or.inr (Or.inl ⟨3,Multiset.mem_cons_self _ _,le_rfl⟩)
 have ht2 : _F (d - d1) (1::ₘb2_rem) c2_m:=by
   have h1_mem : 1 ∈ (1::ₘb2_rem)+c2_m :=
     mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
   have hgcd:=_O h1_mem;apply _S f2
   · simp only [b2_rem,c2_m,card_cons,card_add,card_replicate];omega
   · exact cons_ne_zero
   · intro h0;have:=congrArg Multiset.card h0;simp only [c2_m,card_add,card_replicate,Multiset.card_zero] at this;omega
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx'
     · omega
     · rcases mem_add.mp hx' with h12 | h3
       · rcases mem_add.mp h12 with h1 | h2
         · rw [(Multiset.mem_replicate.mp h1).2];omega
         · rw [(Multiset.mem_replicate.mp h2).2];omega
       · rw [(Multiset.mem_replicate.mp h3).2];omega
   · intro y hy;rcases mem_add.mp hy with h2 | h3
     · rw [(Multiset.mem_replicate.mp h2).2];omega
     · rw [(Multiset.mem_replicate.mp h3).2];omega
   · simp only [b2_rem,Multiset.sum_cons,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
   · simp only [c2_m,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
   · rw [hgcd,one_mul];simp only [b2_rem,c2_m,card_cons,card_add,card_replicate];omega
 have hg:=_b9 (p:=f1) (q:=f2)
   (by simp only [b1_rem,c1,card_cons,card_add,card_replicate];clear * - hasum_k hesum_k hk_f;omega)
   (by simp only [b2_rem,c2_m,card_add,card_replicate];clear * - ha1 ha2 ha3 he2 he3 hasum_k hesum_k hb1 hb3 hc3 hbc_sum hk_f;omega)
   hd1_lo (by clear * - hd_eq hd1_hi hf2;omega) (by clear * - hf2;omega) ht1 ht2
 have hs_eq : (d1 - f1 - 1)+((d - d1) - (f2 - 1))=s:=by clear * - hd_eq hd1_lo hd1_hi hf1 hf2;omega
 have hy_eq : (2+1)::ₘ(b1_rem+b2_rem) =
     Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3:=by
   simp only [b1_rem,b2_rem]
   have hb1_sp : b1=1+a1+(b1 - 1 - a1):=by clear * - hb1 ha1;omega
   have hb2_sp : b2=a2+(b2 - a2):=by clear * - ha2;omega
   have hb3_sp : b3=1+a3+(b3 - 1 - a3):=by clear * - hb3 ha3;omega
   conv_rhs => rw [hb1_sp,hb2_sp,hb3_sp]
   simp only [Multiset.replicate_add,replicate_one,← singleton_add];abel
 have hz_eq : c1+c2_m=Multiset.replicate c2 2+Multiset.replicate c3 3:=by
   simp only [c1,c2_m]
   have hc2_sp : c2=e2+(c2 - e2):=by clear * - he2;omega
   have hc3_sp : c3=1+e3+(c3 - 1 - e3):=by clear * - hc3 he3;omega
   conv_rhs => rw [hc2_sp,hc3_sp]
   simp only [Multiset.replicate_add,replicate_one,← singleton_add];abel
 rw [hs_eq,hy_eq,hz_eq] at hg
 exact _U (by clear * - hd_eq hd1_hi hf2;omega) hg

private lemma _aX {d f1 f2 s b1 b2 b3 c2 c3 k d1 : ℕ}
   (hf1 : 4≤ f1) (hf2 : 4≤ f2) (_hs2 : 2≤ s)
   (hd_eq : f1+f2+s=d)
   (hb1 : 2≤ b1) (hb3 : 1≤ b3) (hc3 : 2≤ c3)
   (hd_b : b1+2 * b2+3 * b3=d) (hd_c : 2 * c2+3 * c3=d)
   (hbc_sum : (b1+b2+b3)+(c2+c3)=f1+f2)
   (hk_b : k≤ (b1 - 1)+b2+(b3 - 1) - 1)
   (hk_f : k+2≤ f1) (hk_c : f1 - 2 - k≤ c2+(c3 - 1))
   (hBlo : 4+_o (b1 - 1) b2 (b3 - 1) k≤ d1)
   (hBhi : d1≤ 4+_n (b1 - 1) b2 (b3 - 1) k)
   (hpar : 1≤ b2∨(d1 - (k+2)) % 2=0)
   (hClo : 2+_o 0 c2 (c3 - 1) (f1 - 2 - k)≤ d1)
   (hChi : d1≤ 2+_n 0 c2 (c3 - 1) (f1 - 2 - k))
   (hd1_lo : f1+1≤ d1) (hd1_hi : d1≤ f1+s+1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c2 2+Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _bu (s:=d1 - 4) (by omega : k≤ (b1 - 1)+b2+(b3 - 1)) (by omega) (by omega)
   (hpar.imp id (fun h => by omega)) with
   ⟨a1,a2,a3,ha1,ha2,ha3,hasum_k,hasum_d⟩
 rcases _bE (s:=d1 - 2) hk_c (by omega) (by omega) with
   ⟨e2,e3,he2,he3,hesum_k,hesum_d⟩
 set c1_rem:=Multiset.replicate e2 2+Multiset.replicate e3 3;set b1_m:=1::ₘ3::ₘ(Multiset.replicate a1 1+Multiset.replicate a2 2+Multiset.replicate a3 3);set c2_rem:=Multiset.replicate (c2 - e2) 2+Multiset.replicate (c3 - 1 - e3) 3
 set b2_m:=Multiset.replicate (b1 - 1 - a1) 1+Multiset.replicate (b2 - a2) 2 +
   Multiset.replicate (b3 - 1 - a3) 3
 have ht1 : _D d1 (2::ₘc1_rem) b1_m 2:=by
   have h1_mem : 1 ∈ (2::ₘc1_rem)+b1_m :=
     mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
   have hgcd:=_O h1_mem;apply _aE (f1+1)
   · simp only [c1_rem,b1_m,card_cons,card_add,card_replicate];omega
   · exact cons_ne_zero
   · omega
   · intro x hx;rcases mem_add.mp hx with h2 | h3
     · rw [(Multiset.mem_replicate.mp h2).2];omega
     · rw [(Multiset.mem_replicate.mp h3).2];omega
   · intro y hy;rcases Multiset.mem_cons.mp hy with rfl | hy1
     · omega
     · rcases Multiset.mem_cons.mp hy1 with rfl | hy'
       · omega
       · rcases mem_add.mp hy' with h12 | h3
         · rcases mem_add.mp h12 with h1 | h2
           · rw [(Multiset.mem_replicate.mp h1).2];omega
           · rw [(Multiset.mem_replicate.mp h2).2];omega
         · rw [(Multiset.mem_replicate.mp h3).2];omega
   · simp only [c1_rem,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
   · simp only [b1_m,Multiset.sum_cons,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
   · exact hd1_lo
   · rw [hgcd,one_mul];omega
   · exact Or.inr (Or.inl ⟨3,Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),le_rfl⟩)
 have ht2 : _F (d - d1) (1::ₘc2_rem) b2_m:=by
   have h1_mem : 1 ∈ (1::ₘc2_rem)+b2_m :=
     mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
   have hgcd:=_O h1_mem;apply _S f2
   · simp only [c2_rem,b2_m,card_cons,card_add,card_replicate];omega
   · exact cons_ne_zero
   · intro h0;have:=congrArg Multiset.card h0;simp only [b2_m,card_add,card_replicate,Multiset.card_zero] at this;omega
   · intro x hx;rcases Multiset.mem_cons.mp hx with rfl | hx'
     · omega
     · rcases mem_add.mp hx' with h2 | h3
       · rw [(Multiset.mem_replicate.mp h2).2];omega
       · rw [(Multiset.mem_replicate.mp h3).2];omega
   · intro y hy;rcases mem_add.mp hy with h12 | h3
     · rcases mem_add.mp h12 with h1 | h2
       · rw [(Multiset.mem_replicate.mp h1).2];omega
       · rw [(Multiset.mem_replicate.mp h2).2];omega
     · rw [(Multiset.mem_replicate.mp h3).2];omega
   · simp only [c2_rem,Multiset.sum_cons,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
   · simp only [b2_m,sum_add,Multiset.sum_replicate,smul_eq_mul];omega
   · rw [hgcd,one_mul];simp only [c2_rem,b2_m,card_cons,card_add,card_replicate];omega
 have hg:=_aM (_b9 (p:=f1) (q:=f2)
   (by simp only [c1_rem,b1_m,card_cons,card_add,card_replicate];clear * - hasum_k hesum_k hk_f;omega)
   (by simp only [c2_rem,b2_m,card_add,card_replicate];clear * - ha1 ha2 ha3 he2 he3 hasum_k hesum_k hb1 hb3 hc3 hbc_sum hk_f;omega)
   hd1_lo (by clear * - hd_eq hd1_hi hf2;omega) (by clear * - hf2;omega) ht1 ht2)
 have hs_eq : (d1 - f1 - 1)+((d - d1) - (f2 - 1))=s:=by clear * - hd_eq hd1_lo hd1_hi hf1 hf2;omega
 have hy_eq : b1_m+b2_m =
     Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3:=by
   simp only [b1_m,b2_m]
   have hb1_sp : b1=1+a1+(b1 - 1 - a1):=by clear * - hb1 ha1;omega
   have hb2_sp : b2=a2+(b2 - a2):=by clear * - ha2;omega
   have hb3_sp : b3=1+a3+(b3 - 1 - a3):=by clear * - hb3 ha3;omega
   conv_rhs => rw [hb1_sp,hb2_sp,hb3_sp]
   simp only [Multiset.replicate_add,replicate_one,← singleton_add];abel
 have hz_eq : (2+1)::ₘ(c1_rem+c2_rem)=Multiset.replicate c2 2+Multiset.replicate c3 3:=by
   simp only [c1_rem,c2_rem]
   have hc2_sp : c2=e2+(c2 - e2):=by clear * - he2;omega
   have hc3_sp : c3=1+e3+(c3 - 1 - e3):=by clear * - hc3 he3;omega
   conv_rhs => rw [hc2_sp,hc3_sp]
   simp only [Multiset.replicate_add,replicate_one,← singleton_add];abel
 rw [hs_eq,hy_eq,hz_eq] at hg
 exact _U (by clear * - hd_eq hd1_hi hf2;omega) hg

private lemma _bh {n1 n2 n3 k : ℕ}
   (hn1 : 1≤ n1) (hk1 : 1≤ k) (hk2 : k+2≤ n1+n2+n3)
   (h1 : ¬ (n2=0∧n3=0)) (h2 : ¬ (n1=1∧n3=0)) (h3 : ¬ (n1=1∧n2=0)) :
   _o n1 n2 n3 (k+1)≤ _n n1 n2 n3 k:=by
 unfold _o _n;omega

private lemma _bH {d f1 f2 s b1 b2 b3 c3 kc : ℕ}
   (hf1 : 4≤ f1) (hf2 : 4≤ f2) (hs2 : 2≤ s) (hd_eq : f1+f2+s=d)
   (hb1 : 2≤ b1) (hb3 : 1≤ b3) (hc3 : 4≤ c3)
   (hd_b : b1+2 * b2+3 * b3=d) (hd_c : 3 * c3=d)
   (hbc_sum : (b1+b2+b3)+c3=f1+f2)
   (heven : b2=0→ Even f1) (hnot3 : b1=2∧b3=1→ f1 % 5≠ 3)
   (hkc_lo : max 1 (f1+1 - (b1+b2+b3)) < kc)
   (hkc_hi : kc≤ min (c3 - 1) (f1 - 1))
   (hnotP : ¬ (3+_o (b1 - 1) b2 (b3 - 1) (f1 - 1 - (kc - 1))≤ 3 * (kc - 1)∧f1+1≤ 3 * (kc - 1)))
   (hnotQ : ¬ (3 * kc≤ 3+_n (b1 - 1) b2 (b3 - 1) (f1 - 1 - kc)∧3 * kc≤ f1+s+1)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z:=by
 have hzero_c2 : Multiset.replicate 0 2+Multiset.replicate c3 3=Multiset.replicate c3 3:=by simp
 set kb:=f1 - 1 - kc
 have hkb_le : kb≤ (b1 - 1)+b2+(b3 - 1) - 1:=by clear * - hkc_lo hb1 hb3;omega
 have h3kc_ge : f1+2≤ 3 * kc:=by
   by_contra hlt
   have heq : 3 * kc=f1+1:=by
     have h1 : f1+1≤ 3 * kc:=by
       by_contra h2
       exact hnotQ ⟨by unfold _n;clear * - h2 hf1 hkc_lo hkc_hi hb1 hb3 hd_b hd_c hbc_sum hd_eq hs2;omega,
         by clear * - h2 hs2;omega⟩
     clear * - hlt h1;omega
   have hBhi_ge : 3 * kc≤ 3+_n (b1 - 1) b2 (b3 - 1) kb:=by
     unfold _n
     clear * - heq hf1 hf2 hs2 hd_eq hb1 hb3 hc3 hd_b hd_c hbc_sum hkc_lo hkc_hi;omega
   exact hnotQ ⟨hBhi_ge,by clear * - heq hs2;omega⟩
 have h3kc_le : 3 * kc≤ f1+s+2:=by
   by_contra hgt
   have hBlo_le : 3+_o (b1 - 1) b2 (b3 - 1) (f1 - 1 - (kc - 1))≤ 3 * (kc - 1):=by
     unfold _o
     clear * - hgt hf1 hf2 hs2 hd_eq hb1 hb3 hc3 hd_b hd_c hbc_sum hkc_lo hkc_hi;omega
   exact hnotP ⟨hBlo_le,by clear * - hgt hs2;omega⟩
 have hBlo_le : 3+_o (b1 - 1) b2 (b3 - 1) kb+2≤ 3 * kc:=by
   by_cases htop : 3 * kc=f1+s+2
   · unfold _o
     clear * - htop hf1 hf2 hs2 hd_eq hb1 hb3 hc3 hd_b hd_c hbc_sum hkc_lo hkc_hi;omega
   · have hBhi_lt : 3+_n (b1 - 1) b2 (b3 - 1) kb < 3 * kc:=by
       by_contra hge;exact hnotQ ⟨by clear * - hge;omega,by clear * - htop h3kc_le;omega⟩
     unfold _o;unfold _n at hBhi_lt
     clear * - htop hBhi_lt hf1 hf2 hs2 hd_eq hb1 hb3 hc3 hd_b hd_c hbc_sum hkc_lo hkc_hi h3kc_ge h3kc_le;omega
 have hBhi_ge : 3 * kc≤ 3+_n (b1 - 1) b2 (b3 - 1) kb+2:=by
   by_cases hsmall : 3 * (kc - 1) < f1+1
   · unfold _n
     clear * - hsmall hf1 hf2 hs2 hd_eq hb1 hb3 hc3 hd_b hd_c hbc_sum hkc_lo hkc_hi h3kc_ge;omega
   · have hBlo_gt : 3 * (kc - 1) < 3+_o (b1 - 1) b2 (b3 - 1) (f1 - 1 - (kc - 1)):=by
       by_contra hle;exact hnotP ⟨by clear * - hle;omega,by clear * - hsmall;omega⟩
     have hkb1 : 1≤ kb:=by
       by_contra h0
       have hkeq : kc=f1 - 1:=by clear * - h0 hkc_hi;omega
       have hle1 : 3+_o (b1 - 1) b2 (b3 - 1) (f1 - 1 - (kc - 1))≤ 4:=by
         unfold _o;clear * - hkeq hf1 hb1;omega
       clear * - hBlo_gt hle1 hkeq hf1;omega
     by_cases hkb_top : kb=(b1 - 1)+b2+(b3 - 1) - 1
     · have hBhi_eq : 3+_n (b1 - 1) b2 (b3 - 1) kb=d - 2:=by
         rw [hkb_top];unfold _n;clear * - hb1 hb3 hd_b;omega
       clear * - hBhi_eq hd_eq hf2 h3kc_le;omega
     · by_cases hmod5_fam : b1=2∧b3=1
       · have hne3:=hnot3 hmod5_fam
         have hBhi_eq : 3+_n (b1 - 1) b2 (b3 - 1) kb=2 * kb+3:=by
           rw [hmod5_fam.1,hmod5_fam.2];unfold _n;clear * - hmod5_fam hkb_top hkb_le hkb1;omega
         have hBlo_eq : 3+_o (b1 - 1) b2 (b3 - 1) (f1 - 1 - (kc - 1))=2 * kb+4:=by
           rw [show f1 - 1 - (kc - 1)=kb+1 by clear * - hkc_lo hkc_hi;omega,
             hmod5_fam.1,hmod5_fam.2]
           unfold _o
           clear * - hmod5_fam hkb_top hkb_le hkb1;omega
         clear * - hne3 hBhi_eq hBlo_eq hBlo_gt h3kc_ge hkc_hi hf1;omega
       · have hle:=_bh (n1:=b1 - 1) (n2:=b2) (n3:=b3 - 1)
           (k:=kb) (by clear * - hb1;omega) hkb1 (by clear * - hkb_top hkb_le;omega)
           (by clear * - hmod5_fam hb1 hb3 hd_b hd_c hbc_sum hd_eq hs2;omega)
           (by clear * - hmod5_fam hb1 hb3;omega)
           (by clear * - hmod5_fam hb1 hb3 hd_b hd_c hbc_sum hd_eq hs2;omega)
         rw [show f1 - 1 - (kc - 1)=kb+1 by clear * - hkc_lo hkc_hi;omega] at hBlo_gt
         clear * - hle hBlo_gt;omega
 have hr:=_aX (d:=d) (f1:=f1) (f2:=f2) (s:=s)
   (b1:=b1) (b2:=b2) (b3:=b3) (c2:=0) (c3:=c3)
   (k:=kb) (d1:=3 * kc - 1)
   hf1 hf2 hs2 hd_eq hb1 hb3 (by clear * - hc3;omega) hd_b
   (by clear * - hd_c;omega) (by clear * - hbc_sum;omega)
   hkb_le (by clear * - hkc_lo hkc_hi hf1;omega) (by clear * - hkc_lo hkc_hi;omega)
   (by clear * - hBlo_le;omega) (by clear * - hBhi_ge;omega)
   (by by_cases hb20 : b2=0
       · right;rcases heven hb20 with ⟨m,hm⟩;clear * - hm h3kc_ge hkc_lo hkc_hi;omega
       · left;omega)
   (by unfold _o;clear * - hkc_lo hkc_hi hc3;omega)
   (by unfold _n;clear * - hkc_lo hkc_hi hc3;omega)
   (by clear * - h3kc_ge;omega) (by clear * - h3kc_le;omega)
 rw [hzero_c2] at hr;exact hr

private lemma _c8 {d p q s b1 b2 b3 c3 : ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hd_eq : p+q+s=d) (hb1 : 2≤ b1) (hb3 : 1≤ b3) (hc3 : 4≤ c3)
   (hd_b : b1+2 * b2+3 * b3=d) (hd_c : 3 * c3=d)
   (hbc_sum : (b1+b2+b3)+c3=p+q)
   (hnot_odd : ¬ (b2=0∧Odd p∧Odd q)) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z:=by
 set nb:=b1+b2+b3
 have hnb_eq : nb=2 * c3 - s:=by omega
 have hzero_c2 : Multiset.replicate 0 2+Multiset.replicate c3 3=Multiset.replicate c3 3:=by simp

 by_cases hmod5 : b1=2∧b3=1∧p % 5=0
 · rcases hmod5 with ⟨hb1_2,hb3_1,hp5⟩;set a:=p / 5
   have ha1 : 1≤ a:=by omega
   have hr:=_aY (d:=d) (f1:=p) (f2:=q) (s:=s)
     (b1:=b1) (b2:=b2) (b3:=b3) (c2:=0) (c3:=c3) (k:=3 * a - 1) (d1:=6 * a)
     hp4 (by omega) hs2 hd_eq hb1 hb3 (by omega) hd_b (by omega) (by omega)
     (by omega) (by omega) (by omega)
     (by unfold _o;omega) (by unfold _n;omega)
     (Or.inl (by omega))
     (by unfold _o;omega) (by unfold _n;omega)
     (by omega) (by omega)
   rw [hzero_c2] at hr;exact hr
 ·
   suffices hdir : ∀ (f1 f2 : ℕ),4≤ f1→ 4≤ f2→ f1+f2=p+q →
       (b2=0→ Even f1)→ (b1=2∧b3=1→ f1 % 5≠ 3) →
       ∃ x y z : Perm (Fin d),
         fullCycleType x=f1::ₘf2::ₘMultiset.replicate s 1 ∧
         fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
         fullCycleType z=Multiset.replicate c3 3 ∧
         x * y * z=1∧Transitive x y z by
     by_cases hswap : b2=0∧Odd q
     · exact hdir p q hp4 (by omega) rfl
         (fun _ => Nat.not_odd_iff_even.mp (fun hp => hnot_odd ⟨hswap.1,hp,hswap.2⟩))
         (fun ⟨h1,h3⟩ => by omega)
     · have hr:=hdir q p (by omega) hp4 (by omega)
         (fun hb20 => Nat.not_odd_iff_even.mp (fun hq => hswap ⟨hb20,hq⟩))
         (fun ⟨h1,h3⟩ => by omega)
       rcases hr with ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
       exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩
   intro f1 f2 hf1 hf2 hfsum heven hnot3;set kc_lo:=max 1 (f1+1 - nb);set kc_hi:=min (c3 - 1) (f1 - 1)
   have hlohi : kc_lo≤ kc_hi:=by omega
   let Blo:=fun kc => 3+_o (b1 - 1) b2 (b3 - 1) (f1 - 1 - kc);let Bhi:=fun kc => 3+_n (b1 - 1) b2 (b3 - 1) (f1 - 1 - kc);let P:=fun kc => Blo kc≤ 3 * kc∧f1+1≤ 3 * kc;let Q:=fun kc => 3 * kc≤ Bhi kc∧3 * kc≤ f1+s+1
   have hQ_lo : Q kc_lo:=by
     dsimp only [Q,Bhi,kc_lo];unfold _n;omega
   have hP_hi : P kc_hi:=by
     dsimp only [P,Blo,kc_hi];unfold _o;omega
   rcases _b3 P hlohi hP_hi with ⟨kc,hkc_lo,hkc_hi,hPk,hprev⟩
   by_cases hQk : Q kc
   · have hr:=_aY (d:=d) (f1:=f1) (f2:=f2) (s:=s)
       (b1:=b1) (b2:=b2) (b3:=b3) (c2:=0) (c3:=c3)
       (k:=f1 - 1 - kc) (d1:=3 * kc)
       hf1 hf2 hs2 (by omega) hb1 hb3 (by omega) hd_b (by omega) (by omega)
       (by omega) (by omega) (by omega)
       hPk.1 hQk.1
       (by by_cases hb20 : b2=0
           · right;rcases heven hb20 with ⟨m,hm⟩;omega
           · left;omega)
       (by unfold _o;omega) (by unfold _n;omega)
       hPk.2 hQk.2
     rw [hzero_c2] at hr;exact hr
   · have hkc_gt : kc_lo < kc:=by
       by_contra hle;exact hQk ((show kc=kc_lo by clear * - hle hkc_lo;omega) ▸ hQ_lo)
     exact _bH hf1 hf2 hs2 (by clear * - hfsum hd_eq;omega) hb1 hb3 hc3 hd_b
       hd_c (by clear * - hbc_sum hfsum;omega) heven hnot3 hkc_gt hkc_hi (hprev hkc_gt) hQk

private lemma _bB {d p q s b1 b2 b3 c2 c3 k : ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hd_eq : p+q+s=d) (hb1 : 2≤ b1) (hb3 : 1≤ b3)
   (hc2 : 1≤ c2) (hc3 : 2≤ c3) (hnb4 : 4≤ b1+b2+b3) (hnc4 : 4≤ c2+c3)
   (_hnb_d : (b1+b2+b3)+6≤ d)
   (hd_b : b1+2 * b2+3 * b3=d) (hd_c : 2 * c2+3 * c3=d)
   (hbc_sum : (b1+b2+b3)+(c2+c3)=p+q)
   (hk_lo : max 0 (q - (c2+c3))≤ k) (hk_hi : k≤ min (b1+b2+b3 - 2) (q - 2))
   (hQk : 3+_o (b1 - 1) b2 (b3 - 1) k≤ 3+_n 0 c2 (c3 - 1) (q - 2 - k) ∧
     3+_o (b1 - 1) b2 (b3 - 1) k≤ q+s+1 ∧
     q+1≤ 3+_n 0 c2 (c3 - 1) (q - 2 - k))
   (hprev : max 0 (q - (c2+c3)) < k →
     ¬ (3+_o 0 c2 (c3 - 1) (q - 2 - (k - 1))≤ 3+_n (b1 - 1) b2 (b3 - 1) (k - 1) ∧
       q+1≤ 3+_n (b1 - 1) b2 (b3 - 1) (k - 1) ∧
       3+_o 0 c2 (c3 - 1) (q - 2 - (k - 1))≤ q+s+1))
   (hb2_0 : b2=0)
   (hlo_eq_hi : max (3+_o (b1 - 1) b2 (b3 - 1) k)
     (max (3+_o 0 c2 (c3 - 1) (q - 2 - k)) (q+1)) =
     min (3+_n (b1 - 1) b2 (b3 - 1) k)
     (min (3+_n 0 c2 (c3 - 1) (q - 2 - k)) (q+s+1)))
   (hpar_odd : (max (3+_o (b1 - 1) b2 (b3 - 1) k)
     (max (3+_o 0 c2 (c3 - 1) (q - 2 - k)) (q+1)) - (k+1)) % 2=1) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=q::ₘp::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c2 2+Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z:=by
 let Blo:=fun j => 3+_o (b1 - 1) b2 (b3 - 1) j;let Bhi:=fun j => 3+_n (b1 - 1) b2 (b3 - 1) j;let Clo:=fun j => 3+_o 0 c2 (c3 - 1) (q - 2 - j);let Chi:=fun j => 3+_n 0 c2 (c3 - 1) (q - 2 - j);set lo:=max (Blo k) (max (Clo k) (q+1))
 have hBlo_par : (Blo k - (k+1)) % 2=0:=by
   dsimp only [Blo];rw [hb2_0];unfold _o;clear * - hk_hi hb1 hb3 hb2_0;omega
 have hBhi_par : (Bhi k - (k+1)) % 2=0:=by
   dsimp only [Bhi];rw [hb2_0];unfold _n;clear * - hk_hi hb1 hb3 hb2_0;omega
 have hBlo_le_lo : Blo k≤ lo:=le_max_left _ _;have hlo_le_Bhi : lo≤ Bhi k:=hlo_eq_hi ▸ min_le_left _ _
 have hBlo_lt : Blo k < lo:=by clear * - hBlo_le_lo hBlo_par hpar_odd;omega
 have hlo_lt_Bhi : lo < Bhi k:=by clear * - hlo_le_Bhi hBhi_par hpar_odd;omega
 have hk_nb3 : k≤ (b1 - 1)+b2+(b3 - 1) - 1:=by
   by_contra hge
   have hkeq : k=b1+b2+b3 - 2:=by clear * - hge hk_hi hb1 hb3;omega
   have heq_B : Blo k=Bhi k:=by
     dsimp only [Blo,Bhi];rw [hb2_0];unfold _o _n;clear * - hkeq hb1 hb3 hb2_0;omega
   clear * - hBlo_lt hlo_lt_Bhi heq_B;omega
 have hlo_lt_Chi : lo < Chi k:=by
   by_contra hge
   have hChi_eq : Chi k=lo:=by
     have h1 : lo≤ Chi k:=hlo_eq_hi ▸ le_trans (min_le_right _ _) (min_le_left _ _);clear * - hge h1;omega
   have hClo_lt_Chi : Clo k < Chi k:=by
     have hq1_le : q+1≤ Chi k:=hQk.2.2;dsimp only [Clo,Chi] at hq1_le ⊢
     unfold _n at hq1_le ⊢;unfold _o
     clear * - hq1_le hk_lo hk_hi hc2 hc3 hp4 hpq;omega
   have hlo_q1 : lo=q+1:=by
     have h1 : Clo k≤ lo:=le_trans (le_max_left _ _) (le_max_right _ _);have h2 : q+1≤ lo:=le_trans (le_max_right _ _) (le_max_right _ _);clear * - hBlo_lt hClo_lt_Chi hChi_eq h1 h2;omega
   have hk_gt : max 0 (q - (c2+c3)) < k:=by
     by_contra hle
     have hkeq : k=max 0 (q - (c2+c3)):=by clear * - hle hk_lo;omega
     have hChi_gt : q+1 < Chi (max 0 (q - (c2+c3))):=by
       dsimp only [Chi];unfold _n;clear * - hp4 hpq hs2 hd_eq hb1 hb3 hc2 hc3 hnb4 hnc4 hd_b hd_c hbc_sum;omega
     rw [hkeq] at hChi_eq;clear * - hChi_eq hlo_q1 hChi_gt;omega
   have hChi_q1 : Chi k=q+1:=hChi_eq.trans hlo_q1;have hBlo_lt_q1 : Blo k < q+1:=hlo_q1 ▸ hBlo_lt
   have hP1_prev : Clo (k - 1)≤ Bhi (k - 1):=by
     dsimp only [Clo,Bhi,Chi,Blo] at hChi_q1 hBlo_lt_q1 ⊢;rw [hb2_0] at hBlo_lt_q1 ⊢
     unfold _n at hChi_q1 ⊢;unfold _o at hBlo_lt_q1 ⊢
     clear * - hChi_q1 hBlo_lt_q1 hk_gt hk_hi hb2_0 hb1 hb3 hc2 hc3 hp4 hpq hs2 hd_eq hd_b hd_c hbc_sum;omega
   have hP2_prev : q+1≤ Bhi (k - 1):=by
     dsimp only [Bhi,Chi,Blo] at hChi_q1 hBlo_lt_q1 ⊢;rw [hb2_0] at hBlo_lt_q1 ⊢
     unfold _n at hChi_q1 ⊢;unfold _o at hBlo_lt_q1
     clear * - hChi_q1 hBlo_lt_q1 hk_gt hk_hi hb2_0 hb1 hb3 hc2 hc3 hp4 hpq hs2 hd_eq hd_b hd_c hbc_sum;omega
   have hP3_prev : Clo (k - 1)≤ q+s+1:=by
     dsimp only [Clo,Chi,Blo] at hChi_q1 hBlo_lt_q1 ⊢;rw [hb2_0] at hBlo_lt_q1
     unfold _n at hChi_q1;unfold _o at hBlo_lt_q1 ⊢
     clear * - hChi_q1 hBlo_lt_q1 hk_gt hk_hi hb2_0 hb1 hb3 hc2 hc3 hp4 hpq hs2 hd_eq hd_b hd_c hbc_sum;omega
   exact hprev hk_gt ⟨hP1_prev,hP2_prev,hP3_prev⟩
 have hClo_le_lo : Clo k≤ lo:=le_trans (le_max_left _ _) (le_max_right _ _);have hq1_le_lo : q+1≤ lo:=le_trans (le_max_right _ _) (le_max_right _ _);have hlo_le_qs1 : lo≤ q+s+1:=hlo_eq_hi ▸ le_trans (min_le_right _ _) (min_le_right _ _)
 exact _aX (k:=k) (d1:=lo) (by clear * - hp4 hpq;omega) hp4 hs2
   (by clear * - hd_eq;omega) hb1 hb3 hc3 hd_b hd_c
   (by clear * - hbc_sum;omega) hk_nb3 (by clear * - hk_hi hp4 hpq;omega)
   (by clear * - hk_lo hk_hi hc2 hc3 hp4 hpq;omega)
   (by dsimp only [Blo] at hBlo_lt;clear * - hBlo_lt;omega)
   (by dsimp only [Bhi] at hlo_lt_Bhi;clear * - hlo_lt_Bhi;omega)
   (Or.inr (by clear * - hpar_odd hq1_le_lo hk_hi;omega))
   (by dsimp only [Clo] at hClo_le_lo;clear * - hClo_le_lo;omega)
   (by dsimp only [Chi] at hlo_lt_Chi;clear * - hlo_lt_Chi;omega)
   hq1_le_lo hlo_le_qs1

private lemma _bv {d p q s b1 b2 b3 c2 c3 j : ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hd_eq : p+q+s=d) (hb1 : 2≤ b1) (hb3 : 1≤ b3)
   (hc2 : 1≤ c2) (hc3 : 2≤ c3) (hnb4 : 4≤ b1+b2+b3) (hnc4 : 4≤ c2+c3)
   (hnb_d : (b1+b2+b3)+6≤ d)
   (hd_b : b1+2 * b2+3 * b3=d) (hd_c : 2 * c2+3 * c3=d)
   (hbc_sum : (b1+b2+b3)+(c2+c3)=p+q)
   (hj_lo : max 0 (q - (c2+c3))≤ j) (hj_lt : j < min (b1+b2+b3 - 2) (q - 2))
   (hnotPj : ¬ (3+_o 0 c2 (c3 - 1) (q - 2 - j)≤ 3+_n (b1 - 1) b2 (b3 - 1) j ∧
     q+1≤ 3+_n (b1 - 1) b2 (b3 - 1) j ∧
     3+_o 0 c2 (c3 - 1) (q - 2 - j)≤ q+s+1))
   (hnotQjp : ¬ (3+_o (b1 - 1) b2 (b3 - 1) (j+1)≤ 3+_n 0 c2 (c3 - 1) (q - 2 - (j+1)) ∧
     3+_o (b1 - 1) b2 (b3 - 1) (j+1)≤ q+s+1 ∧
     q+1≤ 3+_n 0 c2 (c3 - 1) (q - 2 - (j+1)))) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=q::ₘp::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c2 2+Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z:=by
 let Blo:=fun i => 3+_o (b1 - 1) b2 (b3 - 1) i;let Bhi:=fun i => 3+_n (b1 - 1) b2 (b3 - 1) i;let Clo:=fun i => 3+_o 0 c2 (c3 - 1) (q - 2 - i);let Chi:=fun i => 3+_n 0 c2 (c3 - 1) (q - 2 - i)
 have hgc_B : Blo (j+1)≤ Bhi j+1:=by
   dsimp only [Blo,Bhi];unfold _o _n;clear * - hj_lt hb1 hb3;omega
 have hgc_C : Clo j≤ Chi (j+1)+2:=by
   dsimp only [Clo,Chi];unfold _o _n;clear * - hj_lo hj_lt hc2 hc3 hp4 hpq;omega
 have hnot23 : ¬ (Bhi j < q+1∧Chi (j+1) < q+1):=by
   rintro ⟨hB,hC⟩
   dsimp only [Bhi,Chi] at hB hC;unfold _n at hB hC;clear * - hB hC hj_lo hj_lt hp4 hpq hs2 hd_eq hb1 hb3 hc2 hc3 hnb4 hnc4 hnb_d hd_b hd_c hbc_sum;omega
 have hnot32_weak : ¬ (q+s+2≤ Clo j∧q+s+1≤ Blo (j+1)):=by
   rintro ⟨hC,hB⟩
   dsimp only [Clo,Blo] at hC hB;unfold _o at hC hB;clear * - hC hB hj_lo hj_lt hp4 hpq hs2 hd_eq hb1 hb3 hc2 hc3 hnb4 hnc4 hnb_d hd_b hd_c hbc_sum;omega
 have hnot13 : ¬ (Bhi j < Clo j∧Chi (j+1) < q+1):=by
   rintro ⟨h1,h3⟩
   dsimp only [Bhi,Clo,Chi] at h1 h3
   unfold _o at h1;unfold _n at h1 h3
   clear * - h1 h3 hj_lo hj_lt hp4 hpq hs2 hd_eq hb1 hb3 hc2 hc3 hnb4 hnc4 hnb_d hd_b hd_c hbc_sum;omega
 have hP2j : q+1≤ Bhi j:=by
   by_contra hlt
   have hQ3 : q+1≤ Chi (j+1):=by by_contra h;exact hnot23 ⟨by clear * - hlt;omega,by clear * - h;omega⟩
   have hQ2 : Blo (j+1)≤ q+s+1:=by clear * - hlt hgc_B hs2;omega
   have hQ1 : Blo (j+1)≤ Chi (j+1):=by clear * - hlt hgc_B hQ3;omega
   exact hnotQjp ⟨hQ1,hQ2,hQ3⟩
 have hP3j : Clo j≤ q+s+1:=by
   by_contra hgt
   have hQ2 : Blo (j+1)≤ q+s+1:=by
     by_contra hgt2;exact hnot32_weak ⟨by clear * - hgt;omega,by clear * - hgt2;omega⟩
   have hQ3 : q+1≤ Chi (j+1):=by clear * - hgt hgc_C hs2;omega
   have hQ1 : Blo (j+1)≤ Chi (j+1):=by
     by_contra hlt;exact hnot32_weak ⟨by clear * - hgt;omega,by clear * - hlt hgt hgc_C;omega⟩
   exact hnotQjp ⟨hQ1,hQ2,hQ3⟩
 have hP1_fail : Bhi j < Clo j:=by
   by_contra hge;exact hnotPj ⟨by dsimp only [Clo,Bhi] at hge;clear * - hge;omega,hP2j,hP3j⟩
 have hQ3jp : q+1≤ Chi (j+1):=by
   by_contra hlt;exact hnot13 ⟨hP1_fail,by clear * - hlt;omega⟩
 have hQ2jp : Blo (j+1)≤ q+s+1:=by clear * - hP1_fail hP3j hgc_B;omega
 have hQ1_fail : Chi (j+1) < Blo (j+1):=by
   by_contra hge;exact hnotQjp ⟨by dsimp only [Blo,Chi] at hge;clear * - hge;omega,hQ2jp,hQ3jp⟩
 have hBlo_le_Bhi : Blo j≤ Bhi j:=by
   dsimp only [Blo,Bhi];unfold _o _n;clear * - hj_lt hb1 hb3;omega
 have hClo_lt_Chi : Clo j < Chi j:=by
   dsimp only [Clo,Chi];unfold _o _n;clear * - hj_lo hj_lt hc2 hc3 hp4 hpq;omega
 have hBhi_par : b2=0→ (Bhi j+1 - (j+2)) % 2=0:=by
   intro hb20;dsimp only [Bhi];rw [hb20];unfold _n;clear * - hb20 hj_lt hb1 hb3;omega
 exact _aX (k:=j) (d1:=Bhi j+1)
   (by clear * - hp4 hpq;omega) hp4 hs2 (by clear * - hd_eq;omega) hb1 hb3 hc3 hd_b hd_c
   (by clear * - hbc_sum;omega) (by clear * - hj_lt hb1 hb3;omega)
   (by clear * - hj_lt hp4 hpq;omega) (by clear * - hj_lo hj_lt hc2 hc3 hp4 hpq;omega)
   (by dsimp only [Blo] at hBlo_le_Bhi;clear * - hBlo_le_Bhi;omega)
   (by dsimp only [Bhi];omega)
   (by
     by_cases hb20 : b2=0
     · exact Or.inr (hBhi_par hb20)
     · exact Or.inl (by omega))
   (by have h1 : Clo j≤ Bhi j+2:=by clear * - hgc_C hQ1_fail hgc_B;omega
       dsimp only [Clo] at h1;clear * - h1;omega)
   (by have h1 : Bhi j+2≤ Chi j:=by clear * - hP1_fail hClo_lt_Chi;omega
       dsimp only [Chi] at h1;clear * - h1;omega)
   (by clear * - hP2j;omega) (by clear * - hP1_fail hP3j;omega)

private lemma _bV {d p q s b1 b2 b3 c2 c3 : ℕ}
   (hp4 : 4≤ p) (hpq : p≤ q) (hs2 : 2≤ s)
   (hd_eq : p+q+s=d) (hb1 : 2≤ b1) (hb3 : 1≤ b3)
   (hc2 : 1≤ c2) (hc3 : 2≤ c3) (hnb4 : 4≤ b1+b2+b3) (hnc4 : 4≤ c2+c3)
   (hnb_d : (b1+b2+b3)+6≤ d)
   (hd_b : b1+2 * b2+3 * b3=d) (hd_c : 2 * c2+3 * c3=d)
   (hbc_sum : (b1+b2+b3)+(c2+c3)=p+q) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c2 2+Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z:=by
 set nb:=b1+b2+b3;set nc:=c2+c3;set k_lo:=max 0 (q - nc);set k_hi:=min (nb - 2) (q - 2)
 have hlohi : k_lo≤ k_hi:=by omega
 let Blo:=fun k => 3+_o (b1 - 1) b2 (b3 - 1) k;let Bhi:=fun k => 3+_n (b1 - 1) b2 (b3 - 1) k;let Clo:=fun k => 3+_o 0 c2 (c3 - 1) (q - 2 - k);let Chi:=fun k => 3+_n 0 c2 (c3 - 1) (q - 2 - k);let P:=fun k => Clo k≤ Bhi k∧q+1≤ Bhi k∧Clo k≤ q+s+1;let Q:=fun k => Blo k≤ Chi k∧Blo k≤ q+s+1∧q+1≤ Chi k
 have hQ_lo : Q k_lo:=by
   dsimp only [Q,Blo,Chi,k_lo];unfold _o _n;omega
 have hP_hi : P k_hi:=by
   dsimp only [P,Bhi,Clo,k_hi];unfold _o _n;omega
 have hswap_x : ∀ (hr : ∃ x y z : Perm (Fin d),
     fullCycleType x=q::ₘp::ₘMultiset.replicate s 1 ∧
     fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
     fullCycleType z=Multiset.replicate c2 2+Multiset.replicate c3 3 ∧
     x * y * z=1∧Transitive x y z),
     ∃ x y z : Perm (Fin d),
       fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
       fullCycleType y=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 ∧
       fullCycleType z=Multiset.replicate c2 2+Multiset.replicate c3 3 ∧
       x * y * z=1∧Transitive x y z:=by
   rintro ⟨x,y,z,hfx,hfy,hfz,hxyz,htr⟩
   exact ⟨x,y,z,by rw [hfx,cons_swap],hfy,hfz,hxyz,htr⟩
 rcases _b3 P hlohi hP_hi with ⟨k,hk_lo,hk_hi,hPk,hprev⟩
 by_cases hQk : Q k
 · have hBlo_le_Bhi : Blo k≤ Bhi k:=by
     dsimp only [Blo,Bhi];unfold _o _n;clear * - hk_hi hb1 hb3;omega
   have hClo_le_Chi : Clo k≤ Chi k:=by
     dsimp only [Clo,Chi];unfold _o _n;clear * - hk_lo hk_hi hc2 hc3;omega
   set lo:=max (Blo k) (max (Clo k) (q+1));set hi:=min (Bhi k) (min (Chi k) (q+s+1))
   have hlohi_v : lo≤ hi:=by clear * - hPk hQk hBlo_le_Bhi hClo_le_Chi hs2;omega
   by_cases hok_w3 : 1≤ b2∨lo < hi∨(lo - (k+1)) % 2=0
   · obtain ⟨d1,hd1_lo,hd1_hi,hpar⟩ :
         ∃ d1 : ℕ,lo≤ d1∧d1≤ hi∧(1≤ b2∨(d1 - (k+1)) % 2=0):=by
       by_cases h : 1≤ b2∨(lo - (k+1)) % 2=0
       · exact ⟨lo,le_rfl,hlohi_v,h⟩
       · exact ⟨lo+1,by omega,by clear * - hok_w3 h;omega,Or.inr (by clear * - hok_w3 h;omega)⟩
     exact hswap_x (_aY (by clear * - hp4 hpq;omega) hp4 hs2
       (by clear * - hd_eq;omega) hb1 hb3 hc3 hd_b hd_c
       (by clear * - hbc_sum;omega) (by clear * - hk_hi hb1 hb3;omega)
       (by clear * - hk_hi hp4 hpq;omega) (by clear * - hk_lo hk_hi hc2 hc3 hp4 hpq;omega)
       (by clear * - hd1_lo;exact le_trans (le_max_left _ _) hd1_lo)
       (by clear * - hd1_hi;exact le_trans hd1_hi (min_le_left _ _))
       hpar
       (by clear * - hd1_lo;exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd1_lo)
       (by clear * - hd1_hi;exact le_trans hd1_hi (le_trans (min_le_right _ _) (min_le_left _ _)))
       (by clear * - hd1_lo;exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd1_lo)
       (by clear * - hd1_hi;exact le_trans hd1_hi (le_trans (min_le_right _ _) (min_le_right _ _))))
   · have hlo_eq : lo=hi:=by clear * - hok_w3 hlohi_v;omega
     have hpar_o : (lo - (k+1)) % 2=1:=by clear * - hok_w3;omega
     exact hswap_x (_bB hp4 hpq hs2 hd_eq hb1 hb3 hc2 hc3 hnb4 hnc4 hnb_d
       hd_b hd_c hbc_sum hk_lo hk_hi hQk hprev (by clear * - hok_w3;omega) hlo_eq hpar_o)
 · have hk_gt : k_lo < k:=by
     by_contra hle;exact hQk ((show k=k_lo by clear * - hle hk_lo;omega) ▸ hQ_lo)
   set j:=k - 1
   exact hswap_x (_bv hp4 hpq hs2 hd_eq hb1 hb3 hc2 hc3 hnb4 hnc4 hnb_d
     hd_b hd_c hbc_sum (by clear * - hk_gt;omega) (by clear * - hk_gt hk_hi;omega)
     (hprev hk_gt) (by rwa [show j+1=k by clear * - hk_gt;omega]))

private lemma _c9 {d : ℕ} (_hd10 : 10≤ d) {a b c : Multiset ℕ}
   (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
   (ha4 : 4≤ a.card) (hab : a.card≤ b.card) (hac : a.card≤ c.card)
   (hsum : a.card+b.card+c.card=d+2)
   (hb_d : b.card+6≤ d) (hc_d : c.card+6≤ d)
   (hr2 : (a.filter (2≤ ·)).card=2) (h2na : 2 ∉ a) (h3na : 3 ∉ a)
   (_h1b : 1 ∈ b) (h1nc : 1 ∉ c) (hb1 : 2≤ b.count 1)
   (hsmall : (∀ x ∈ b,x≤ 2)∨(∀ y ∈ c,y≤ 2)∨((∀ x ∈ b,x≤ 3)∧(∀ y ∈ c,y≤ 3))) :
   ∃ x y z : Perm (Fin d),
     fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z:=by
 rcases _ct ha ha4 hr2 h2na h3na with ⟨p,q,s,hp4,hpq,hs2,ha_eq,hd_eq,ha_card⟩
 have hbc_sum : b.card+c.card=p+q:=by omega
 rw [ha_eq];rcases hsmall with hble2 | hcle2 | ⟨hble3,hcle3⟩
 · exact _bo hb hc hp4 hpq hs2 hd_eq hbc_sum hb1 hble2 h1nc
 · have hc_all2 : ∀ y ∈ c,y=2:=fun y hy => by
     have h1:=hc.1 y hy;have h2:=hcle2 y hy;have hne : y≠ 1:=fun h => h1nc (h ▸ hy);omega
   exact _bl hb hc hp4 hpq hs2 hd_eq hbc_sum hb1 hc_all2
 · by_cases hc3_0 : c.count 3=0
   · have hc_all2 : ∀ y ∈ c,y=2:=fun y hy => by
       have h1:=hc.1 y hy;have h3:=hcle3 y hy;have hne1 : y≠ 1:=fun h => h1nc (h ▸ hy);have hne3 : y≠ 3:=fun h => (Multiset.count_eq_zero.mp hc3_0) (h ▸ hy);omega
     exact _bl hb hc hp4 hpq hs2 hd_eq hbc_sum hb1 hc_all2
   · by_cases hb3_0 : b.count 3=0
     · have hble2 : ∀ x ∈ b,x≤ 2:=fun x hx => by
         have h3:=hble3 x hx;have hne3 : x≠ 3:=fun h => (Multiset.count_eq_zero.mp hb3_0) (h ▸ hx);omega
       exact _bo hb hc hp4 hpq hs2 hd_eq hbc_sum hb1 hble2 h1nc
     · by_cases hc3_1 : c.count 3=1
       · exact _c1 hb hc hp4 hpq hs2 hd_eq hbc_sum hb1 (by omega) hble3 h1nc hcle3 hc3_1
       · have hc_ge2 : ∀ y ∈ c,2≤ y:=fun y hy => by
           have h1:=hc.1 y hy;have hne : y≠ 1:=fun h => h1nc (h ▸ hy);omega
         have hb_cs:=_a7 hb.1 hble3;have hc_cs:=_a7 hc.1 hcle3;have hc1_0 : c.count 1=0:=Multiset.count_eq_zero.mpr h1nc;set b1:=b.count 1;set b2:=b.count 2;set b3:=b.count 3;set c2:=c.count 2;set c3:=c.count 3
         have hb_eq : b=Multiset.replicate b1 1+Multiset.replicate b2 2+Multiset.replicate b3 3 :=
           _bF hb.1 hble3
         have hc_eq : c=Multiset.replicate c2 2+Multiset.replicate c3 3 :=
           _bO hc_ge2 hcle3
         rw [hb_eq,hc_eq]
         by_cases hc2_0 : c2=0
         · rw [hc2_0,replicate_zero,zero_add]
           by_cases hodd_all : b2=0∧Odd p∧Odd q
           · rw [hodd_all.1,replicate_zero,add_zero]
             exact _bR hp4 hpq hs2 hodd_all.2.1 hodd_all.2.2 hb1 (by omega)
               (by omega) hd_eq (by rw [← hb.2.1];omega) (by rw [← hc.2.1];omega) (by omega)
           · exact _c8 hp4 hpq hs2 hd_eq hb1 (by omega) (by omega)
               (by rw [← hb.2.1];omega) (by rw [← hc.2.1];omega) (by omega) hodd_all
         · exact _bV hp4 hpq hs2 hd_eq hb1 (by omega) (by omega) (by omega)
             (by omega) (by omega) (by omega) (by rw [← hb.2.1];omega)
             (by rw [← hc.2.1];omega) (by omega)

private lemma h3_main :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3:=by
 intro d hd10 a b c ha hb hc ha4 hab hbc hsum hc_d hr2 h2na h3na hones hsmall _ _ _ _;rcases hones with ⟨h1b,h1nc,hb1⟩ | ⟨h1nb,h1c,hc1⟩
 · exact _c9 hd10 ha hb hc ha4 hab (le_trans hab hbc) hsum (by omega) hc_d
     hr2 h2na h3na h1b h1nc hb1 hsmall
 · have hsmall' : (∀ x ∈ c,x≤ 2)∨(∀ y ∈ b,y≤ 2) ∨
       ((∀ x ∈ c,x≤ 3)∧(∀ y ∈ b,y≤ 3)):=by
     rcases hsmall with h | h | ⟨h1,h2⟩
     · exact Or.inr (Or.inl h)
     · exact Or.inl h
     · exact Or.inr (Or.inr ⟨h2,h1⟩)
   exact _aM (_c9 hd10 ha hc hb ha4 (le_trans hab hbc) hab
     (by omega) hc_d (by omega) hr2 h2na h3na h1c h1nb hc1 hsmall')

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3

theorem OMA.solution :
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 :=
 OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3.h3_main

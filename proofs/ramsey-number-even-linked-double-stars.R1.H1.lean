import OMAReductions.R_ramsey_number_even_linked_double_stars_R1
namespace RamseyELDS
open SimpleGraph
open scoped Classical
open Finset Function Relation
abbrev _G:=SimpleGraph
abbrev _F:=Finset
lemma _dl {α} {s t:_F α} (h:Disjoint s t) {a}:a∈s->a∉t:=fun hx => Finset.disjoint_left.mp h hx
lemma _dlr {α} {s t:_F α} (h:∀ ⦃a⦄, a∈s->a∉t):Disjoint s t:=Finset.disjoint_left.mpr h
lemma _dr {α} {s t:_F α} (h:Disjoint s t) {a}:a∈t->a∉s:=fun hx => Finset.disjoint_right.mp h hx
lemma _me {α} [DecidableEq α] {a b:α} {s:_F α}:a∈s.erase b->a≠b/\a∈s:=mem_erase.mp
lemma _mer {α} [DecidableEq α] {a b:α} {s:_F α}:a≠b/\a∈s->a∈s.erase b:=mem_erase.mpr
lemma _ms {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s \ t->a∈s/\a∉t:=mem_sdiff.mp
lemma _msr {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s/\a∉t->a∈s \ t:=mem_sdiff.mpr
lemma _mi {α} [DecidableEq α] {a b:α} {s:_F α}:a∈insert b s->a=b\/a∈s:=mem_insert.mp
lemma _mio {α} [DecidableEq α] {a b:α} {s:_F α}:a∈s->a∈insert b s:=mem_insert_of_mem
lemma _mis {α} [DecidableEq α] (a:α) (s:_F α):a∈insert a s:=mem_insert_self a s
lemma _mu {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s∪t->a∈s\/a∈t:=mem_union.mp
lemma _mul {α} [DecidableEq α] {a:α} {s:_F α} (t:_F α):a∈s->a∈s∪t:=mem_union_left t
lemma _mur {α} [DecidableEq α] {a:α} (s:_F α) {t:_F α}:a∈t->a∈s∪t:=mem_union_right s
lemma _mf {α} {p:α->Prop} [DecidablePred p] {a:α} {s:_F α}:a∈s.filter p->a∈s/\p a:=mem_filter.mp
lemma _mfr {α} {p:α->Prop} [DecidablePred p] {a:α} {s:_F α}:a∈s/\p a->a∈s.filter p:=mem_filter.mpr
lemma _mn {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s∩t->a∈s/\a∈t:=mem_inter.mp
lemma _mnr {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s/\a∈t->a∈s∩t:=mem_inter.mpr
lemma _mg {α β} [DecidableEq β] {f:α->β} {s:_F α} {b:β}:b∈s.image f->∃ a∈s, f a=b:=mem_image.mp
lemma _mgo {α β} [DecidableEq β] (f:α->β) {s:_F α} {a:α}:a∈s->f a∈s.image f:=mem_image_of_mem f
lemma _ce {α} [DecidableEq α] {s:_F α} {a:α}:a∈s->(s.erase a).card=s.card - 1:=card_erase_of_mem
lemma _csd {α} [DecidableEq α] {s t:_F α}:s⊆t->(t \ s).card+s.card=t.card:=card_sdiff_add_card_eq_card
lemma _cud {α} [DecidableEq α] {s t:_F α}:Disjoint s t->(s∪t).card=s.card+t.card:=card_union_of_disjoint
lemma _esc {α} {s:_F α} {n:ℕ}:n<=s.card->∃ t⊆s, t.card=n:=exists_subset_card_eq
lemma _cp {α} {s:_F α}:0<s.card->s.Nonempty:=card_pos.mp
lemma _clc {α} {s t:_F α}:s⊆t->s.card<=t.card:=card_le_card
lemma _st {α} {s t u:_F α}:s⊆t->t⊆u->s⊆u:=Subset.trans
lemma _es {α} [DecidableEq α] (a:α) (s:_F α):s.erase a⊆s:=erase_subset a s
lemma _ss {α} [DecidableEq α] {s t:_F α}:s \ t⊆s:=sdiff_subset
lemma _cii {α β} [DecidableEq β] (s:_F α) {f:α->β}:Injective f->(s.image f).card=s.card:=card_image_of_injective s
lemma _cin {α} [DecidableEq α] {a:α} {s:_F α}:a∉s->(insert a s).card=s.card+1:=card_insert_of_notMem
def _fe {α:Sort*}:False->α:=False.elim
lemma _fx {n} {a b:Fin n}:a.val=b.val->a=b:=Fin.ext
lemma _nm {a b:ℕ}:a<b->a%b=a:=Nat.mod_eq_of_lt
lemma _nl (a:ℕ) {b:ℕ}:0<b->a%b<b:=Nat.mod_lt a
lemma _la {α} {a:α} {s t:List α}:a∈s++t->a∈s\/a∈t:=List.mem_append.mp
lemma _lc {α} {a b:α} {l:List α}:a∈b::l->a=b\/a∈l:=List.mem_cons.mp
lemma _lf {α} [DecidableEq α] {a:α} {l:List α}:a∈l->a∈l.toFinset:=List.mem_toFinset.mpr
lemma _lfp {α} [DecidableEq α] {a:α} {l:List α}:a∈l.toFinset->a∈l:=List.mem_toFinset.mp
lemma _lg {α} {l:List α} {n:ℕ} (h:n<l.length):l[n]'h∈l:=List.getElem_mem h
lemma _cv {n} {a b:Fin n}:a=b->a.val=b.val:=congrArg Fin.val
lemma _isi {α β} [DecidableEq β] {f:α->β} {s:_F α} {t:_F β}:(∀ x∈s, f x∈t)->s.image f⊆t:=image_subset_iff.mpr
lemma _us {α} [DecidableEq α] {s t u:_F α}:s⊆u->t⊆u->s∪t⊆u:=union_subset
lemma _fs {α} (p:α->Prop) [DecidablePred p] (s:_F α):s.filter p⊆s:=filter_subset p s
lemma _sls {α β} [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β] {s:_F α} {f g:α->β}:(∀ i∈s, f i<=g i)->∑ i∈s, f i<=∑ i∈s, g i:=sum_le_sum
noncomputable def _fi {α} {s:_F α} {n:ℕ} (h:s.card=n):Fin n ≃ s:=(Fintype.equivFinOfCardEq (by simp[h])).symm
lemma _dn {c:Prop} [Decidable c] {α:Sort*} {t:c->α} {e:¬c->α} (h:¬c):dite c t e=e h:=dif_neg h
lemma _dp {c:Prop} [Decidable c] {α:Sort*} {t:c->α} {e:¬c->α} (h:c):dite c t e=t h:=dif_pos h
lemma _mc {α} {a b:α} {l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma _mn0 {α} {a:α}:a∉([]:List α):=List.not_mem_nil
lemma _of {a:Prop}:(a\/False) = a:=or_false a
lemma _no {a b:Prop}:¬(a\/b)↔¬a/\¬b:=not_or
lemma _nf:(¬False) = True:=not_false_eq_true
lemma _l0 {α}:([]:List α).length=0:=List.length_nil
lemma _l1 {α} {a:α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma _nd0 {α}:([]:List α).Nodup:=List.nodup_nil
lemma _nd1 {α} {a:α} {l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma _ms0 (n:ℕ):n%n=0:=Nat.mod_self n
lemma _mv {α} [Fintype α] (a:α):a∈(univ:_F α):=mem_univ a
lemma _ip {c:Prop} [Decidable c] {α:Sort*} {t e:α} (h:c):ite c t e=t:=if_pos h
lemma _in {c:Prop} [Decidable c] {α:Sort*} {t e:α} (h:¬c):ite c t e=e:=if_neg h
lemma _ma {α} {a:α} {s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma _ms1 {α} {a b:α}:a∈[b]↔a=b:=List.mem_singleton
lemma _nf0 (n:ℕ):(List.finRange n).Nodup:=List.nodup_finRange n
lemma _tcn {α} [DecidableEq α] {l:List α}:l.Nodup->l.toFinset.card=l.length:=List.toFinset_card_of_nodup
lemma _za (n:ℕ):0+n=n:=Nat.zero_add n
lemma _am (a b:ℕ):(a+b)%b=a%b:=Nat.add_mod_right a b
lemma _mm (a b c:ℕ):(a%b+c)%b=(a+c)%b:=Nat.mod_add_mod a b c
lemma _at (a:Prop):(a/\True) = a:=and_true a
lemma _ta (a:Prop):(True/\a) = a:=true_and a
lemma _sx {α} {p:α->Prop} {a b:Subtype p}:a.1=b.1->a=b:=Subtype.ext
lemma _me0 {α} [DecidableEq α] {a b:α} {s:_F α}:a∈s.erase b↔a≠b/\a∈s:=mem_erase
lemma _ms2 {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s \ t↔a∈s/\a∉t:=mem_sdiff
lemma _mf0 {α} {p:α->Prop} [DecidablePred p] {a:α} {s:_F α}:a∈s.filter p↔a∈s/\p a:=mem_filter
lemma _mn1 {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s∩t↔a∈s/\a∈t:=mem_inter
lemma _mi0 {α} [DecidableEq α] {a b:α} {s:_F α}:a∈insert b s↔a=b\/a∈s:=mem_insert
lemma _mu0 {α} [DecidableEq α] {a:α} {s t:_F α}:a∈s∪t↔a∈s\/a∈t:=mem_union
lemma _gm {α β} {f:α->β} {l:List α} {i:ℕ} (h:i<(l.map f).length):(l.map f)[i]'h=f (l[i]'(by simpa using h)):=by simp
lemma _vc {n m:ℕ} (h:n=m) (i:Fin n):(Fin.cast h i).val=i.val:=Fin.val_cast h i
lemma _mm0 {α β} {f:α->β} {l:List α} {b:β}:b∈l.map f↔∃ a∈l, f a=b:=List.mem_map
lemma _la0 {α} {s t:List α}:(s++t).length=s.length+t.length:=List.length_append
lemma _cil {α} [DecidableEq α] (a:α) (s:_F α):(insert a s).card<=s.card+1:=card_insert_le a s
lemma _is {α} [DecidableEq α] {a:α} {s t:_F α}:a∈t->s⊆t->insert a s⊆t:=insert_subset
lemma _isl {α} [DecidableEq α] {s₁ s₂:_F α}:s₁∩s₂⊆s₁:=inter_subset_left
lemma _isr {α} [DecidableEq α] {s₁ s₂:_F α}:s₁∩s₂⊆s₂:=inter_subset_right
lemma _sad {α β} [AddCommMonoid β] {s:_F α} {f g:α->β}:∑ x∈s, (f x+g x)=∑ x∈s, f x+∑ x∈s, g x:=sum_add_distrib
lemma _ese {α} [DecidableEq α] (a:α) {s t:_F α}:s⊆t->s.erase a⊆t.erase a:=erase_subset_erase a
lemma _dil {α} [DecidableEq α] {a:α} {s t:_F α}:Disjoint (insert a s) t↔a∉t/\Disjoint s t:=disjoint_insert_left
lemma _dir {α} [DecidableEq α] {a:α} {s t:_F α}:Disjoint s (insert a t)↔a∉s/\Disjoint s t:=disjoint_insert_right
lemma _dul {α} [DecidableEq α] {s t u:_F α}:Disjoint (s∪t) u↔Disjoint s u/\Disjoint t u:=disjoint_union_left
lemma _dur {α} [DecidableEq α] {s t u:_F α}:Disjoint s (t∪u)↔Disjoint s t/\Disjoint s u:=disjoint_union_right
lemma _ssi {α} {a:α} {s:_F α}:{a}⊆s↔a∈s:=singleton_subset_iff
lemma _mtf {α} [DecidableEq α] {a:α} {l:List α}:a∈l.toFinset↔a∈l:=List.mem_toFinset
lemma _fcf (n:ℕ):Fintype.card (Fin n)=n:=Fintype.card_fin n
lemma _sc {α β} [AddCommMonoid β] (s:_F α) (b:β):∑ _∈s, b=s.card • b:=sum_const b
lemma _gz {α} {a:α} {l:List α} (h:0<(a::l).length):(a::l)[0]'h=a:=rfl
lemma _gs {α} (a:α) (l:List α) (i:ℕ) (h:i+1<(a::l).length):(a::l)[i+1]'h=l[i]'(by simpa using h):=rfl
lemma _lr {α} (l:List α):l.reverse.length=l.length:=List.length_reverse
lemma _ld {α} (n:ℕ) (l:List α):(l.drop n).length=l.length - n:=List.length_drop
lemma _ccu {α} [Fintype α]:(univ:_F α).card=Fintype.card α:=card_univ
lemma _cfl {α} (p:α->Prop) [DecidablePred p] (s:_F α):(s.filter p).card=∑ a∈s, if p a then 1 else 0:=card_filter p s
lemma _eqc {α} {s t:_F α}:s⊆t->t.card<=s.card->s=t:=eq_of_subset_of_card_le
lemma _sm (a b:ℕ):a • b=a*b:=smul_eq_mul a b
lemma _alr {a b:ℕ}:a<=b->∀ c, a+c<=b+c:=Nat.add_le_add_right
lemma _sc2 {α β} [AddCommMonoid β] {s t:_F α} {f g:α->β}:s=t->(∀ x∈t, f x=g x)->∑ x∈s, f x=∑ x∈t, g x:=sum_congr
lemma _cme {α} [DecidableEq α] {s:_F α} {a:α}:a∉s->s.erase a=s:=erase_eq_of_notMem
lemma _cil2 {α β} [DecidableEq β] {s:_F α} {f:α->β}:(s.image f).card<=s.card:=card_image_le
lemma _cfn (n:ℕ):(univ:_F (Fin n)).card=n:=card_fin n
lemma _nme {α} [DecidableEq α] (a:α) (s:_F α):a∉s.erase a:=notMem_erase a s
lemma _su {α} [Fintype α] (s:_F α):s⊆univ:=subset_univ s
lemma _ie {α} [DecidableEq α] {s:_F α} {a:α}:a∈s->insert a (s.erase a)=s:=insert_erase
lemma _mfr0 {n:ℕ} (a:Fin n):a∈List.finRange n:=List.mem_finRange a
lemma _am0 (a b n:ℕ):(a+b)%n=(a%n+b%n)%n:=Nat.add_mod a b n
lemma _mm1 (a n:ℕ):a%n%n=a%n:=Nat.mod_mod a n
lemma _fsf {α} (p:α->Prop) [DecidablePred p] {s t:_F α}:s⊆t->s.filter p⊆t.filter p:=filter_subset_filter p
lemma _mg0 {α β} [DecidableEq β] {f:α->β} {s:_F α} {b:β}:b∈s.image f↔∃ a∈s, f a=b:=mem_image
lemma _ms3 {α} [DecidableEq α] {a b:α}:a∈({b}:_F α)↔a=b:=mem_singleton
lemma _olc {α} {s:_F α}:1<s.card↔∃ a∈s, ∃ b∈s, a≠b:=one_lt_card
lemma _mr {α} {a:α} {l:List α}:a∈l.reverse↔a∈l:=List.mem_reverse
lemma _cp0 {α} {s:_F α}:0<s.card↔s.Nonempty:=card_pos
lemma _lt0 {α} [Preorder α] {a b c:α}:a<=b->b<=c->a<=c:=le_trans
lemma _sz (n:ℕ):n - 0=n:=Nat.sub_zero n
lemma _cui {α} [DecidableEq α] (s t:_F α):(s∪t).card+(s∩t).card=s.card+t.card:=card_union_add_card_inter s t
section BasicPlain
variable {V:Type*}
noncomputable def _2 (G:_G V) (S:_F V) (u:V):_F V :=
 S.filter (G.Adj u)
noncomputable def _0 (G:_G V) (S:_F V) (u:V):ℕ :=
 (_2 G S u).card
lemma _1 {G:_G V} {S:_F V} {u v:V} : v∈_2 G S u↔v∈S/\G.Adj u v:=by simp[_2]
lemma _4 {G:_G V} {S:_F V} {u:V} : _2 G S u⊆S :=
 _fs _ _
lemma _o {G:_G V} {S:_F V} {u:V} : u∉_2 G S u:=by simp[_2]
lemma _0H {G:_G V} {S T:_F V} {u:V} (h:S⊆T) : _2 G S u⊆_2 G T u :=
 _fsf _ h
lemma _Y {G:_G V} {S T:_F V} {u:V} (h:S⊆T) : _0 G S u<=_0 G T u :=
 _clc (_0H h)
lemma _0m {G:_G V} {S:_F V} {u:V} : _0 G S u<=S.card :=
 _clc _4
lemma _L (G:_G V) (A B:_F V) : ∑ a∈A,_0 G B a=∑ b∈B,_0 G A b:=by
 simp only[_0,_2,_cfl];rw[sum_comm];refine _sc2 rfl fun b _=>_sc2 rfl fun a _=>?_
 by_cases h : G.Adj a b
 . simp[h,h.symm]
 . have h':¬ G.Adj b a:=fun q=>h q.symm;simp[h,h']
lemma _0C (G:_G V) (S:_F V) (u:V) : _0 Gᶜᶜ S u=_0 G S u:=by simp[_0,_2]
lemma _3 {S:_F V} (h:2<=S.card) : ∃ a∈S,∃ b∈S,a≠b:=by
 obtain ⟨a,z,b,w,q⟩:=Finset.one_lt_card.mp (by omega:1<S.card);exact ⟨a,z,b,w,q⟩
def _E (G:_G V) (n m p:ℕ):Prop :=
 ∃ (hp:1<=p) (P:Fin (2*p)->V) (L0 L1:_F V),
  Injective P /\
  (∀ (i:ℕ) (hi:i+1<2*p),G.Adj (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) /\
  n<=L0.card /\
  m<=L1.card /\
  Disjoint L0 L1 /\
  (∀ i,P i∉L0) /\
  (∀ i,P i∉L1) /\
  (∀ x∈L0,G.Adj (P ⟨0,by omega⟩) x) /\
  (∀ y∈L1,G.Adj (P ⟨2*p - 1,by omega⟩) y)
def _M (G:_G V) (n m p:ℕ):Prop :=
 _E G n m p\/_E Gᶜ n m p
lemma _E.mono {G:_G V} {n n' m m' p:ℕ} (h:_E G n m p) (o:n'<=n) (hm:m'<=m) : _E G n' m' p:=by
 rcases h with ⟨hp,P,L0,L1,w,f,r,q,d,l,z,g,e⟩;exact ⟨hp,P,L0,L1,w,f,_lt0 o r,_lt0 hm q,d,l,z,g,e⟩
lemma _E.symm {G:_G V} {n m p:ℕ} (h:_E G n m p):_E G m n p:=by
 rcases h with ⟨hp,P,L0,L1,hP,r,l,o,q,g,f,h0,h1⟩;let Q:Fin (2*p)->V:=fun i=>P ⟨2*p - 1 - i.val,by omega⟩;refine ⟨hp,Q,L1,L0,?_,?_,o,l,q.symm,?_,?_,?_,?_⟩
 . intro i j e
   have:=hP e
   ext;simp only[Fin.mk.injEq] at this;omega
 . intro i hi;have z:(2*p - 1 - (i+1))+1<2*p:=(by omega);have ha:=r (2*p - 1 - (i+1)) z
   have w:(⟨(2*p - 1 - (i+1))+1,z⟩:Fin (2*p)) =
    ⟨2*p - 1 - i,by omega⟩:=by ext;simp;omega
   rw[w] at ha;exact ha.symm
 . intro i;exact f _
 . intro i;exact g _
 . intro y hy;have w:(⟨2*p - 1 - 0,by omega⟩:Fin (2*p))=⟨2*p - 1,by omega⟩:=by ext;simp
   simpa[Q,w] using h1 y hy
 . intro x d;have w:(⟨2*p - 1 - (2*p - 1),by omega⟩:Fin (2*p))=⟨0,by omega⟩:=by ext;simp
   simpa[Q,w] using h0 x d
lemma _M.of_compl {G:_G V} {n m p:ℕ} (h:_M Gᶜ n m p):_M G n m p:=by
 rcases h with q|z
 . exact Or.inr q
 . rw[compl_compl] at z;exact Or.inl z
lemma _M.symm {G:_G V} {n m p:ℕ} (h:_M G n m p):_M G m n p :=
 h.elim (fun h1=>Or.inl h1.symm) (fun h2=>Or.inr h2.symm)
lemma _E.to_isContained {G:_G V} {n m p:ℕ} (h:_E G n m p):OMA.S_ramsey_number_even_linked_double_stars.evenLinkedDoubleStar n m p ⊑ G:=by
 rcases h with ⟨hp,P,L0,L1,hP,q2,q7,q6,e,q4,q5,h0,h1⟩;obtain ⟨S0,q,g⟩:=_esc q7;obtain ⟨S1,w,l⟩:=_esc q6;let e0:Fin n ≃ S0:=_fi g;let e1:Fin m ≃ S1:=_fi l
 let f:Fin (2*p) ⊕ (Fin n ⊕ Fin m)->V:=fun x =>
  match x with
  |.inl i=>P i
  |.inr (.inl a)=>(e0 a).1
  |.inr (.inr b)=>(e1 b).1
 have q0:Injective f:=by
  intro x y r;rcases x with i|(a|b)<;>rcases y with j|(a'|b')
  . exact congrArg Sum.inl (hP r)
  . exfalso;change P i=(e0 a').1 at r;exact q4 i (q (r▸(e0 a').2))
  . exfalso;change P i=(e1 b').1 at r;exact q5 i (w (r▸(e1 b').2))
  . exfalso;change (e0 a).1=P j at r;exact q4 j (q (r.symm▸(e0 a).2))
  . change (e0 a).1=(e0 a').1 at r;exact congrArg (fun z=>Sum.inr (Sum.inl z)) (e0.injective (_sx r))
  . exfalso;change (e0 a).1=(e1 b').1 at r;exact _dl e (q (e0 a).2) (w (r▸(e1 b').2))
  . exfalso;change (e1 b).1=P j at r;exact q5 j (w (r.symm▸(e1 b).2))
  . exfalso;change (e1 b).1=(e0 a').1 at r;exact _dl e (q (r▸(e0 a').2)) (w (e1 b).2)
  . change (e1 b).1=(e1 b').1 at r;exact congrArg (fun z=>Sum.inr (Sum.inr z)) (e1.injective (_sx r))
 have d:∀ u v,(OMA.S_ramsey_number_even_linked_double_stars.evenLinkedDoubleStar n m p).Adj u v->G.Adj (f u) (f v):=by
  intro u v huv;rw[OMA.S_ramsey_number_even_linked_double_stars.evenLinkedDoubleStar,SimpleGraph.fromRel_adj] at huv
  have q1:∀ x y,(match x,y with
   |Sum.inl i,Sum.inl j=>(pathGraph (2*p)).Adj i j
   |Sum.inl i,Sum.inr (Sum.inl _)=>i.val=0
   |Sum.inl i,Sum.inr (Sum.inr _)=>i.val+1=2*p
   |_,_=>False)->G.Adj (f x) (f y):=by
   intro x y hr;rcases x with i|(a|b)<;>rcases y with j|(a'|b')
   . dsimp only at hr;rw[pathGraph_adj] at hr;rcases hr with h1'|h2'
     . have hi:i.val+1<2*p:=(by omega);have q3:j=⟨i.val+1,hi⟩:=_fx (by dsimp;omega);rw[q3];simpa[f] using q2 i.val hi
     . have hj:j.val+1<2*p:=(by omega);have o:i=⟨j.val+1,hj⟩:=_fx (by dsimp;omega);rw[o];exact (by simpa[f] using q2 j.val hj:G.Adj (P j) (P ⟨j.val+1,hj⟩)).symm
   . dsimp only at hr;have o:i=⟨0,by omega⟩:=_fx hr;rw[o];exact h0 (e0 a').1 (q (e0 a').2)
   . dsimp only at hr;have o:i=⟨2*p - 1,by omega⟩:=_fx (by dsimp;omega);rw[o];exact h1 (e1 b').1 (w (e1 b').2)
   . exact _fe hr
   . exact _fe hr
   . exact _fe hr
   . exact _fe hr
   . exact _fe hr
   . exact _fe hr
  rcases huv.2 with r|q8
  . exact q1 u v r
  . exact (q1 v u q8).symm
 exact ⟨⟨⟨f,fun {u v} h=>d u v h⟩,q0⟩⟩
lemma _07 {G:_G V} {n m:ℕ} {v0 v1 v2 v3:V} {L0 L1:_F V} (q4:v0≠v1) (q2:v0≠v2) (q1:v0≠v3) (q3:v1≠v2) (q0:v1≠v3) (d:v2≠v3) (qb:G.Adj v0 v1) (q6:G.Adj v1 v2) (q5:G.Adj v2 v3) (qa:n<=L0.card) (q7:m<=L1.card) (z:Disjoint L0 L1) (o:v0∉L0) (r:v1∉L0) (g:v2∉L0) (l:v3∉L0) (w:v0∉L1) (e:v1∉L1) (h:v2∉L1) (f:v3∉L1) (q9:∀ x∈L0,G.Adj v0 x) (q8:∀ y∈L1,G.Adj v3 y) : _E G n m 2:=by
 let P:Fin (2*2)->V:=fun i =>
  match i.val with
  |0=>v0
  |1=>v1
  |2=>v2
  |_=>v3
 refine ⟨by omega,P,L0,L1,?_,?_,qa,q7,z,?_,?_,?_,?_⟩
 . intro i j q;rcases i with ⟨i,hi⟩;rcases j with ⟨j,hj⟩
   interval_cases i<;>interval_cases j<;>simp[P] at q ⊢ <;>
    first|rfl|exact _fe (q4 q)|exact _fe (q2 q)|exact _fe (q1 q)|exact _fe (q3 q)|exact _fe (q0 q)|exact _fe (d q)|exact _fe (q4 q.symm)|exact _fe (q2 q.symm)|exact _fe (q1 q.symm)|exact _fe (q3 q.symm)|exact _fe (q0 q.symm)|exact _fe (d q.symm)
 . intro i hi;have hi':i<3:=by omega
   interval_cases i<;>simp[P,qb,q6,q5]
 . intro ⟨i,hi⟩;interval_cases i<;>simp[P,o,r,g,l]
 . intro ⟨i,hi⟩;interval_cases i<;>simp[P,w,e,h,f]
 . simpa[P] using q9
 . simpa[P] using q8
lemma _7 {G:_G V} {n m:ℕ} {v0 v1 v2 v3 v4 v5:V} {L0 L1:_F V} (g:([v0,v1,v2,v3,v4,v5]:List V).Nodup) (q3:G.Adj v0 v1) (l:G.Adj v1 v2) (o:G.Adj v2 v3) (q2:G.Adj v3 v4) (q0:G.Adj v4 v5) (d:n<=L0.card) (h:m<=L1.card) (q:Disjoint L0 L1) (w:∀ x∈([v0,v1,v2,v3,v4,v5]:List V),x∉L0) (z:∀ x∈([v0,v1,v2,v3,v4,v5]:List V),x∉L1) (f:∀ x∈L0,G.Adj v0 x) (e:∀ y∈L1,G.Adj v5 y) : _E G n m 3:=by
 let L:List V:=[v0,v1,v2,v3,v4,v5];let P:Fin (2*3)->V:=fun i=>L[i.val]'(by simp[L]);refine ⟨by omega,P,L0,L1,?_,?_,d,h,q,?_,?_,?_,?_⟩
 . intro i j q1
   have r:(⟨i.val,by simp[L]⟩:Fin L.length)=⟨j.val,by simp[L]⟩ :=
    (List.nodup_iff_injective_getElem.mp g) q1
   exact _fx (by simpa using _cv r)
 . intro i hi;have hi':i<5:=by omega
   interval_cases i<;>simp[P,L,q3,l,o,q2,q0]
 . intro i;exact w (P i) (_lg _)
 . intro i;exact z (P i) (_lg _)
 . simpa[P,L] using f
 . simpa[P,L] using e
def _0v (G:_G V) (S:_F V) (t m:ℕ):Prop :=
 ∃ (ht:1<=t) (P:Fin t->V) (L:_F V),
  Injective P /\
  (∀ i,P i∈S) /\
  (∀ (i:ℕ) (hi:i+1<t),G.Adj (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) /\
  L⊆S /\
  m<=L.card /\
  (∀ i,P i∉L) /\
  (∀ x∈L,G.Adj (P ⟨0,by omega⟩) x)
def _c (G:_G V) (s t:ℕ):Prop :=
 ∃ (u v:V) (A B:_F V),
  u≠v/\Disjoint A B/\u∉A/\u∉B/\v∉A/\v∉B /\
  A.card=s/\B.card=t /\
  (∀ a∈A,G.Adj u a)/\(∀ b∈B,G.Adj v b)
lemma _c.symm {G:_G V} {s t:ℕ} (h:_c G s t):_c G t s:=by
 rcases h with ⟨u,v,A,B,huv,q,huA,huB,hvA,hvB,w,z,r,o⟩;exact ⟨v,u,B,A,huv.symm,q.symm,hvB,hvA,huB,huA,z,w,o,r⟩
lemma _c.mono {G:_G V} {s s' t t':ℕ} (h:_c G s t) (hs:s'<=s) (ht:t'<=t) : _c G s' t':=by
 rcases h with ⟨u,v,A,B,huv,o,huA,huB,hvA,hvB,hA,hB,g,l⟩;obtain ⟨A',q,r⟩:=_esc (by omega:s'<=A.card);obtain ⟨B',z,w⟩:=_esc (by omega:t'<=B.card);exact ⟨u,v,A',B',huv,o.mono q z,fun h=>huA (q h),fun h=>huB (z h),fun h=>hvA (q h),fun h=>hvB (z h),r,w,fun a h=>g a (q h),fun b h=>l b (z h)⟩
end BasicPlain
section BasicDecEq
variable {V:Type*}
lemma _0E {G:_G V} {S:_F V} {u:V} : _2 G S u⊆S.erase u:=by
 intro v q;rw[_1] at q;exact _mer ⟨(G.ne_of_adj q.2).symm,q.1⟩
lemma _0Q {G:_G V} {S:_F V} {u:V} : _2 Gᶜ S u=(S.erase u) \ _2 G S u:=by
 ext v;simp only[_1,_ms2,_me0,compl_adj];constructor
 . rintro ⟨w,hne,q⟩;exact ⟨⟨hne.symm,w⟩,fun h=>q h.2⟩
 . rintro ⟨⟨hne,w⟩,q⟩;exact ⟨w,hne.symm,fun z=>q ⟨w,z⟩⟩
lemma _00 {G:_G V} {S:_F V} {u:V} : _0 G S u+_0 Gᶜ S u=(S.erase u).card:=by
 unfold _0;rw[_0Q,add_comm];exact _csd _0E
lemma _5 {G:_G V} {S:_F V} {u:V} (q:u∉S) : _0 G S u+_0 Gᶜ S u=S.card:=by rw[_00,_cme q]
lemma _C {G:_G V} {S:_F V} {u:V} (q:u∈S) : _0 G S u+_0 Gᶜ S u=S.card - 1:=by rw[_00,_ce q]
lemma _q {G:_G V} {S T:_F V} {u:V} : _0 G S u<=_0 G (S \ T) u+T.card:=by
 have q:_2 G S u⊆_2 G (S \ T) u∪T:=by
  intro v w;rw[_1] at w
  by_cases z : v∈T
  . exact _mur _ z
  . exact _mul _ (_1.mpr ⟨_msr ⟨w.1,z⟩,w.2⟩)
 calc _0 G S u<=(_2 G (S \ T) u∪T).card:=_clc q
   _ <=_0 G (S \ T) u+T.card:=Finset.card_union_le _ _
lemma _d {G:_G V} {S T:_F V} {u:V} (h:Disjoint S T) : _0 G (S∪T) u=_0 G S u+_0 G T u:=by
 unfold _0 _2;rw[Finset.filter_union,_cud];exact h.mono (_fs _ _) (_fs _ _)
lemma _H {S:_F V} (h:3<=S.card) : ∃ a∈S,∃ b∈S,∃ c∈S,a≠b/\a≠c/\b≠c:=by
 obtain ⟨a,r⟩:=_cp (by omega:0<S.card);have w:2<=(S.erase a).card:=by rw[_ce r];omega
 obtain ⟨b,o,c,z,q⟩:=_3 w;rw[_me0] at o z;exact ⟨a,r,b,o.2,c,z.2,o.1.symm,z.1.symm,q⟩
lemma _P {G:_G V} {S:_F V} {s:ℕ} (q7:∀ v∈S,s<=_0 G S v) {z:V} (hz:z∈S) : ∃ P:Fin (s+1)->V, P ⟨0,by omega⟩=z /\ Injective P /\ (∀ i,P i∈S) /\ (∀ (i:ℕ) (hi:i+1<s+1),G.Adj (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)):=by
 suffices h:∀ k ≤ s,∃ P:Fin (k+1)->V,
  P ⟨0,by omega⟩=z /\
  Injective P /\
  (∀ i,P i∈S) /\
  (∀ (i:ℕ) (hi:i+1<k+1),G.Adj (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) from
  h s le_rfl
 intro k
 induction k with
 |zero =>
  intro _;refine ⟨fun _=>z,rfl,?_,fun _=>hz,fun i hi=>by omega⟩;intro a b _;exact _fx (by omega)
 |succ k ih =>
  intro hk;obtain ⟨P,qb,f,q9,q1⟩:=ih (by omega);let e:_F V:=univ.image P;have q6:e.card=k+1:=(by rw[_cii _ f,_cfn]);let q:V:=P ⟨k,by omega⟩;have d:q∈S:=q9 ⟨k,by omega⟩;have q4:s<=_0 G S q:=q7 q d
  have hne:(_2 G S q \ e).Nonempty:=by
   apply _cp
   have q8:_2 G S q⊆(_2 G S q \ e)∪(e.erase q):=by
    intro w hw
    by_cases g : w∈e
    . refine _mur _ (_mer ⟨?_,g⟩);intro q3;subst q3;exact _o hw
    . exact _mul _ (_msr ⟨hw,g⟩)
   have qa:=_lt0 (_clc q8) (Finset.card_union_le _ _);have o:q∈e:=_mgo P (_mv _);have q5:(e.erase q).card=k:=by rw[_ce o,q6];omega
   unfold _0 at q4;omega
  obtain ⟨w,hw⟩:=hne;rw[_ms2,_1] at hw;have r:∀ i:Fin (k+1),P i≠w:=by intro i q3;exact hw.2 (Finset.mem_image.mpr ⟨i,_mv _,q3⟩)
  let Q:Fin (k+2)->V:=fun i =>
   if l:i.val<k+1 then P ⟨i.val,l⟩ else w
  refine ⟨Q,?_,?_,?_,?_⟩
  . show (if l:0<k+1 then P ⟨0,l⟩ else w)=z;rw[_dp (Nat.zero_lt_succ k)];exact qb
  . intro i j q0
    by_cases hi : i.val<k+1<;>by_cases hj : j.val<k+1
    . simp only[Q,hi,hj,↓reduceDIte] at q0
      have:=f q0;exact _fx (by simpa using _cv this)
    . simp only[Q,hi,hj,↓reduceDIte] at q0;exact _fe (r ⟨i.val,hi⟩ q0)
    . simp only[Q,hi,hj,↓reduceDIte] at q0;exact _fe (r ⟨j.val,hj⟩ q0.symm)
    . exact _fx (by omega)
  . intro i;dsimp only[Q]
    split_ifs with hi
    . exact q9 ⟨i.val,hi⟩
    . exact hw.1.1
  . intro i hi;dsimp only[Q]
    by_cases l : i+1<k+1
    . have hlt':i<k+1:=(by omega);rw[_dp hlt',_dp l];exact q1 i l
    . have qc:i=k:=(by omega);have q2:i<k+1:=(by omega);rw[_dp q2,_dn l];have q3:(⟨i,q2⟩:Fin (k+1))=⟨k,by omega⟩:=_fx qc;rw[q3];exact hw.1.2
lemma _0a {G:_G V} {S:_F V} {t m:ℕ} (ht:2<=t) (qA:t<=m+2) (r:S.card*(m+t - 2)<∑ v∈S,_0 G S v) : _0v G S t m:=by
 suffices q9:∃ H:_F V,H⊆S/\H.Nonempty /\
  (∀ v∈H,t - 1<=_0 G H v) /\
  ∃ z∈H,m+t - 1<=_0 G H z by
  rcases q9 with ⟨H,qb,_,qf,z,qw,qa⟩
  obtain ⟨P,qk,q7,qs,q6⟩:=_P (G:=G) (S:=H)
   (s:=t - 1) qf qw
  let Q:Fin t->V:=fun i=>P ⟨i.val,by omega⟩;let q2:_F V:=univ.image Q
  have g:Injective Q:=fun a b qo=>by
   have:=q7 qo;exact _fx (by simpa using _cv this)
  have q:q2.card=t:=(by rw[_cii _ g,_cfn]);let L:_F V:=_2 G H z \ q2
  have e:z∈q2:=by
   refine Finset.mem_image.mpr ⟨⟨0,by omega⟩,_mv _,?_⟩;simpa[Q] using qk
  have q0:m<=L.card:=by
   have qg:_2 G H z⊆L∪(q2.erase z):=by
    intro w hw
    by_cases ql : w∈q2
    . refine _mur _ (_mer ⟨?_,ql⟩);intro qx;subst qx;exact _o hw
    . exact _mul _ (_msr ⟨hw,ql⟩)
   have h1:=_lt0 (_clc qg) (Finset.card_union_le _ _);have h2:(q2.erase z).card=t - 1:=(by rw[_ce e,q]);unfold _0 at qa;omega
  refine ⟨by omega,Q,L,g,fun i=>qb (qs _),fun i hi=>q6 i (by omega),
   _st _ss (_st _4 qb),
   q0,fun i qq=>(_ms qq).2 (_mgo Q (_mv i)),?_⟩
  intro x hx;have qn:Q ⟨0,by omega⟩=z:=(by simpa[Q] using qk);rw[qn];exact (_1.mp (_ms hx).1).2
 revert S;intro S
 induction hcard:S.card using Nat.strong_induction_on generalizing S with
 |h N ih =>
  intro r
  by_cases q1 : ∀ v∈S,t - 1<=_0 G S v
  . have hne:S.Nonempty:=by
     apply _cp
     by_contra h0;have qp:S.card=0:=(by omega);rw[Finset.card_eq_zero.mp qp] at r;simp at r
    have qm:∃ z∈S,m+t - 1<=_0 G S z:=by
     by_contra qc;push Not at qc
     have qu:∑ v∈S,_0 G S v<=∑ _v∈S,(m+t - 2) :=
      _sls fun v hv=>by have:=qc v hv;omega
     rw[_sc,_sm,hcard] at qu;omega
    exact ⟨S,Finset.Subset.refl _,hne,q1,qm⟩
  . push Not at q1;obtain ⟨w,q5,qh⟩:=q1;let S':=S.erase w;have l:S'.card=N - 1:=(by rw[_ce q5,hcard]);have qj:0<N:=by rw[<- hcard];exact Finset.card_pos.mpr ⟨w,q5⟩
    have q3:∑ v∈S,_0 G S v=∑ v∈S',_0 G S' v+2*_0 G S w:=by
     have h1:_0 G S w+∑ v∈S',_0 G S v=∑ v∈S,_0 G S v :=
      add_sum_erase _ _ q5
     have qe:∑ v∈S',_0 G S v=∑ v∈S',_0 G S' v+_0 G S w:=by
      have qy:∀ v∈S',_0 G S v=_0 G S' v+(if G.Adj v w then 1 else 0):=by
       intro v hv;unfold _0 _2
       have q8:S.filter (G.Adj v) =
        if G.Adj v w then insert w (S'.filter (G.Adj v)) else S'.filter (G.Adj v):=by
        ext x
        by_cases o : G.Adj v w
        . simp only[o,↓reduceIte,_mf0,_mi0,_me0,S'];constructor
          . rintro ⟨d,f⟩
            by_cases qi : x=w
            . exact Or.inl qi
            . exact Or.inr ⟨⟨qi,d⟩,f⟩
          . rintro (rfl|⟨⟨_,d⟩,f⟩)
            . exact ⟨q5,o⟩
            . exact ⟨d,f⟩
        . simp only[o,↓reduceIte,_mf0,_me0,S'];constructor
          . rintro ⟨d,f⟩;refine ⟨⟨?_,d⟩,f⟩;intro rfl;exact o f
          . rintro ⟨⟨_,d⟩,f⟩;exact ⟨d,f⟩
       rw[q8]
       split_ifs with o
       . rw[_cin];simp[S']
       . simp
      rw[_sc2 rfl qy,_sad];congr 1
      have qr:_0 G S w=∑ v∈S',(if G.Adj v w then 1 else 0):=by
       unfold _0 _2;rw[_cfl,<- add_sum_erase _ _ q5];have qc:¬ G.Adj w w:=G.loopless.irrefl w;simp only[qc,↓reduceIte,zero_add];refine _sc2 rfl fun v _=>?_
       by_cases h : G.Adj w v
       . simp[h,h.symm]
       . have h':¬ G.Adj v w:=fun h2=>h h2.symm;simp[h,h']
      exact qr.symm
     omega
    have qz:2*_0 G S w<=m+t - 2:=by omega
    have hsum':(N - 1)*(m+t - 2)<∑ v∈S',_0 G S' v:=by
     have qv:N*(m+t - 2)=(N - 1)*(m+t - 2)+(m+t - 2):=by
      cases N with
      |zero=>omega
      |succ k=>simp[Nat.add_mul]
     omega
    obtain ⟨H,hHS',qd,q4,qt⟩:=ih (N - 1) (by omega) l hsum';exact ⟨H,_st hHS' (_es w S),qd,q4,qt⟩
end BasicDecEq
section DisjointStars
variable {V:Type*} [Fintype V]
lemma _6 {G:_G V} {u:V} : _0 G univ u+_0 Gᶜ univ u=Fintype.card V - 1:=by simpa using _C (G:=G) (S:=univ) (_mv u)
lemma _s {G:_G V} {s t:ℕ} {u v:V} (huv:u≠v) (hu:s<=(_2 G (univ.erase v) u).card) (hv:t<=(_2 G (univ.erase u) v).card) (q1:s+t<=(_2 G (univ.erase v) u∪_2 G (univ.erase u) v).card) : _c G s t:=by
 let Nu:=_2 G (univ.erase v) u;let Nv:=_2 G (univ.erase u) v;let A_only:=Nu \ Nv;let B_only:=Nv \ Nu;let AB:=Nu∩Nv;have q0:Nu=A_only∪AB:=(Finset.sdiff_union_inter Nu Nv).symm
 have d:Nv=B_only∪AB:=by
  have:Nv=(Nv \ Nu)∪(Nv∩Nu):=(Finset.sdiff_union_inter Nv Nu).symm;rw[Finset.inter_comm] at this;exact this
 have o:Disjoint A_only AB:=Finset.disjoint_sdiff_inter Nu Nv
 have g:Disjoint B_only AB:=by
  have:Disjoint (Nv \ Nu) (Nv∩Nu):=Finset.disjoint_sdiff_inter Nv Nu;rw[Finset.inter_comm] at this;exact this
 have w:Disjoint A_only B_only :=
  _dlr fun x qg qh=>(_ms qg).2 (_ms qh).1
 have qc:Nu.card=A_only.card+AB.card:=(by rw[q0,_cud o]);have qa:Nv.card=B_only.card+AB.card:=by rw[d,_cud g]
 have q8:(Nu∪Nv).card=A_only.card+B_only.card+AB.card:=by
  have h1:=_cui Nu Nv;change (Nu∪Nv).card+AB.card=Nu.card+Nv.card at h1;omega
 have hu':s<=Nu.card:=hu;have hv':t<=Nv.card:=hv;have hunion':s+t<=(Nu∪Nv).card:=q1;let a1:=min s A_only.card;let a2:=s - a1;let b1:=min t B_only.card;let b2:=t - b1;have qf:a1<=A_only.card:=Nat.min_le_right _ _;have qe:b1<=B_only.card:=Nat.min_le_right _ _;have qb:a2+b2<=AB.card:=(by omega);obtain ⟨A1,e,q4⟩:=_esc qf;obtain ⟨B1,f,q5⟩:=_esc qe;obtain ⟨C,q7,qd⟩:=_esc qb;obtain ⟨A2,q2,q6⟩:=_esc (by omega:a2<=C.card);let B2:=C \ A2
 have q3:B2.card=b2:=by
  have hs:=_csd q2;change B2.card+A2.card=C.card at hs;omega
 let A:=A1∪A2;let B:=B1∪B2;have q:A2⊆AB:=_st q2 q7;have z:B2⊆AB:=_st _ss q7;have r:A⊆Nu:=by rw[q0];exact Finset.union_subset_union e q
 have l:B⊆Nv:=by rw[d];exact Finset.union_subset_union f z
 have hAcard:A.card=s:=by rw[_cud (o.mono e q),q4,q6];omega
 have hBcard:B.card=t:=by rw[_cud (g.mono f z),q5,q3];omega
 have q9:Disjoint A B:=by
  refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ?_,Finset.disjoint_union_right.mpr ?_⟩
  . exact ⟨w.mono e f,o.mono e z⟩
  . exact ⟨g.symm.mono q f,Finset.disjoint_sdiff⟩
 refine ⟨u,v,A,B,huv,q9,?_,?_,?_,?_,hAcard,hBcard,?_,?_⟩
 . intro h;exact _o (r h)
 . intro h;exact (_me (_1.mp (l h)).1).1 rfl
 . intro h;exact (_me (_1.mp (r h)).1).1 rfl
 . intro h;exact _o (l h)
 . intro a ha;exact (_1.mp (r ha)).2
 . intro b hb;exact (_1.mp (l hb)).2
lemma _Z {G:_G V} {u v:V} (huv:u≠v) : (_2 Gᶜ (univ.erase v) u∪_2 Gᶜ (univ.erase u) v).card + (_2 G univ u∩_2 G univ v).card=Fintype.card V - 2:=by
 let W:=(univ.erase u).erase v
 have z:W.card=Fintype.card V - 2:=by
  rw[_ce (_mer ⟨huv.symm,_mv v⟩),_ce (_mv u),_ccu];omega
 let U:=_2 Gᶜ (univ.erase v) u∪_2 Gᶜ (univ.erase u) v;let I:=_2 G univ u∩_2 G univ v
 have r:U⊆W:=by
  intro x hx;rcases _mu hx with e|d
  . rw[_1] at e;exact _mer ⟨(_me e.1).1,_mer ⟨(Gᶜ.ne_of_adj e.2).symm,_mv x⟩⟩
  . rw[_1] at d;exact _mer ⟨(Gᶜ.ne_of_adj d.2).symm,_mer ⟨(_me d.1).1,_mv x⟩⟩
 have h:I=W \ U:=by
  ext x;simp only[I,W,U,_mn1,_ms2,_mu0,_me0,_1,_mv,_at,_ta,compl_adj];constructor
  . rintro ⟨f,g⟩;have l:x≠u:=(G.ne_of_adj f).symm;have o:x≠v:=(G.ne_of_adj g).symm;refine ⟨⟨o,l⟩,?_⟩
    rintro (⟨_,_,q⟩|⟨_,_,q⟩)
    . exact q f
    . exact q g
  . rintro ⟨⟨o,l⟩,w⟩;constructor
    . by_contra q;exact w (Or.inl ⟨o,l.symm,q⟩)
    . by_contra q;exact w (Or.inr ⟨l,o.symm,q⟩)
 change U.card+I.card=Fintype.card V - 2;rw[h,add_comm,_csd r,z]
lemma _f {G:_G V} {s t:ℕ} {u v:V} (huv:u≠v) (q:¬ G.Adj u v) (e:s<=_0 G univ u) (d:t<=_0 G univ v) (w:s+t<=_0 G univ u+_0 G (univ \ _2 G univ u) v) : _c G s t:=by
 have h1:_2 G (univ.erase v) u=_2 G univ u:=by
  ext x;simp only[_1,_me0,_mv,_at,_ta];exact ⟨fun h=>h.2,fun h=>⟨fun o=>q (o▸h),h⟩⟩
 have h2:_2 G (univ.erase u) v=_2 G univ v:=by
  ext x;simp only[_1,_me0,_mv,_at,_ta];exact ⟨fun h=>h.2,fun h=>⟨fun l=>q (l▸h).symm,h⟩⟩
 apply _s huv
 . rw[h1];exact e
 . rw[h2];exact d
 . rw[h1,h2]
   have z:Disjoint (_2 G univ u)
    (_2 G (univ \ _2 G univ u) v) :=
    _dlr fun x g f =>
     (_ms (_1.mp f).1).2 g
   have r:_2 G univ u∪_2 G (univ \ _2 G univ u) v ⊆
    _2 G univ u∪_2 G univ v :=
    Finset.union_subset_union_right (_0H (_su _))
   calc s+t<=(_2 G univ u).card +
           (_2 G (univ \ _2 G univ u) v).card:=w
     _ =(_2 G univ u∪_2 G (univ \ _2 G univ u) v).card :=
           (_cud z).symm
     _ <=(_2 G univ u∪_2 G univ v).card:=_clc r
lemma _I {G:_G V} {s t:ℕ} {u v:V} (z:G.Adj u v) (hs:s+1<=_0 G univ u) (ht:t+1<=_0 G univ v) (o:s+t+2<=_0 G univ u + _0 G (univ \ _2 G univ u) v) : _c G s t:=by
 have huv:u≠v:=G.ne_of_adj z;have h1:_2 G (univ.erase v) u=(_2 G univ u).erase v:=by ext x;simp[_1]
 have h2:_2 G (univ.erase u) v=(_2 G univ v).erase u:=by ext x;simp[_1]
 have q:v∈_2 G univ u:=_1.mpr ⟨_mv v,z⟩;have r:u∈_2 G univ v:=_1.mpr ⟨_mv u,z.symm⟩;apply _s huv
 . rw[h1,_ce q];unfold _0 at hs;omega
 . rw[h2,_ce r];unfold _0 at ht;omega
 . rw[h1,h2];let R':=(_2 G univ u).erase v;let Bv:=(_2 G (univ \ _2 G univ u) v).erase u
   have l:Disjoint R' Bv :=
    _dlr fun x d q0 =>
     (_ms (_1.mp (_me q0).2).1).2
      (_me d).2
   have e:R'∪Bv⊆(_2 G univ u).erase v∪(_2 G univ v).erase u:=by
    refine Finset.union_subset_union_right fun x hx=>?_;rw[_me0] at hx ⊢;exact ⟨hx.1,_0H (_su _) hx.2⟩
   have w:u∈_2 G (univ \ _2 G univ u) v :=
    _1.mpr ⟨_msr ⟨_mv u,_o⟩,z.symm⟩
   have g:R'.card=_0 G univ u - 1:=_ce q
   have h:Bv.card=_0 G (univ \ _2 G univ u) v - 1 :=
    _ce w
   have f:1<=_0 G (univ \ _2 G univ u) v :=
    Finset.card_pos.mpr ⟨u,w⟩
   have hsum':s+t<=R'.card+Bv.card:=by omega
   calc s+t<=R'.card+Bv.card:=hsum'
     _ =(R'∪Bv).card:=(_cud l).symm
     _ <=((_2 G univ u).erase v∪(_2 G univ v).erase u).card :=
           _clc e
lemma _V {H:_G V} {u v:V} : _0 H univ u - 1<=(_2 H (univ.erase v) u).card:=by
 have q:_2 H univ u⊆insert v (_2 H (univ.erase v) u):=by
  intro x w;by_cases z : x=v
  . exact z▸_mis _ _
  . exact _mio (_1.mpr ⟨_mer ⟨z,_mv x⟩,(_1.mp w).2⟩)
 have:=_lt0 (_clc q) (_cil _ _);unfold _0;omega
lemma _0P {H:_G V} {s t:ℕ} {u:V} (ht:1<=t) (qr:t<=s) (hN2:s+2*t<=Fintype.card V) (qs:s+t+3<=Fintype.card V) (q9:¬ _c H s t) (qg:¬ _c Hᶜ s t) (qe:s+t+1<=_0 H univ u):False:=by
 set N:=Fintype.card V;set Δ:=_0 H univ u;let R:=_2 H univ u;let B:=_2 Hᶜ univ u
 have l:univ \ R=insert u B:=by
  ext x;simp only[R,B,_ms2,_mv,_ta,_1,_mi0,compl_adj]
  by_cases q5 : x=u
  . subst q5;simp
  . simp[q5,Ne.symm q5]
 have z:∀ w∈R,_0 H univ w<=t:=by
  intro w hw
  by_contra qn;have qa:H.Adj u w:=(_1.mp hw).2
  have h1:1<=_0 H (univ \ _2 H univ u) w :=
   Finset.card_pos.mpr ⟨u,_1.mpr ⟨_msr ⟨_mv u,_o⟩,qa.symm⟩⟩
  exact q9 (_I qa (by omega) (by omega) (by omega))
 have q3:∀ v∈B,_0 H univ v<=t - 1:=by
  intro v hv
  by_contra qn;have g:Hᶜ.Adj u v:=(_1.mp hv).2;exact q9 (_f g.1 g.2 (by omega) (by omega) (by omega))
 obtain ⟨v1,o⟩:=_cp (by change 0<Δ;omega:0<R.card)
 have q:∀ v2∈R,v1≠v2 ->
  N - s - t - 1<=(_2 H univ v1∩_2 H univ v2).card:=by
  intro v2 qd hne
  by_contra qp;have ql:N - 1 - t<=_0 Hᶜ univ v1:=by have:=_6 (G:=H) (u:=v1);have:=z v1 o;omega
  have qj:N - 1 - t<=_0 Hᶜ univ v2:=by have:=_6 (G:=H) (u:=v2);have:=z v2 qd;omega
  have h1:s<=(_2 Hᶜ (univ.erase v2) v1).card:=by have:=_V (H:=Hᶜ) (u:=v1) (v:=v2);omega
  have h2:t<=(_2 Hᶜ (univ.erase v1) v2).card:=by have:=_V (H:=Hᶜ) (u:=v2) (v:=v1);omega
  have hu:=_Z (G:=H) hne;exact qg (_s hne h1 h2 (by omega))
 let S:=(_2 H univ v1).erase u
 have r:u∈_2 H univ v1 :=
  _1.mpr ⟨_mv u,(_1.mp o).2.symm⟩
 have q2:S.card<=t - 1:=by
  rw[_ce r]
  have:=z v1 o;unfold _0 at this;omega
 have d:∑ w∈S,_0 H (R.erase v1) w<=S.card*(t - 2):=by
  calc ∑ w∈S,_0 H (R.erase v1) w
     <=∑ _w∈S,(t - 2):=by
        refine _sls fun w hw=>?_;have qb:H.Adj v1 w:=(_1.mp (_me hw).2).2;have qi:w≠u:=(_me hw).1
        have q0:_2 H (R.erase v1) w⊆(_2 H univ w).erase v1:=fun x hx=>by
          rw[_1,_me0] at hx;exact _mer ⟨hx.1.1,_1.mpr ⟨_mv x,hx.2⟩⟩
        have h:v1∈_2 H univ w:=_1.mpr ⟨_mv v1,qb.symm⟩
        by_cases qc : w∈R
        . have q8:u∈(_2 H univ w).erase v1 :=
            _mer ⟨H.ne_of_adj (_1.mp o).2,_1.mpr ⟨_mv u,(_1.mp qc).2.symm⟩⟩
          have q7:_2 H (R.erase v1) w⊆((_2 H univ w).erase v1).erase u:=fun x hx=>by
            refine _mer ⟨?_,q0 hx⟩;intro q5;subst q5;exact _o (_me (_1.mp hx).1).2
          have q4:=_clc q7;rw[_ce q8,_ce h] at q4
          have:=z w qc;unfold _0 at this ⊢;omega
        . have qm:w∈B:=by
            have:w∈insert u B:=by rw[<- l];exact _msr ⟨_mv w,qc⟩
            exact (_mi this).resolve_left qi
          have q4:=_clc q0;rw[_ce h] at q4
          have:=q3 w qm;unfold _0 at this ⊢;omega
    _ =S.card*(t - 2):=by rw[_sc,_sm]
 have q6:((R.erase v1) \ S).card*(N - s - t - 2)<=∑ v2∈R.erase v1,_0 H S v2:=by
  calc ((R.erase v1) \ S).card*(N - s - t - 2)
     =∑ _v2∈(R.erase v1) \ S,(N - s - t - 2):=by rw[_sc,_sm]
    _ <=∑ v2∈(R.erase v1) \ S,_0 H S v2:=by
        refine _sls fun v2 q1=>?_;rw[_ms2,_me0] at q1;have qk:=q v2 q1.1.2 q1.1.1.symm
        have q0:(_2 H univ v1∩_2 H univ v2).erase u⊆_2 H S v2:=fun x hx=>by
          rw[_me0,_mn1] at hx;exact _1.mpr ⟨_mer ⟨hx.1,hx.2.1⟩,(_1.mp hx.2.2).2⟩
        have e:u∈_2 H univ v1∩_2 H univ v2 :=
          _mnr ⟨r,_1.mpr ⟨_mv u,(_1.mp q1.1.2).2.symm⟩⟩
        have q4:=_clc q0;rw[_ce e] at q4;unfold _0;omega
    _ <=∑ v2∈R.erase v1,_0 H S v2:=Finset.sum_le_sum_of_subset _ss
 have qh:=_L H (R.erase v1) S
 have f:s+1<=((R.erase v1) \ S).card:=by
  have h1:(R.erase v1).card=Δ - 1:=_ce o;have h2:=Finset.card_sdiff_add_card_inter (R.erase v1) S;have h3:((R.erase v1)∩S).card<=S.card:=_clc _isr;omega
 by_cases qq : t=1
 . obtain ⟨v2,q1⟩:=_cp (by rw[_ce o];change 0<Δ - 1;omega:0<(R.erase v1).card);rw[_me0] at q1;have qk:=q v2 q1.2 q1.1.symm
   have q4:(_2 H univ v1∩_2 H univ v2).card<=_0 H univ v1 :=
    _clc _isl
   have:=z v1 o;omega
 . by_cases qo : t=2
   . have h2:t - 2=0:=(by omega);rw[h2,mul_zero] at d
     have h3:(s+1)*1<=((R.erase v1) \ S).card*(N - s - t - 2) :=
      Nat.mul_le_mul f (by omega)
     omega
   . have qf:1<=t - 2:=by omega
     have h1:(s+1)*(t - 2)<=((R.erase v1) \ S).card*(N - s - t - 2) :=
      Nat.mul_le_mul f (by omega)
     have h2:S.card*(t - 2)<=(t - 1)*(t - 2):=Nat.mul_le_mul_right _ q2;have h4:s+1<=t - 1:=Nat.le_of_mul_le_mul_right (by omega) qf;omega
lemma _0M {H:_G V} {s t:ℕ} {u:V} (ht:1<=t) (qv:t<=s) (hN2:s+2*t<=Fintype.card V) (qw:s+t+3<=Fintype.card V) (q6:¬ _c H s t) (q8:¬ _c Hᶜ s t) (q0:∀ v:V,_0 H univ v<=_0 H univ u /\ _0 Hᶜ univ v<=_0 H univ u) (qh:_0 H univ u=s+t):False:=by
 set N:=Fintype.card V;let R:=_2 H univ u;let B:=_2 Hᶜ univ u
 have hBcard:B.card=N - 1 - (s+t):=by
  have:=_6 (G:=H) (u:=u);change _0 H univ u+B.card=N - 1 at this;omega
 have l:univ \ R=insert u B:=by
  ext x;simp only[R,B,_ms2,_mv,_ta,_1,_mi0,compl_adj]
  by_cases qb : x=u
  . subst qb;simp
  . simp[qb,Ne.symm qb]
 have f:∀ v∈B,_0 H univ v<=t - 1:=by
  intro v hv
  by_contra qp;have g:Hᶜ.Adj u v:=(_1.mp hv).2;exact q6 (_f g.1 g.2 (by omega) (by omega) (by omega))
 obtain ⟨v0,o⟩:=_cp (by omega:0<B.card)
 have qk:N=s+2*t:=by
  have h1:=_6 (G:=H) (u:=v0);have h2:=f v0 o;have h3:=(q0 v0).2;omega
 have qu:3<=t:=(by omega);have q4:B.card=t - 1:=by omega
 have q:∀ v∈B,_0 H univ v=t - 1/\_0 Hᶜ univ v=s+t:=by
  intro v hv;have h1:=_6 (G:=H) (u:=v);have h2:=f v hv;have h3:=(q0 v).2;omega
 have z:∀ v∈B,∀ w,H.Adj v w->_0 H univ w=s+t:=by
  intro v hv w q2
  have qr:_0 Hᶜ univ w<=t - 1:=by
   by_contra qp;have qq:_0 Hᶜ univ v=s+t:=(q v hv).2;exact q8 (_f (G:=Hᶜ) (H.ne_of_adj q2) (fun h=>h.2 q2) (by omega) (by omega) (by omega))
  have h1:=_6 (G:=H) (u:=w);have h2:=(q0 w).1;omega
 have r:∀ v∈B,_2 H univ v⊆R:=by
  intro v hv w hw;have q2:H.Adj v w:=(_1.mp hw).2;have qs:=z v hv w q2
  by_contra qn;have d:w∈insert u B:=by rw[<- l];exact _msr ⟨_mv w,qn⟩
  rcases _mi d with rfl|qo
  . exact (_1.mp hv).2.2 q2.symm
  . have:=(q w qo).1;omega
 have q5:∀ v1∈B,∀ v2∈B,_2 H univ v1=_2 H univ v2:=by
  intro v1 ql v2 qm
  by_cases hne : v1=v2
  . rw[hne]
  . have h1:s<=(_2 Hᶜ (univ.erase v2) v1).card:=by
     have:=_V (H:=Hᶜ) (u:=v1) (v:=v2)
     have:=(q v1 ql).2;omega
    have h2:t<=(_2 Hᶜ (univ.erase v1) v2).card:=by
     have:=_V (H:=Hᶜ) (u:=v2) (v:=v1)
     have:=(q v2 qm).2;omega
    have qg:t - 1<=(_2 H univ v1∩_2 H univ v2).card:=by
     by_contra qt;have hu:=_Z (G:=H) hne;exact q8 (_s hne h1 h2 (by omega))
    have qf:(_2 H univ v1).card=t - 1:=(q v1 ql).1;have qi:(_2 H univ v2).card=t - 1:=(q v2 qm).1
    have qd:_2 H univ v1∩_2 H univ v2=_2 H univ v1 :=
     _eqc _isl (by omega)
    have qc:_2 H univ v1∩_2 H univ v2=_2 H univ v2 :=
     _eqc _isr (by omega)
    rw[<- qd,qc]
 obtain ⟨w1,qe⟩:=_cp
  (by change 0<_0 H univ v0;rw[(q v0 o).1];omega :
   0<(_2 H univ v0).card)
 have q7:w1∈R:=r v0 o qe;have q9:_0 H univ w1=s+t:=z v0 o w1 (_1.mp qe).2
 have qa:t<=_0 H (univ \ _2 H univ u) w1:=by
  have qj:insert u B⊆_2 H (univ \ R) w1:=by
   refine _is ?_ fun v hvB=>?_
   . exact _1.mpr ⟨_msr ⟨_mv u,_o⟩,(_1.mp q7).2.symm⟩
   . have q1:w1∈_2 H univ v:=by rw[<- q5 v0 o v hvB];exact qe
     have e:v∉R:=fun h=>(_1.mp hvB).2.2 (_1.mp h).2;exact _1.mpr ⟨_msr ⟨_mv v,e⟩,(_1.mp q1).2.symm⟩
  have q3:=_clc qj;rw[_cin _o,q4] at q3;change t<=(_2 H (univ \ R) w1).card;omega
 exact q6 ((_I (s:=t) (t:=s) (_1.mp q7).2 (by omega) (by omega) (by omega)).symm)
lemma _0D {H:_G V} {t:ℕ} {u:V} (qU:3<=t) (hN:Fintype.card V=4*t - 1) (qz:¬ _c H (2*t - 1) t) (qw:¬ _c Hᶜ (2*t - 1) t) (qk:∀ v:V,_0 H univ v<=2*t/\_0 Hᶜ univ v<=2*t) (hΔ:_0 H univ u=2*t) (qp:∀ v∈_2 Hᶜ univ u,_0 H (_2 Hᶜ univ u) v<=t - 2) (q4:∀ v∈_2 Hᶜ univ u,t<=_0 H (_2 H univ u) v) (q6:∀ w∈_2 H univ u,_0 H (_2 Hᶜ univ u) w<=t - 1):False:=by
 let R:=_2 H univ u;let B:=_2 Hᶜ univ u;have qa:R.card=2*t:=hΔ
 have qf:B.card=2*t - 2:=by
  have:=_6 (G:=H) (u:=u);change R.card+B.card=Fintype.card V - 1 at this;omega
 have r:univ \ R=insert u B:=by
  ext x;simp only[R,B,_ms2,_mv,_ta,_1,_mi0,compl_adj]
  by_cases qH : x=u
  . subst qH;simp
  . simp[qH,Ne.symm qH]
 have qM:=_L H B R
 have qC:(2*t - 2)*t<=∑ v∈B,_0 H R v:=by
  calc (2*t - 2)*t=B.card*t:=by rw[qf]
    _ =∑ _v∈B,t:=by rw[_sc,_sm]
    _ <=∑ v∈B,_0 H R v:=_sls q4
 have qB:∑ w∈R,_0 H B w<=2*t*(t - 1):=by
  calc ∑ w∈R,_0 H B w<=∑ _w∈R,(t - 1):=_sls q6
    _ =R.card*(t - 1):=by rw[_sc,_sm]
    _ =2*t*(t - 1):=by rw[qa]
 have qA:(2*t - 2)*t=2*t*(t - 1):=by
  have:2*t - 2=2*(t - 1):=by omega
  rw[this];ring
 have q9:∀ w∈R,_0 H B w=t - 1:=fun w hw=>by
  by_contra hne
  have z:∑ x∈R,_0 H B x<∑ _x∈R,(t - 1) :=
   Finset.sum_lt_sum q6 ⟨w,hw,lt_of_le_of_ne (q6 w hw) hne⟩
  rw[_sc,_sm,qa] at z;omega
 have q:∀ v∈B,_0 H R v=t/\_0 H B v=t - 2 /\
  _0 H univ v=2*t - 2/\_0 Hᶜ univ v=2*t:=by
  intro v hv
  have qT:_0 H R v=t:=by
   by_contra hne
   have z:∑ _x∈B,t<∑ x∈B,_0 H R x :=
    Finset.sum_lt_sum q4 ⟨v,hv,lt_of_le_of_ne (q4 v hv) (Ne.symm hne)⟩
   rw[_sc,_sm,qf] at z;omega
  have qe:_0 H univ v=_0 H R v+_0 H B v:=by
   have l:univ=R∪insert u B:=(by rw[<- r,Finset.union_sdiff_of_subset (_su R)]);have qg:Disjoint R (insert u B):=by rw[<- r];exact Finset.disjoint_sdiff
   rw[l,_d qg];congr 1;unfold _0 _2;congr 1;ext x;simp only[_mf0,_mi0];constructor
   . rintro ⟨rfl|hx,h2⟩
     . exact _fe ((_1.mp hv).2.2 h2.symm)
     . exact ⟨hx,h2⟩
   . rintro ⟨hx,h2⟩;exact ⟨Or.inr hx,h2⟩
  have h1:_0 H B v<=t - 2:=qp v hv;have h2:=_6 (G:=H) (u:=v);have h3:=(qk v).2;omega
 have q1:∀ w∈R,_0 H univ w=_0 H R w+_0 H B w+1:=by
  intro w hw;have l:univ=R∪insert u B:=(by rw[<- r,Finset.union_sdiff_of_subset (_su R)]);have qg:Disjoint R (insert u B):=by rw[<- r];exact Finset.disjoint_sdiff
  rw[l,_d qg];have qd:H.Adj u w:=(_1.mp hw).2
  have qK:_2 H (insert u B) w=insert u (_2 H B w):=by
   ext x;simp only[_1,_mi0];constructor
   . rintro ⟨rfl|hx,h2⟩
     . exact Or.inl rfl
     . exact Or.inr ⟨hx,h2⟩
   . rintro (rfl|⟨hx,h2⟩)
     . exact ⟨Or.inl rfl,qd.symm⟩
     . exact ⟨Or.inr hx,h2⟩
  have qs:_0 H (insert u B) w=_0 H B w+1:=by
   unfold _0;rw[qK,_cin (fun h=>_o (_4 h))]
  omega
 have q0:∀ w∈R,2*t - 1<=_0 H univ w:=by
  intro w hw
  by_contra qS;have qd:H.Adj u w:=(_1.mp hw).2;have qx:2*t<=_0 Hᶜ univ w:=by have:=_6 (G:=H) (u:=w);omega
  have qj:w∉B:=fun h=>(_1.mp h).2.2 qd
  have qn:_0 Hᶜ B w=t - 1:=by
   have h1:=_5 (G:=H) (S:=B) qj;have h2:=q9 w hw;omega
  have qi:t+1<=_0 Hᶜ (univ \ B) w:=by
   have l:univ=B∪(univ \ B) :=
    (Finset.union_sdiff_of_subset (_su B)).symm
   have qe:=_d (G:=Hᶜ) (S:=B) (T:=univ \ B) (u:=w) (_dlr fun _ hx hy=>(_ms hy).2 hx);rw[<- l] at qe;omega
  exact qw ((_f (G:=Hᶜ) (s:=t) (t:=2*t - 1) (H.ne_of_adj qd) (fun h=>h.2 qd) (by change t<=B.card;omega) (by omega) (by change t+(2*t - 1)<=B.card+_0 Hᶜ (univ \ B) w;omega)).symm)
 have o:∀ w∈R,_0 H R w<=t:=fun w hw=>by
  have:=q1 w hw;have:=(qk w).1;have:=q9 w hw;omega
 have d:∀ v∈B,∀ w∈R,
  t - 1<=(_2 H univ v∩_2 H univ w).card:=by
  intro v hv w hw;have hne:v≠w:=by intro qL;subst qL;exact (_1.mp hv).2.2 (_1.mp hw).2
  by_cases ql : H.Adj v w
  . by_contra qS
    have q8:_2 Hᶜ (univ.erase w) v=_2 Hᶜ univ v:=by
     ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qu=>h.2 (qu▸ql),h⟩⟩
    have q5:_2 Hᶜ (univ.erase v) w=_2 Hᶜ univ w:=by
     ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qv=>h.2 (qv▸ql.symm),h⟩⟩
    have h1:2*t - 1<=(_2 Hᶜ (univ.erase w) v).card:=by rw[q8];have:=(q v hv).2.2.2;unfold _0 at this;omega
    have h2:t<=(_2 Hᶜ (univ.erase v) w).card:=by
     rw[q5];have h3:=_6 (G:=H) (u:=w);have h4:=(qk w).1;change _0 H univ w+(_2 Hᶜ univ w).card=Fintype.card V - 1 at h3;omega
    have hu:=_Z (G:=H) hne;exact qw (_s hne h1 h2 (by omega))
  . have q8:_2 H (univ.erase v) w=_2 H univ w:=by
     ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qv=>ql (qv▸h).symm,h⟩⟩
    have q5:_2 H (univ.erase w) v=_2 H univ v:=by
     ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qu=>ql (qu▸h),h⟩⟩
    have qb:(_2 H univ w∪_2 H univ v).card<=3*t - 2:=by
     by_contra qR;have h1:2*t - 1<=(_2 H (univ.erase v) w).card:=by rw[q8];exact q0 w hw
     have h2:t<=(_2 H (univ.erase w) v).card:=by rw[q5];have:=(q v hv).2.2.1;unfold _0 at this;omega
     exact qz (_s hne.symm h1 h2 (by rw[q8,q5];omega))
    have qJ:=_cui (_2 H univ v) (_2 H univ w);rw[Finset.union_comm] at qJ;have qI:=q0 w hw;have qG:=(q v hv).2.2.1;unfold _0 at qI qG;omega
 have q2:∀ v∈B,
  ∑ w∈R,(_2 H univ v∩_2 H univ w).card =
  ∑ x∈_2 H univ v,_0 H R x:=by
  intro v _
  have h1:∀ w∈R,(_2 H univ v∩_2 H univ w).card =
   _0 H (_2 H univ v) w:=fun w _=>by
   unfold _0 _2;congr 1;ext x;simp
  rw[_sc2 rfl h1];exact _L H R (_2 H univ v)
 have e:∀ v∈B,
  _2 H univ v=_2 H R v∪_2 H B v/\Disjoint (_2 H R v) (_2 H B v):=by
  intro v hv;refine ⟨?_,_dlr fun x qQ qD => (_1.mp (_4 qD)).2.2 (_1.mp (_4 qQ)).2⟩;ext x;simp only[_1,_mv,_ta,_mu0];constructor
  . intro qr
    by_cases qN : x∈R
    . exact Or.inl ⟨qN,qr⟩
    . have qq:x∈insert u B:=by rw[<- r];exact _msr ⟨_mv x,qN⟩
      rcases _mi qq with rfl|qD
      . exact _fe ((_1.mp hv).2.2 qr.symm)
      . exact Or.inr ⟨qD,qr⟩
  . rintro (⟨_,qr⟩|⟨_,qr⟩)<;>exact qr
 have f:∀ w∈R,_0 H univ w=2*t:=by
  intro w qh;obtain ⟨v,hv⟩:=_cp (by rw[show (_2 H B w).card=t - 1 from q9 w qh];omega);rw[_1] at hv;have qc:w∈_2 H R v:=_1.mpr ⟨qh,hv.2.symm⟩
  have qy:2*t*(t - 1)<=∑ x∈_2 H univ v,_0 H R x:=by
   rw[<- q2 v hv.1]
   calc 2*t*(t - 1)=R.card*(t - 1):=by rw[qa]
     _ =∑ _x∈R,(t - 1):=by rw[_sc,_sm]
     _ <=_:=_sls fun x hx=>d v hv.1 x hx
  rcases e v hv.1 with ⟨q7,g⟩;rw[q7,Finset.sum_union g] at qy
  have qo:∑ x∈_2 H B v,_0 H R x=(t - 2)*t:=by
   rw[_sc2 rfl fun x hx=>(q x (_4 hx)).1,_sc,_sm];change _0 H B v*t=(t - 2)*t;rw[(q v hv.1).2.1]
  rw[qo] at qy
  have qF:_0 H R w=t:=by
   by_contra hne
   have z:∑ x∈_2 H R v,_0 H R x<∑ _x∈_2 H R v,t :=
    Finset.sum_lt_sum (fun x hx=>o x (_4 hx))
     ⟨w,qc,lt_of_le_of_ne (o w qh) hne⟩
   rw[_sc,_sm] at z;change ∑ x∈_2 H R v,_0 H R x<_0 H R v*t at z;rw[(q v hv.1).1] at z
   have qO:2*t*(t - 1)=(t - 2)*t+t*t:=by
    have h1:2*(t - 1)=(t - 2)+t:=by omega
    calc 2*t*(t - 1)=t*(2*(t - 1)):=by ring
      _ =t*((t - 2)+t):=by rw[h1]
      _ =(t - 2)*t+t*t:=by ring
   omega
  have:=q1 w qh;have:=q9 w qh;omega
 obtain ⟨v,hvB⟩:=_cp (by omega:0<B.card)
 have q3:∀ w∈R \ _2 H R v,
  t<=(_2 H univ v∩_2 H univ w).card:=by
  intro w hw;rw[_ms2] at hw;have qh:=hw.1;have ql:¬ H.Adj v w:=fun h=>hw.2 (_1.mpr ⟨qh,h⟩);have hne:v≠w:=by intro qL;subst qL;exact (_1.mp hvB).2.2 (_1.mp qh).2
  have q8:_2 H (univ.erase v) w=_2 H univ w:=by
   ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qv=>ql (qv▸h).symm,h⟩⟩
  have q5:_2 H (univ.erase w) v=_2 H univ v:=by
   ext x;simp only[_1,_me0,_mv,_ta,_at];exact ⟨fun h=>h.2,fun h=>⟨fun qu=>ql (qu▸h),h⟩⟩
  have qb:(_2 H univ w∪_2 H univ v).card<=3*t - 2:=by
   by_contra qR;have h1:2*t - 1<=(_2 H (univ.erase v) w).card:=by rw[q8];have:=f w qh;unfold _0 at this;omega
   have h2:t<=(_2 H (univ.erase w) v).card:=by rw[q5];have:=(q v hvB).2.2.1;unfold _0 at this;omega
   exact qz (_s hne.symm h1 h2 (by rw[q8,q5];omega))
  have qJ:=_cui (_2 H univ v) (_2 H univ w);rw[Finset.union_comm] at qJ;have qI:=f w qh;have qG:=(q v hvB).2.2.1;unfold _0 at qI qG;omega
 have qE:t*(t - 1)+t*t<=∑ w∈R,(_2 H univ v∩_2 H univ w).card:=by
  have qt:R=_2 H R v∪(R \ _2 H R v):=(Finset.union_sdiff_of_subset _4).symm;rw[qt,Finset.sum_union Finset.disjoint_sdiff]
  have h1:t*(t - 1)<=∑ w∈_2 H R v,(_2 H univ v∩_2 H univ w).card:=by
   calc t*(t - 1)=_0 H R v*(t - 1):=by rw[(q v hvB).1]
     _ =∑ _w∈_2 H R v,(t - 1):=by rw[_sc,_sm];rfl
     _ <=_:=_sls fun w hw=>d v hvB w (_4 hw)
  have h2:t*t<=∑ w∈R \ _2 H R v,(_2 H univ v∩_2 H univ w).card:=by
   have hs:=_csd (_4 (G:=H) (S:=R) (u:=v))
   have qm:(R \ _2 H R v).card=t:=by
    change (R \ _2 H R v).card+_0 H R v=R.card at hs;rw[(q v hvB).1,qa] at hs;omega
   calc t*t=(R \ _2 H R v).card*t:=by rw[qm]
     _ =∑ _w∈R \ _2 H R v,t:=by rw[_sc,_sm]
     _ <=_:=_sls q3
  omega
 have qP:∑ x∈_2 H univ v,_0 H R x<=(t - 2)*t+t*t:=by
  rcases e v hvB with ⟨q7,g⟩;rw[q7,Finset.sum_union g]
  have h1:∑ x∈_2 H R v,_0 H R x<=t*t:=by
   calc ∑ x∈_2 H R v,_0 H R x<=∑ _x∈_2 H R v,t :=
         _sls fun x hx=>o x (_4 hx)
     _ =_0 H R v*t:=by rw[_sc,_sm];rfl
     _ =t*t:=by rw[(q v hvB).1]
  have h2:∑ x∈_2 H B v,_0 H R x<=(t - 2)*t:=by
   calc ∑ x∈_2 H B v,_0 H R x<=∑ _x∈_2 H B v,t :=
         _sls fun x hx=>le_of_eq (q x (_4 hx)).1
     _ =_0 H B v*t:=by rw[_sc,_sm];rfl
     _ =(t - 2)*t:=by rw[(q v hvB).2.1]
  omega
 rw[q2 v hvB] at qE
 have:(t - 2)*t<t*(t - 1):=by rw[mul_comm];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
 omega
theorem _08 (G:_G V) {s t:ℕ} (ht:1<=t) (qG:t<=s) (hN1:2*s+1<=Fintype.card V) (hN2:s+2*t<=Fintype.card V) (qJ:s+t+3<=Fintype.card V) : _c G s t\/_c Gᶜ s t:=by
 by_contra qE;push Not at qE;rcases qE with ⟨q3,q1⟩;set N:=Fintype.card V
 have:Nonempty V:=Fintype.card_pos_iff.mp (by omega:0<N)
 suffices qc:∀ (H:_G V),
  ¬ _c H s t->¬ _c Hᶜ s t ->
  (∃ u:V,∀ v:V,_0 H univ v<=_0 H univ u /\
   _0 Hᶜ univ v<=_0 H univ u)->False by
  obtain ⟨u,_,q6⟩:=Finset.exists_max_image univ
   (fun v=>max (_0 G univ v) (_0 Gᶜ univ v)) Finset.univ_nonempty
  by_cases qx : _0 Gᶜ univ u<=_0 G univ u
  . refine qc G q3 q1 ⟨u,fun v=>?_⟩;have hv:=q6 v (_mv v);rw[max_eq_left qx] at hv;exact ⟨_lt0 (le_max_left _ _) hv,_lt0 (le_max_right _ _) hv⟩
  . refine qc Gᶜ q1 (by simpa using q3) ⟨u,fun v=>?_⟩;have hv:=q6 v (_mv v);have qn:_0 G univ u<=_0 Gᶜ univ u:=(by omega);rw[max_eq_right qn] at hv;rw[_0C];exact ⟨_lt0 (le_max_right _ _) hv,_lt0 (le_max_left _ _) hv⟩
 intro H q3 q1 ⟨u,hmax⟩;set Δ:=_0 H univ u;have hΔ_ge:s<=Δ:=by have:=_6 (G:=H) (u:=u);have:=(hmax u).2;omega
 by_cases qj : s+t+1<=Δ
 . exact _0P ht qG hN2 qJ q3 q1 qj
 by_cases qk : Δ=s+t
 . exact _0M ht qG hN2 qJ q3 q1 hmax qk
 let R:=_2 H univ u;let B:=_2 Hᶜ univ u;have qv:R.card=Δ:=rfl
 have hBcard:B.card=N - 1 - Δ:=by
  have:=_6 (G:=H) (u:=u);change R.card+B.card=N - 1 at this;omega
 have r:univ \ R=insert u B:=by
  ext x;simp only[R,B,_ms2,_mv,_ta,_1,_mi0,compl_adj]
  by_cases qg : x=u
  . subst qg;simp
  . simp[qg,Ne.symm qg]
 set k:=Δ - s;have qK:k<=t - 1:=(by omega);have hΔ_eq:Δ=s+k:=(by omega);set X:=N - s - t;have k1:t<=X:=(by omega);have qW:s<=X+t - 1:=(by omega);have qO:3<=X:=(by omega);have qm:B.card=X+t - 1 - k:=by omega
 have q5:∀ v∈B,B.card<=_0 H univ v:=fun v _=>by
  have:=_6 (G:=H) (u:=v);have:=(hmax v).2;omega
 have q0:∀ v∈B,_0 H B v<=t - k - 1:=by
  intro v hv
  by_contra qB;have q8:Hᶜ.Adj u v:=(_1.mp hv).2
  have k4:_0 H B v<=_0 H (univ \ _2 H univ u) v :=
   _Y (by change B⊆univ \ R;rw[r];exact Finset.subset_insert u B)
  have k7:=q5 v hv;exact q3 (_f q8.1 q8.2 (by omega) (by omega) (by omega))
 have f:∀ v∈B,X<=_0 H R v:=by
  intro v hv
  have g:_0 H univ v=_0 H R v+_0 H B v:=by
   have z:univ=R∪insert u B:=(by rw[<- r,Finset.union_sdiff_of_subset (_su R)]);have q7:Disjoint R (insert u B):=by rw[<- r];exact Finset.disjoint_sdiff
   rw[z,_d q7];congr 1;unfold _0 _2;congr 1;ext x;simp only[_mf0,_mi0];constructor
   . rintro ⟨rfl|hx,h2⟩
     . exact _fe ((_1.mp hv).2.2 h2.symm)
     . exact ⟨hx,h2⟩
   . rintro ⟨hx,h2⟩;exact ⟨Or.inr hx,h2⟩
  have:=q5 v hv;have:=q0 v hv;omega
 have q:∀ w∈R,_0 H B w<=t - k:=by
  intro w hw;have l:H.Adj u w:=(_1.mp hw).2;have qy:B.card<=_0 H univ w:=by have:=_6 (G:=H) (u:=w);have:=(hmax w).2;omega
  by_cases qR : k=0
  . by_contra qB;have qD:B.card<=s:=by have:=(hmax u).2;change B.card<=Δ at this;omega
    have qF:B.card=s:=(by omega);have qI:N=2*s+1:=(by omega);have o:w∉B:=fun h=>(_1.mp h).2.2 l;have q2:s<=_0 Hᶜ univ w:=by have:=_6 (G:=H) (u:=w);have:=(hmax w).1;omega
    have q4:_0 Hᶜ B w=s - _0 H B w:=by have:=_5 (G:=H) (S:=B) o;omega
    have e:_0 H B w<=_0 Hᶜ (univ \ _2 Hᶜ univ u) w:=by
     have z:univ=B∪(univ \ B) :=
      (Finset.union_sdiff_of_subset (_su B)).symm
     have g:=_d (G:=Hᶜ) (S:=B) (T:=univ \ B) (u:=w) (_dlr fun _ hx hy=>(_ms hy).2 hx);have qQ:=_0m (G:=H) (S:=B) (u:=w);rw[<- z] at g;change _0 H B w<=_0 Hᶜ (univ \ B) w;omega
    exact q1 (_f (G:=Hᶜ) (H.ne_of_adj l) (fun h=>h.2 l) (by change s<=B.card;omega) (by omega) (by change s+t<=B.card+_0 Hᶜ (univ \ _2 Hᶜ univ u) w;omega))
  by_cases qa : t+1<=_0 H univ w
  . by_contra qB
    have qP:_0 H (univ \ _2 H univ u) w=_0 H B w+1:=by
     change _0 H (univ \ R) w=_0 H B w+1;rw[r]
     have h1:_2 H (insert u B) w=insert u (_2 H B w):=by
      ext x;simp only[_1,_mi0];constructor
      . rintro ⟨rfl|hx,h2⟩
        . exact Or.inl rfl
        . exact Or.inr ⟨hx,h2⟩
      . rintro (rfl|⟨hx,h2⟩)
        . exact ⟨Or.inl rfl,l.symm⟩
        . exact ⟨Or.inr hx,h2⟩
     unfold _0;rw[h1,_cin (fun h=>_o (_4 h))]
    have ql:_0 H univ u=s+k:=by change R.card=s+k;omega
    have qo:t - k+1<=_0 H B w:=(by omega);exact q3 (_I l (by omega) qa (by omega))
  . have qC:_0 H univ w=t:=(by omega);have q2:_0 Hᶜ univ w=s+t - 1:=by have:=_6 (G:=H) (u:=w);omega
    have qt:_0 Hᶜ R w<=s - 1:=by
     by_contra qB
     have qA:R⊆univ \ _2 Hᶜ univ u:=fun x hx =>
      _msr ⟨_mv x,fun qr=>(_1.mp qr).2.2 (_1.mp hx).2⟩
     have k4:=_Y (G:=Hᶜ) (u:=w) qA;exact q1 ((_f (G:=Hᶜ) (s:=t) (t:=s) (H.ne_of_adj l) (fun h=>h.2 l) (by change t<=B.card;omega) (by omega) (by change t+s<=B.card+_0 Hᶜ (univ \ _2 Hᶜ univ u) w;omega)).symm)
    have qu:_0 Hᶜ B w=t:=by
     have z:univ=B∪insert u R:=by
      ext x;by_cases qg : x=u
      . subst qg;simp
      . by_cases qM : H.Adj u x
        . simp[R,_1,qM]
        . simp[B,_1,compl_adj,qg,Ne.symm qg,qM]
     have q7:Disjoint B (insert u R) :=
      _dlr fun x qr k0=>by
       rcases _mi k0 with rfl|h
       . exact _o qr
       . exact (_1.mp qr).2.2 (_1.mp h).2
     have g:=_d (G:=Hᶜ) (u:=w) q7;rw[<- z] at g
     have k8:_0 Hᶜ (insert u R) w=_0 Hᶜ R w:=by
      unfold _0 _2;congr 1;ext x;simp only[_mf0,_mi0];constructor
      . rintro ⟨rfl|hx,h2⟩
        . exact _fe (h2.2 l.symm)
        . exact ⟨hx,h2⟩
      . rintro ⟨hx,h2⟩;exact ⟨Or.inr hx,h2⟩
     have qQ:=_0m (G:=Hᶜ) (S:=B) (u:=w);omega
    have o:w∉B:=fun h=>(_1.mp h).2.2 l;have qY:=_5 (G:=H) (S:=B) o;omega
 have qZ:B.card*X<=∑ v∈B,_0 H R v:=by
  calc B.card*X=∑ _v∈B,X:=by rw[_sc,_sm]
    _ <=∑ v∈B,_0 H R v:=_sls f
 have qX:∑ w∈R,_0 H B w<=R.card*(t - k):=by
  calc ∑ w∈R,_0 H B w<=∑ _w∈R,(t - k):=_sls q
    _ =R.card*(t - k):=by rw[_sc,_sm]
 have qH:=_L H B R;set d:=t - k;have k5:k+d=t:=(by omega);have k9:1<=d:=by omega
 have qh:X=t/\s=2*t - 1/\N=4*t - 1/\(k=0\/k=1):=by
  have qe:(B.card:ℤ)*(X:ℤ)<=(R.card:ℤ)*(d:ℤ):=(by exact_mod_cast (show B.card*X<=R.card*d by omega));have qS:(B.card:ℤ)=(X:ℤ)+(d:ℤ) - 1:=(by omega);have k2:(R.card:ℤ)=(s:ℤ)+(k:ℤ):=(by omega);rw[qS,k2] at qe;have qU:(d:ℤ)=(t:ℤ) - (k:ℤ):=by omega
  have qs :
   ((X:ℤ)+(d:ℤ) - 1)*(X:ℤ) - ((s:ℤ)+(k:ℤ))*(d:ℤ) =
   ((X:ℤ)+(t:ℤ) - 1 - (s:ℤ))*(d:ℤ) +
   ((X:ℤ) - (t:ℤ))*((X:ℤ) - (t:ℤ)) +
   (2*(t:ℤ) - 1)*((X:ℤ) - (t:ℤ)) +
   (k:ℤ)*((k:ℤ) - 1):=by rw[qU];ring
  have qT:(0:ℤ)<=((X:ℤ)+(t:ℤ) - 1 - (s:ℤ))*(d:ℤ):=mul_nonneg (by omega) (by omega);have qN:(0:ℤ)<=((X:ℤ) - (t:ℤ))*((X:ℤ) - (t:ℤ)):=mul_self_nonneg _;have qV:(0:ℤ)<=(2*(t:ℤ) - 1)*((X:ℤ) - (t:ℤ)):=mul_nonneg (by omega) (by omega)
  have k3:(0:ℤ)<=(k:ℤ)*((k:ℤ) - 1):=by
   rcases k with _|k'
   . norm_num
   . exact mul_nonneg (by omega) (by omega)
  have qf:X=t:=by
   have h0:(2*(t:ℤ) - 1)*((X:ℤ) - (t:ℤ))=0:=(by linarith);rcases mul_eq_zero.mp h0 with h1|h2<;>omega
  have qd:s=2*t - 1:=by
   have h0:((X:ℤ)+(t:ℤ) - 1 - (s:ℤ))*(d:ℤ)=0:=(by linarith);rcases mul_eq_zero.mp h0 with h1|h2<;>omega
  have qw:k=0\/k=1:=by
   have h0:(k:ℤ)*((k:ℤ) - 1)=0:=(by linarith);rcases mul_eq_zero.mp h0 with h1|h2
   . left;omega
   . right;omega
  exact ⟨qf,qd,by omega,qw⟩
 rcases qh with ⟨qf,qd,qz,qR|k6⟩
 .
  have qp:d=t:=(by omega);have qi:B.card=R.card:=(by omega);have qq:∑ w∈R,_0 H B w=R.card*t:=by rw[qi,qf] at qZ;rw[qp] at qX;omega
  have hR_toB':∀ w∈R,_0 H B w<=t:=fun w hw=>by
   have:=q w hw;omega
  have qb:∀ w∈R,_0 H B w=t:=fun w hw=>by
   by_contra hne
   have q9:∑ x∈R,_0 H B x<∑ _x∈R,t :=
    Finset.sum_lt_sum hR_toB' ⟨w,hw,lt_of_le_of_ne (hR_toB' w hw) hne⟩
   rw[_sc,_sm] at q9;omega
  obtain ⟨w,qL⟩:=_cp (by omega:0<R.card);have l:H.Adj u w:=(_1.mp qL).2;have q2:s<=_0 Hᶜ univ w:=by have:=_6 (G:=H) (u:=w);have:=(hmax w).1;omega
  have o:w∉B:=fun h=>(_1.mp h).2.2 l
  have q4:_0 Hᶜ B w=t - 1:=by
   have:=_5 (G:=H) (S:=B) o
   have:=qb w qL;omega
  have e:t<=_0 Hᶜ (univ \ _2 Hᶜ univ u) w:=by
   have z:univ=B∪(univ \ B) :=
    (Finset.union_sdiff_of_subset (_su B)).symm
   have g:=_d (G:=Hᶜ) (S:=B) (T:=univ \ B) (u:=w) (_dlr fun _ hx hy=>(_ms hy).2 hx);rw[<- z] at g;change t<=_0 Hᶜ (univ \ B) w;omega
  exact q1 (_f (G:=Hᶜ) (H.ne_of_adj l) (fun h=>h.2 l) (by change s<=B.card;omega) (by omega) (by change s+t<=B.card+_0 Hᶜ (univ \ _2 Hᶜ univ u) w;omega))
 .
  have hmax':∀ v:V,_0 H univ v<=2*t/\_0 Hᶜ univ v<=2*t:=by intro v;have:=hmax v;omega
  have hΔ2t:_0 H univ u=2*t:=by omega
  have hB_inB':∀ v∈_2 Hᶜ univ u,_0 H (_2 Hᶜ univ u) v<=t - 2:=fun v hv=>by
   change _0 H B v<=t - 2;have:=q0 v hv;omega
  have hB_toR':∀ v∈_2 Hᶜ univ u,t<=_0 H (_2 H univ u) v:=fun v hv=>by
   change t<=_0 H R v;have:=f v hv;omega
  have hR_toB':∀ w∈_2 H univ u,_0 H (_2 Hᶜ univ u) w<=t - 1:=fun w hw=>by
   change _0 H B w<=t - 1;have:=q w hw;omega
  subst qd;exact _0D (by omega) qz q3 q1 hmax' hΔ2t hB_inB' hB_toR' hR_toB'
end DisjointStars
section BaseP2
variable {V:Type*} [Fintype V]
theorem _0S (G:_G V) {n m:ℕ} (hm:2<=m) (hmn:m<=n) (hN1:2*n+3<=Fintype.card V) (hN2:n+2*m+5<=Fintype.card V) : _M G n m 2:=by
 let s:=max (n+1) (m+2);let t:=min (n+1) (m+2);have qd:=_08 G (s:=s) (t:=t) (by omega) min_le_max (by omega) (by omega) (by omega)
 suffices q8:∀ H:_G V,
  _c H (n+1) (m+2)->_M H n m 2 by
  have q2:∀ H:_G V,_c H s t->_c H (n+1) (m+2):=by
   intro H hH
   by_cases ql : n+1<=m+2
   . rw[show s=m+2 from max_eq_right ql,show t=n+1 from min_eq_left ql] at hH;exact hH.symm
   . rw[show s=n+1 from max_eq_left (by omega),show t=m+2 from min_eq_right (by omega)] at hH;exact hH
  rcases qd with hR|hB
  . exact q8 G (q2 G hR)
  . exact (q8 Gᶜ (q2 Gᶜ hB)).of_compl
 intro H ⟨u,v,A,B,huv,hAB,huA,huB,hvA,hvB,hAcard,hBcard,haA,hbB⟩;let W:=univ \ (({u,v}:_F V)∪A∪B)
 have qj:m<=W.card:=by
  have qg:(({u,v}:_F V)∪A∪B).card<=n+m+5:=by
   calc (({u,v}:_F V)∪A∪B).card
      <=(({u,v}:_F V)∪A).card+B.card:=Finset.card_union_le _ _
     _ <=({u,v}:_F V).card+A.card+B.card:=by have:=Finset.card_union_le ({u,v}:_F V) A;omega
     _ <=2+(n+1)+(m+2):=by have:=_cil u ({v}:_F V);simp at this;omega
     _ =n+m+5:=by omega
  have q4:=_csd (_su (({u,v}:_F V)∪A∪B));rw[_ccu] at q4;change W.card+(({u,v}:_F V)∪A∪B).card=Fintype.card V at q4;omega
 by_cases q0 : ∃ a∈A,∃ b∈B,H.Adj a b
 . rcases q0 with ⟨a,ha,b,hb,qm⟩
   left
   refine _07 (v0:=u) (v1:=a) (v2:=b) (v3:=v) (L0:=A.erase a) (L1:=B.erase b) (fun h=>huA (h▸ha)) (fun h=>huB (h▸hb)) huv (H.ne_of_adj qm) (fun h=>hvA (h.symm▸ha)) (fun h=>hvB (h.symm▸hb))
    (haA a ha) qm (hbB b hb).symm
    (by rw[_ce ha,hAcard];omega)
    (by rw[_ce hb,hBcard];omega)
    (hAB.mono (_es _ _) (_es _ _))
    (fun h=>huA (_me h).2) (_nme a A)
    (fun h=>_dl hAB (_me h).2 hb)
    (fun h=>hvA (_me h).2)
    (fun h=>huB (_me h).2)
    (fun h=>_dl hAB ha (_me h).2)
    (_nme b B) (fun h=>hvB (_me h).2)
    (fun x hx=>haA x (_me hx).2)
    (fun y hy=>hbB y (_me hy).2)
 . push Not at q0
   have q:∀ a∈A,∀ b∈B,Hᶜ.Adj a b:=fun a ha b hb =>
    ⟨fun h=>_dl hAB ha (h▸hb),q0 a ha b hb⟩
   by_cases f : ∃ b1∈B,∃ x∈insert u W,Hᶜ.Adj b1 x
   . rcases f with ⟨b1,d,x,hx,qh⟩
     obtain ⟨b2,w⟩:=_cp (by rw[_ce d,hBcard];omega :
      0<(B.erase b1).card)
     rw[_me0] at w;obtain ⟨a1,q9,a2,qa,qf⟩:=_3 (by omega:2<=A.card)
     have o:x∉A:=by
      rcases _mi hx with rfl|qi
      . exact huA
      . intro h;exact (_ms qi).2 (_mul _ (_mur _ h))
     have r:x∉B:=by
      rcases _mi hx with rfl|qi
      . exact huB
      . intro h;exact (_ms qi).2 (_mur _ h)
     let L0:=insert x ((A.erase a1).erase a2);let L1:=(B.erase b1).erase b2;have qc:a2∈A.erase a1:=_mer ⟨qf.symm,qa⟩;have q6:n<=L0.card:=by rw[_cin (fun h=>o (_me (_me h).2).2),_ce qc,_ce q9,hAcard];omega
     have l:m<=L1.card:=by rw[_ce (_mer ⟨w.1,w.2⟩),_ce d,hBcard];omega
     have q7:Disjoint L0 L1:=by
      refine Finset.disjoint_insert_left.mpr ⟨fun h=>r (_me (_me h).2).2,?_⟩;exact hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_es _ _))
     right
     refine _07 (v0:=b1) (v1:=a1) (v2:=b2) (v3:=a2) (L0:=L0) (L1:=L1) (fun h=>_dl hAB (h▸q9) d)
      w.1.symm
      (fun h=>_dl hAB (h▸qa) d)
      (fun h=>_dl hAB q9 (h▸w.2))
      qf
      (fun h=>_dl hAB (h▸qa) w.2)
      (q a1 q9 b1 d).symm (q a1 q9 b2 w.2) (q a2 qa b2 w.2).symm
      q6 l q7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
     . intro h;rcases _mi h with h1|h2
       . exact r (h1▸d)
       . exact _dl hAB (_me (_me h2).2).2 d
     . intro h;rcases _mi h with h1|h2
       . exact o (h1▸q9)
       . exact (_me (_me h2).2).1 rfl
     . intro h;rcases _mi h with h1|h2
       . exact r (h1▸w.2)
       . exact _dl hAB (_me (_me h2).2).2 w.2
     . intro h;rcases _mi h with h1|h2
       . exact o (h1▸qa)
       . exact (_me h2).1 rfl
     . intro h;exact (_me (_me h).2).1 rfl
     . intro h;exact _dl hAB q9 (_me (_me h).2).2
     . intro h;exact (_me h).1 rfl
     . intro h;exact _dl hAB qa (_me (_me h).2).2
     . intro z hz;rcases _mi hz with rfl|qp
       . exact qh
       . exact (q z (_me (_me qp).2).2 b1 d).symm
     . intro y hy;exact q a2 qa y (_me (_me hy).2).2
   . push Not at f
     have g:∀ b∈B,∀ x∈insert u W,H.Adj b x:=by
      intro b hb x hx
      have hne:b≠x:=by
       intro rfl;rcases _mi hx with h1|h2
       . exact huB (h1▸hb)
       . exact (_ms h2).2 (_mur _ hb)
      by_contra qn;exact f b hb x hx ⟨hne,qn⟩
     obtain ⟨w1,qb⟩:=_cp (by omega:0<W.card);obtain ⟨b1,d,b2,w,qk⟩:=_3 (by omega:2<=B.card)
     have q3:w1∉A:=fun h =>
      (_ms qb).2 (_mul _ (_mur _ h))
     have e:w1∉B:=fun h =>
      (_ms qb).2 (_mur _ h)
     have qe:u≠w1:=fun h =>
      (_ms qb).2 (_mul _ (_mul _ (h▸_mis u _)))
     have q1:v∉W:=fun h =>
      (_ms h).2 (_mul _ (_mul _ (_mio (Finset.mem_singleton_self v))))
     let L1:=insert v (W.erase w1);have l:m<=L1.card:=by rw[_cin (fun h=>q1 (_me h).2),_ce qb];omega
     have q5:Disjoint A L1:=by
      refine Finset.disjoint_insert_right.mpr ⟨hvA,_dlr fun a ha hw=>?_⟩;exact (_ms (_me hw).2).2 (_mul _ (_mur _ ha))
     left
     refine _07 (v0:=u) (v1:=b1) (v2:=w1) (v3:=b2) (L0:=A) (L1:=L1) (fun h=>huB (h▸d)) qe (fun h=>huB (h▸w)) (fun h=>e (h▸d)) qk (fun h=>e (h▸w))
      (g b1 d u (_mis u W)).symm
      (g b1 d w1 (_mio qb))
      (g b2 w w1 (_mio qb)).symm
      (by omega) l q5
      huA (fun h=>_dl hAB h d) q3
      (fun h=>_dl hAB h w)
      (fun h=>by
       rcases _mi h with h1|h2
       . exact huv h1
       . exact (_ms (_me h2).2).2
          (_mul _ (_mul _ (_mis u _))))
      (fun h=>by
       rcases _mi h with h1|h2
       . exact hvB (h1▸d)
       . exact (_ms (_me h2).2).2 (_mur _ d))
      (fun h=>by
       rcases _mi h with h1|h2
       . exact q1 (h1▸qb)
       . exact (_me h2).1 rfl)
      (fun h=>by
       rcases _mi h with h1|h2
       . exact hvB (h1▸w)
       . exact (_ms (_me h2).2).2 (_mur _ w))
      haA
      (fun y hy=>by
       rcases _mi hy with rfl|qo
       . exact (hbB b2 w).symm
       . exact g b2 w y (_mio (_me qo).2))
end BaseP2
section BaseP3
variable {V:Type*}
lemma _06 (G:_G V) {A B:_F V} (hAB:Disjoint A B) (hA:3<=A.card) (hB:3<=B.card) : (∃ a1∈A,∃ a2∈A,∃ b1∈B,∃ b2∈B, a1≠a2/\b1≠b2/\G.Adj a1 b1/\G.Adj b1 a2/\G.Adj a2 b2) \/ (∃ a1∈A,∃ a2∈A,∃ b1∈B,∃ b2∈B, a1≠a2/\b1≠b2/\Gᶜ.Adj a1 b1/\Gᶜ.Adj b1 a2/\Gᶜ.Adj a2 b2):=by
 obtain ⟨A',z,h⟩:=_esc hA;obtain ⟨B',w,q⟩:=_esc hB;have hdisj':Disjoint A' B':=hAB.mono z w
 suffices h5:∀ H:_G V,5<=∑ a∈A',_0 H B' a ->
  ∃ a1∈A',∃ a2∈A',∃ b1∈B',∃ b2∈B',
   a1≠a2/\b1≠b2/\H.Adj a1 b1/\H.Adj b1 a2/\H.Adj a2 b2 by
  have q4:∑ a∈A',_0 G B' a+∑ a∈A',_0 Gᶜ B' a=9:=by
   rw[<- _sad]
   have qc:∀ a∈A',_0 G B' a+_0 Gᶜ B' a=3:=fun a ha=>by
    rw[_5 (_dl hdisj' ha),q]
   rw[_sc2 rfl qc,_sc,_sm,h]
  by_cases hG : 5<=∑ a∈A',_0 G B' a
  . obtain ⟨a1,d,a2,l,b1,r,b2,o,h1,h2,h3,h4,h5'⟩:=h5 G hG;exact Or.inl ⟨a1,z d,a2,z l,b1,w r,b2,w o,h1,h2,h3,h4,h5'⟩
  . obtain ⟨a1,d,a2,l,b1,r,b2,o,h1,h2,h3,h4,h5'⟩:=h5 Gᶜ (by omega);exact Or.inr ⟨a1,z d,a2,z l,b1,w r,b2,w o,h1,h2,h3,h4,h5'⟩
 intro H q8
 by_cases f : ∃ a2∈A',_0 H B' a2=3
 . rcases f with ⟨a2,l,qe⟩;have qd:2<=∑ a∈A'.erase a2,_0 H B' a:=by rw[<- add_sum_erase _ _ l] at q8;omega
   have q9:∃ a1∈A'.erase a2,1<=_0 H B' a1:=by
    by_contra h0;push Not at h0
    have:∑ a∈A'.erase a2,_0 H B' a=0 :=
     Finset.sum_eq_zero fun a ha=>by have:=h0 a ha;omega
    omega
   rcases q9 with ⟨a1,q0,qh⟩;rw[_me0] at q0;obtain ⟨b1,r⟩:=_cp (by unfold _0 at qh;omega:0<(_2 H B' a1).card);rw[_1] at r;have g:_2 H B' a2=B':=_eqc _4 (by unfold _0 at qe;omega);obtain ⟨b2,o⟩:=_cp (by rw[_ce r.1,q];omega:0<(B'.erase b1).card);rw[_me0] at o;have q2:H.Adj a2 b1:=(_1.mp (g.symm▸r.1)).2;have q5:H.Adj a2 b2:=(_1.mp (g.symm▸o.2)).2;exact ⟨a1,q0.2,a2,l,b1,r.1,b2,o.2,q0.1,o.1.symm,r.2,q2.symm,q5⟩
 .
  have q7:∀ a∈A',_0 H B' a<=2:=by
   intro a ha;have h1:_0 H B' a<=3:=by rw[<- q];exact _0m
   have h2:_0 H B' a≠3:=fun qb=>f ⟨a,ha,qb⟩;omega
  let S2:=A'.filter (fun a=>_0 H B' a=2)
  have qf:2<=S2.card:=by
   by_contra qi
   have h1:∑ a∈A',_0 H B' a<=2*S2.card+(A'.card - S2.card):=by
    have q3:A'=S2∪(A' \ S2):=(Finset.union_sdiff_of_subset (_fs _ _)).symm
    have e:∑ a∈A',_0 H B' a =
     ∑ a∈S2,_0 H B' a+∑ a∈A' \ S2,_0 H B' a:=by
     conv_lhs=>rw[q3]
     exact Finset.sum_union (_dlr fun _ hx hy=>(_ms hy).2 hx)
    have qj:∑ a∈S2,_0 H B' a=2*S2.card:=by
     have qc:∀ a∈S2,_0 H B' a=2:=fun a ha=>(_mf ha).2;rw[_sc2 rfl qc,_sc,_sm,mul_comm]
    have qk:∑ a∈A' \ S2,_0 H B' a<=(A' \ S2).card:=by
     calc ∑ a∈A' \ S2,_0 H B' a<=∑ _a∈A' \ S2,1:=by
           refine _sls fun a ha=>?_;rw[_ms2,_mf0] at ha;have qg:=q7 a ha.1;have hne:_0 H B' a≠2:=fun qb=>ha.2 ⟨ha.1,qb⟩;omega
       _ =(A' \ S2).card:=by simp
    have q6:(A' \ S2).card=A'.card - S2.card:=by
     have hs:=_csd (_fs (fun a=>_0 H B' a=2) A');change (A' \ S2).card+S2.card=A'.card at hs;omega
    omega
   omega
  obtain ⟨a1,d,a2,l,qa⟩:=_3 qf;rw[_mf0] at d l
  have q1:1<=(_2 H B' a1∩_2 H B' a2).card:=by
   have hu:=_cui (_2 H B' a1) (_2 H B' a2);have qg:(_2 H B' a1∪_2 H B' a2).card<=3:=by rw[<- q];exact _clc (_us _4 _4)
   unfold _0 at d l;omega
  obtain ⟨b1,r⟩:=_cp q1;rw[_mn1,_1,_1] at r
  obtain ⟨b2,o⟩:=_cp
   (by rw[_ce (_1.mpr r.2)];unfold _0 at l;omega :
    0<((_2 H B' a2).erase b1).card)
  rw[_me0,_1] at o;exact ⟨a1,d.1,a2,l.1,b1,r.1.1,b2,o.2.1,qa,o.1.symm,r.1.2,r.2.2.symm,o.2.2⟩
variable [Fintype V]
structure _P3 (H:_G V) (n m:ℕ) where
 u:V
 v:V
 A:_F V
 B:_F V
 hm:2<=m
 hmn:m<=n
 hN1:2*n+5<=Fintype.card V
 hN2:n+2*m+8<=Fintype.card V
 huv:u≠v
 hAB:Disjoint A B
 huA:u∉A
 huB:u∉B
 hvA:v∉A
 hvB:v∉B
 hAcard:A.card=n+2
 hBcard:B.card=m+3
 haA:∀ a∈A,H.Adj u a
 hbB:∀ b∈B,H.Adj v b
namespace _P3
variable {H:_G V} {n m:ℕ}
noncomputable def W (ctx:_P3 H n m):_F V :=
 univ \ (({ctx.u,ctx.v}:_F V)∪ctx.A∪ctx.B)
noncomputable def A0 (ctx:_P3 H n m):_F V:=ctx.A.filter (fun a=>_0 H ctx.A a=0)
noncomputable def A1 (ctx:_P3 H n m):_F V:=ctx.A \ ctx.A0
noncomputable def B0 (ctx:_P3 H n m):_F V:=ctx.B.filter (fun b=>_0 H ctx.B b=0)
noncomputable def B1 (ctx:_P3 H n m):_F V:=ctx.B \ ctx.B0
lemma _W1 (q:_P3 H n m):m+1<=q.W.card:=by
 have h1:(({q.u,q.v}:_F V)∪q.A∪q.B).card<=n+m+7:=by
  calc (({q.u,q.v}:_F V)∪q.A∪q.B).card
     <=(({q.u,q.v}:_F V)∪q.A).card+q.B.card:=Finset.card_union_le _ _
    _ <=({q.u,q.v}:_F V).card+q.A.card+q.B.card:=by have:=Finset.card_union_le ({q.u,q.v}:_F V) q.A;omega
    _ <=2+(n+2)+(m+3):=by
        have:=_cil q.u ({q.v}:_F V);simp at this;have:=q.hAcard;have:=q.hBcard;omega
    _ =n+m+7:=by omega
 have z:=_csd (_su (({q.u,q.v}:_F V)∪q.A∪q.B));rw[_ccu] at z
 have:=q.hN2;unfold W;omega
lemma _W2 (q:_P3 H n m):n - m - 2<=q.W.card:=by
 have h1:(({q.u,q.v}:_F V)∪q.A∪q.B).card<=n+m+7:=by
  calc (({q.u,q.v}:_F V)∪q.A∪q.B).card
     <=(({q.u,q.v}:_F V)∪q.A).card+q.B.card:=Finset.card_union_le _ _
    _ <=({q.u,q.v}:_F V).card+q.A.card+q.B.card:=by have:=Finset.card_union_le ({q.u,q.v}:_F V) q.A;omega
    _ <=2+(n+2)+(m+3):=by
        have:=_cil q.u ({q.v}:_F V);simp at this;have:=q.hAcard;have:=q.hBcard;omega
    _ =n+m+7:=by omega
 have z:=_csd (_su (({q.u,q.v}:_F V)∪q.A∪q.B));rw[_ccu] at z
 have:=q.hN1;unfold W;omega
lemma not_mem_W_u (ctx:_P3 H n m):ctx.u∉ctx.W:=fun h =>
 (_ms h).2 (_mul _ (_mul _ (_mis _ _)))
lemma not_mem_W_v (ctx:_P3 H n m):ctx.v∉ctx.W:=fun h =>
 (_ms h).2 (_mul _ (_mul _ (_mio (Finset.mem_singleton_self _))))
lemma _dAW (ctx:_P3 H n m):Disjoint ctx.A ctx.W :=
 _dlr fun _a ha hw =>
  (_ms hw).2 (_mul _ (_mur _ ha))
lemma _dBW (ctx:_P3 H n m):Disjoint ctx.B ctx.W :=
 _dlr fun _b hb hw =>
  (_ms hw).2 (_mur _ hb)
lemma mem_A0_blue (q:_P3 H n m) {x a:V} (o:x∈q.A0) (r:a∈q.A) (hne:x≠a) : Hᶜ.Adj x a:=by
 rw[A0,_mf0] at o;refine ⟨hne,fun z=>?_⟩;have w:0<_0 H q.A x:=Finset.card_pos.mpr ⟨a,_1.mpr ⟨r,z⟩⟩;omega
lemma mem_B0_blue (q:_P3 H n m) {y b:V} (r:y∈q.B0) (o:b∈q.B) (hne:y≠b) : Hᶜ.Adj y b:=by
 rw[B0,_mf0] at r;refine ⟨hne,fun z=>?_⟩;have w:0<_0 H q.B y:=Finset.card_pos.mpr ⟨b,_1.mpr ⟨o,z⟩⟩;omega
lemma mem_A1_exists (q:_P3 H n m) {a:V} (w:a∈q.A1) : ∃ a'∈q.A,a'≠a/\H.Adj a a':=by
 rw[A1,_ms2,A0,_mf0] at w;have z:0<(_2 H q.A a).card:=by by_contra h0;exact w.2 ⟨w.1,by unfold _0;omega⟩
 obtain ⟨a',ha'⟩:=_cp z;rw[_1] at ha';exact ⟨a',ha'.1,(H.ne_of_adj ha'.2).symm,ha'.2⟩
lemma mem_B1_exists (q:_P3 H n m) {b:V} (w:b∈q.B1) : ∃ b'∈q.B,b'≠b/\H.Adj b b':=by
 rw[B1,_ms2,B0,_mf0] at w;have z:0<(_2 H q.B b).card:=by by_contra h0;exact w.2 ⟨w.1,by unfold _0;omega⟩
 obtain ⟨b',hb'⟩:=_cp z;rw[_1] at hb';exact ⟨b',hb'.1,(H.ne_of_adj hb'.2).symm,hb'.2⟩
lemma A1_eq_empty_of_card_le_one (q:_P3 H n m) (h:q.A1.card<=1) : q.A1=∅:=by
 by_contra hne;obtain ⟨a,l⟩:=Finset.nonempty_iff_ne_empty.mpr hne;obtain ⟨a',z,hne',haa'⟩:=q.mem_A1_exists l
 have w:a'∈q.A1:=by
  rw[A1,_ms2,A0,_mf0];refine ⟨z,fun h0=>?_⟩;have r:0<_0 H q.A a':=Finset.card_pos.mpr ⟨a,_1.mpr ⟨(_ms l).1,haa'.symm⟩⟩;omega
 have:2<=q.A1.card:=Finset.one_lt_card.mpr ⟨a,l,a',w,hne'.symm⟩;omega
lemma B1_eq_empty_of_card_le_one (q:_P3 H n m) (h:q.B1.card<=1) : q.B1=∅:=by
 by_contra hne;obtain ⟨b,l⟩:=Finset.nonempty_iff_ne_empty.mpr hne;obtain ⟨b',w,hne',hbb'⟩:=q.mem_B1_exists l
 have z:b'∈q.B1:=by
  rw[B1,_ms2,B0,_mf0];refine ⟨w,fun h0=>?_⟩;have r:0<_0 H q.B b':=Finset.card_pos.mpr ⟨b,_1.mpr ⟨(_ms l).1,hbb'.symm⟩⟩;omega
 have:2<=q.B1.card:=Finset.one_lt_card.mpr ⟨b,l,b',z,hne'.symm⟩;omega
lemma lemma33 (q:_P3 H n m) {a1 a2 b1 b2:V} (l:a1∈q.A) (g:a2∈q.A) (o:b1∈q.B) (z:b2∈q.B) (f:a1≠a2) (e:b1≠b2) (e1:H.Adj a1 b1) (e2:H.Adj b1 a2) (e3:H.Adj a2 b2) : _E H n m 3:=by
 let L0:=(q.A.erase a1).erase a2;let L1:=(q.B.erase b1).erase b2;have q3:n<=L0.card:=by rw[_ce (_mer ⟨f.symm,g⟩),_ce l,q.hAcard];omega
 have q1:m<=L1.card:=by rw[_ce (_mer ⟨e.symm,z⟩),_ce o,q.hBcard];omega
 have q2:([q.u,a1,b1,a2,b2,q.v]:List V).Nodup:=by
  have:=q.huv;have:=q.huA;have:=q.huB;have:=q.hvA;have:=q.hvB;have h1:=_dl q.hAB l;have h2:=_dl q.hAB g;simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸l),fun h=>q.huB (h▸o),fun h=>q.huA (h▸g),fun h=>q.huB (h▸z),q.huv⟩,⟨fun h=>h1 (h▸o),f,fun h=>h1 (h▸z),fun h=>q.hvA (h.symm▸l)⟩,⟨fun h=>h2 (h.symm▸o),e,fun h=>q.hvB (h.symm▸o)⟩,⟨fun h=>h2 (h▸z),fun h=>q.hvA (h.symm▸g)⟩,fun h=>q.hvB (h.symm▸z)⟩
 refine _7 q2 (q.haA a1 l) e1 e2 e3 ((q.hbB b2 z).symm)
  q3 q1 (q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_es _ _))) ?_ ?_ ?_ ?_
 . intro x hx w;have d:x∈q.A:=(_me (_me w).2).2;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
   . exact q.huA d
   . exact (_me (_me w).2).1 rfl
   . exact _dl q.hAB d o
   . exact (_me w).1 rfl
   . exact _dl q.hAB d z
   . exact q.hvA d
 . intro x hx r;have q0:x∈q.B:=(_me (_me r).2).2;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
   . exact q.huB q0
   . exact _dl q.hAB l q0
   . exact (_me (_me r).2).1 rfl
   . exact _dl q.hAB g q0
   . exact (_me r).1 rfl
   . exact q.hvB q0
 . intro x hx;exact q.haA x (_me (_me hx).2).2
 . intro y hy;exact q.hbB y (_me (_me hy).2).2
lemma lemma34 (q:_P3 H n m) {a b:V} (ha:a∈q.A1) (hb:b∈q.B1) (d:H.Adj a b) : _E H n m 3:=by
 obtain ⟨a',w,o,haa'⟩:=q.mem_A1_exists ha;obtain ⟨b',z,r,hbb'⟩:=q.mem_B1_exists hb;have haA:a∈q.A:=(_ms ha).1;have hbB:b∈q.B:=(_ms hb).1;let L0:=(q.A.erase a').erase a;let L1:=(q.B.erase b).erase b';have q3:n<=L0.card:=by rw[_ce (_mer ⟨o.symm,haA⟩),_ce w,q.hAcard];omega
 have q1:m<=L1.card:=by rw[_ce (_mer ⟨r,z⟩),_ce hbB,q.hBcard];omega
 have q2:([q.u,a',a,b,b',q.v]:List V).Nodup:=by
  have h1:=_dl q.hAB w;have h2:=_dl q.hAB haA;simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸w),fun h=>q.huA (h▸haA),fun h=>q.huB (h▸hbB),fun h=>q.huB (h▸z),q.huv⟩,⟨o,fun h=>h1 (h▸hbB),fun h=>h1 (h▸z),fun h=>q.hvA (h.symm▸w)⟩,⟨fun h=>h2 (h▸hbB),fun h=>h2 (h▸z),fun h=>q.hvA (h.symm▸haA)⟩,⟨r.symm,fun h=>q.hvB (h.symm▸hbB)⟩,fun h=>q.hvB (h.symm▸z)⟩
 refine _7 q2 (q.haA a' w) (haa'.symm) d hbb' ((q.hbB b' z).symm)
  q3 q1 (q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_es _ _))) ?_ ?_ ?_ ?_
 . intro x hx l;have f:x∈q.A:=(_me (_me l).2).2;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
   . exact q.huA f
   . exact (_me (_me l).2).1 rfl
   . exact (_me l).1 rfl
   . exact _dl q.hAB f hbB
   . exact _dl q.hAB f z
   . exact q.hvA f
 . intro x hx g;have e:x∈q.B:=(_me (_me g).2).2;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
   . exact q.huB e
   . exact _dl q.hAB w e
   . exact _dl q.hAB haA e
   . exact (_me (_me g).2).1 rfl
   . exact (_me g).1 rfl
   . exact q.hvB e
 . intro x hx;exact q.haA x (_me (_me hx).2).2
 . intro y hy;exact q.hbB y (_me (_me hy).2).2
lemma lemma36 (q:_P3 H n m) (r:∀ a∈q.A,∀ b∈q.B,Hᶜ.Adj a b) : _M H n m 3:=by
 by_cases qg : ∃ b∈q.B,∃ w∈insert q.u q.W,Hᶜ.Adj b w
 . rcases qg with ⟨b1,g,w,hw,qi⟩
   obtain ⟨b2,l,b3,o,q2⟩:=_3
    (by rw[_ce g,q.hBcard];have:=q.hm;omega :
     2<=(q.B.erase b1).card)
   rw[_me0] at l o;obtain ⟨a1,q4,a2,q0,a3,q1,q7,q5,q6⟩:=_H (by have:=q.hAcard;have:=q.hm;have:=q.hmn;omega:3<=q.A.card)
   have qa:w∉q.A:=by
    rcases _mi hw with rfl|qj
    . exact q.huA
    . exact fun h=>_dl q._dAW h qj
   have qb:w∉q.B:=by
    rcases _mi hw with rfl|qj
    . exact q.huB
    . exact fun h=>_dl q._dBW h qj
   let L0:=insert w (((q.A.erase a1).erase a2).erase a3);let L1:=((q.B.erase b1).erase b2).erase b3
   have qm:n<=L0.card:=by
    have ha2':a2∈q.A.erase a1:=_mer ⟨q7.symm,q0⟩
    have ha3':a3∈(q.A.erase a1).erase a2 :=
     _mer ⟨q6.symm,_mer ⟨q5.symm,q1⟩⟩
    rw[_cin (fun h=>qa (_me (_me (_me h).2).2).2),_ce ha3',_ce ha2',_ce q4,q.hAcard];omega
   have qd:m<=L1.card:=by
    have hb2':b2∈q.B.erase b1:=_mer ⟨l.1,l.2⟩
    have hb3':b3∈(q.B.erase b1).erase b2 :=
     _mer ⟨q2.symm,_mer ⟨o.1,o.2⟩⟩
    rw[_ce hb3',_ce hb2',_ce g,q.hBcard];omega
   have qe:([b1,a1,b2,a2,b3,a3]:List V).Nodup:=by
    simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>_dl q.hAB (h▸q4) g,l.1.symm,fun h=>_dl q.hAB (h▸q0) g,o.1.symm,fun h=>_dl q.hAB (h▸q1) g⟩,⟨fun h=>_dl q.hAB q4 (h▸l.2),q7,fun h=>_dl q.hAB q4 (h▸o.2),q5⟩,⟨fun h=>_dl q.hAB (h▸q0) l.2,q2,fun h=>_dl q.hAB (h▸q1) l.2⟩,⟨fun h=>_dl q.hAB q0 (h▸o.2),q6⟩,fun h=>_dl q.hAB (h▸q1) o.2⟩
   right
   refine _7 qe ((r a1 q4 b1 g).symm) (r a1 q4 b2 l.2) ((r a2 q0 b2 l.2).symm) (r a2 q0 b3 o.2) ((r a3 q1 b3 o.2).symm)
    qm qd ?_ ?_ ?_ ?_ ?_
   . refine Finset.disjoint_insert_left.mpr ⟨fun h=>qb (_me (_me (_me h).2).2).2,?_⟩;exact q.hAB.mono (_st (_es _ _) (_st (_es _ _) (_es _ _))) (_st (_es _ _) (_st (_es _ _) (_es _ _)))
   . intro x hx qf;rcases _mi qf with rfl|hx'
     . simp only[_mc,_mn0,_of] at hx
       rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
        first|exact qa q4|exact qa q0|exact qa q1|exact qb g|exact qb l.2|exact qb o.2
     . have d:x∈q.A:=(_me (_me (_me hx').2).2).2;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
       . exact _dl q.hAB d g
       . exact (_me (_me (_me hx').2).2).1 rfl
       . exact _dl q.hAB d l.2
       . exact (_me (_me hx').2).1 rfl
       . exact _dl q.hAB d o.2
       . exact (_me hx').1 rfl
   . intro x hx f;have qc:x∈q.B:=(_me (_me (_me f).2).2).2;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
     . exact (_me (_me (_me f).2).2).1 rfl
     . exact _dl q.hAB q4 qc
     . exact (_me (_me f).2).1 rfl
     . exact _dl q.hAB q0 qc
     . exact (_me f).1 rfl
     . exact _dl q.hAB q1 qc
   . intro x hx;rcases _mi hx with rfl|hx'
     . exact qi
     . exact (r x (_me (_me (_me hx').2).2).2 b1 g).symm
   . intro y hy;exact r a3 q1 y (_me (_me (_me hy).2).2).2
 . push Not at qg
   have z:∀ b∈q.B,∀ x∈insert q.u q.W,H.Adj b x:=by
    intro b hb x hx
    have hne:b≠x:=by
     intro rfl;rcases _mi hx with h1|h2
     . exact q.huB (h1▸hb)
     . exact _dl q._dBW hb h2
    by_contra ql;exact qg b hb x hx ⟨hne,ql⟩
   obtain ⟨b1,g,b2,l,b3,o,qk,qh,q2⟩:=_H (by have:=q.hBcard;have:=q.hm;omega:3<=q.B.card);obtain ⟨w1,q3,w2,e,q8⟩:=_3 (by have:=q._W1;have:=q.hm;omega:2<=q.W.card);let L1:=insert q.v ((q.W.erase w1).erase w2)
   have qd:m<=L1.card:=by
    have hw2':w2∈q.W.erase w1:=_mer ⟨q8.symm,e⟩;rw[_cin (fun h=>q.not_mem_W_v (_me (_me h).2).2),_ce hw2',_ce q3]
    have:=q._W1;omega
   have qe:([q.u,b1,w1,b2,w2,b3]:List V).Nodup:=by
    simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huB (h▸g),fun h=>q.not_mem_W_u (h▸q3),fun h=>q.huB (h▸l),fun h=>q.not_mem_W_u (h▸e),fun h=>q.huB (h▸o)⟩,⟨fun h=>_dl q._dBW g (h▸q3),qk,fun h=>_dl q._dBW g (h▸e),qh⟩,⟨fun h=>_dl q._dBW l (h.symm▸q3),q8,fun h=>_dl q._dBW o (h.symm▸q3)⟩,⟨fun h=>_dl q._dBW l (h▸e),q2⟩,fun h=>_dl q._dBW o (h.symm▸e)⟩
   left
   refine _7 qe ((z b1 g q.u (_mis _ _)).symm) (z b1 g w1 (_mio q3)) ((z b2 l w1 (_mio q3)).symm) (z b2 l w2 (_mio e)) ((z b3 o w2 (_mio e)).symm)
    (by have:=q.hAcard;omega) qd ?_ ?_ ?_ q.haA ?_
   . refine Finset.disjoint_insert_right.mpr ⟨q.hvA,?_⟩;exact q._dAW.mono_right (_st (_es _ _) (_es _ _))
   . intro x hx d;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
     . exact q.huA d
     . exact _dl q.hAB d g
     . exact _dl q._dAW d q3
     . exact _dl q.hAB d l
     . exact _dl q._dAW d e
     . exact _dl q.hAB d o
   . intro x hx f;rcases _mi f with rfl|hx'
     . simp only[_mc,_mn0,_of] at hx;rcases hx with h1|h2|h3|h4|h5|h6
       . exact q.huv h1.symm
       . exact q.hvB (h2.symm▸g)
       . exact q.not_mem_W_v (h3.symm▸q3)
       . exact q.hvB (h4.symm▸l)
       . exact q.not_mem_W_v (h5.symm▸e)
       . exact q.hvB (h6.symm▸o)
     . have q9:x∈q.W:=(_me (_me hx').2).2;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
       . exact q.not_mem_W_u q9
       . exact _dl q._dBW g q9
       . exact (_me (_me hx').2).1 rfl
       . exact _dl q._dBW l q9
       . exact (_me hx').1 rfl
       . exact _dl q._dBW o q9
   . intro y hy;rcases _mi hy with rfl|qn
     . exact (q.hbB b3 o).symm
     . exact z b3 o y (_mio (_me (_me qn).2).2)
lemma blue_of_x_P4_y_w (q:_P3 H n m) {x y a1 a2 b1 b2 w:V} (hx:x∈q.A0) (hy:y∈q.B0) (o:a1∈q.A.erase x) (f:a2∈q.A.erase x) (q1:a1≠a2) (g:b1∈q.B.erase y) (r:b2∈q.B.erase y) (q2:b1≠b2) (e1:Hᶜ.Adj a1 b1) (e2:Hᶜ.Adj b1 a2) (e3:Hᶜ.Adj a2 b2) (hw:w∈insert q.v q.W) (qb:Hᶜ.Adj x w) : _E Hᶜ n m 3:=by
 have e:x∈q.A:=(_mf hx).1;have d:y∈q.B:=(_mf hy).1;rw[_me0] at o f g r
 have q3:w∉q.A:=by
  rcases _mi hw with rfl|q6
  . exact q.hvA
  . exact fun h=>_dl q._dAW h q6
 have q4:w∉q.B:=by
  rcases _mi hw with rfl|q6
  . exact q.hvB
  . exact fun h=>_dl q._dBW h q6
 let L0:=insert w (((q.A.erase x).erase a1).erase a2);let L1:=((q.B.erase y).erase b1).erase b2
 have qc:n<=L0.card:=by
  have h1:a1∈q.A.erase x:=_mer o;have h2:a2∈(q.A.erase x).erase a1:=_mer ⟨q1.symm,_mer f⟩;rw[_cin (fun h=>q3 (_me (_me (_me h).2).2).2),_ce h2,_ce h1,_ce e,q.hAcard];omega
 have q9:m<=L1.card:=by
  have h1:b1∈q.B.erase y:=_mer g;have h2:b2∈(q.B.erase y).erase b1:=_mer ⟨q2.symm,_mer r⟩;rw[_ce h2,_ce h1,_ce d,q.hBcard];omega
 have qa:([x,a1,b1,a2,b2,y]:List V).Nodup:=by
  simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨o.1.symm,fun h=>_dl q.hAB e (h▸g.2),f.1.symm,fun h=>_dl q.hAB e (h▸r.2),fun h=>_dl q.hAB e (h▸d)⟩,⟨fun h=>_dl q.hAB o.2 (h▸g.2),q1,fun h=>_dl q.hAB o.2 (h▸r.2),fun h=>_dl q.hAB o.2 (h▸d)⟩,⟨fun h=>_dl q.hAB f.2 (h.symm▸g.2),q2,g.1⟩,⟨fun h=>_dl q.hAB f.2 (h▸r.2),fun h=>_dl q.hAB f.2 (h▸d)⟩,r.1⟩
 refine _7 qa (q.mem_A0_blue hx o.2 o.1.symm) e1 e2 e3
  ((q.mem_B0_blue hy r.2 r.1.symm).symm) qc q9 ?_ ?_ ?_ ?_ ?_
 . refine Finset.disjoint_insert_left.mpr ⟨fun h=>q4 (_me (_me (_me h).2).2).2,?_⟩;exact q.hAB.mono (_st (_es _ _) (_st (_es _ _) (_es _ _))) (_st (_es _ _) (_st (_es _ _) (_es _ _)))
 . intro z hz q7;rcases _mi q7 with rfl|hz'
   . simp only[_mc,_mn0,_of] at hz
     rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first|exact q3 e|exact q3 o.2|exact q3 f.2|exact q4 g.2|exact q4 r.2|exact q4 d
   . have q8:z∈q.A:=(_me (_me (_me hz').2).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
     . exact (_me (_me (_me hz').2).2).1 rfl
     . exact (_me (_me hz').2).1 rfl
     . exact _dl q.hAB q8 g.2
     . exact (_me hz').1 rfl
     . exact _dl q.hAB q8 r.2
     . exact _dl q.hAB q8 d
 . intro z hz l;have q5:z∈q.B:=(_me (_me (_me l).2).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
   . exact _dl q.hAB e q5
   . exact _dl q.hAB o.2 q5
   . exact (_me (_me l).2).1 rfl
   . exact _dl q.hAB f.2 q5
   . exact (_me l).1 rfl
   . exact (_me (_me (_me l).2).2).1 rfl
 . intro z hz;rcases _mi hz with rfl|hz'
   . exact qb
   . have q0:=_me (_me (_me hz').2).2;exact q.mem_A0_blue hx q0.2 q0.1.symm
 . intro z hz;have q0:=_me (_me (_me hz).2).2;exact q.mem_B0_blue hy q0.2 q0.1.symm
lemma lemma37 (q:_P3 H n m) (o:q.A0=∅) (w:q.B0=∅) : _M H n m 3:=by
 by_cases z : ∃ a∈q.A,∃ b∈q.B,H.Adj a b
 . rcases z with ⟨a,l,b,g,r⟩;exact Or.inl (q.lemma34 (_msr ⟨l,by simp[o]⟩) (_msr ⟨g,by simp[w]⟩) r)
 . push Not at z;exact q.lemma36 fun a l b g=>⟨fun h=>_dl q.hAB l (h▸g),z a l b g⟩
lemma lemma38 (q:_P3 H n m) (qT:q.A0.Nonempty) (qU:q.B0.Nonempty) : _M H n m 3:=by
 obtain ⟨x,qu⟩:=qT;obtain ⟨y,qv⟩:=qU;have g:x∈q.A:=(_mf qu).1;have qA:y∈q.B:=(_mf qv).1
 by_cases qw : 2<=q.A1.card/\2<=q.B1.card
 .
  by_cases qk : ∃ a∈q.A1,∃ b∈q.B1,H.Adj a b
  . rcases qk with ⟨a,ha,b,hb,qW⟩;exact Or.inl (q.lemma34 ha hb qW)
  . push Not at qk
    have q8:∀ a∈q.A1,∀ b∈q.B1,Hᶜ.Adj a b:=fun a ha b hb =>
     ⟨fun h=>_dl q.hAB (_ms ha).1 (h▸(_ms hb).1),qk a ha b hb⟩
    obtain ⟨a1,qc,a2,qj,q6⟩:=_3 qw.1;obtain ⟨b1,q9,b2,qe,e⟩:=_3 qw.2
    have qs:a1∈q.A.erase x:=_mer
     ⟨fun h=>(_ms qc).2 (h▸qu),(_ms qc).1⟩
    have qP:a2∈q.A.erase x:=_mer
     ⟨fun h=>(_ms qj).2 (h▸qu),(_ms qj).1⟩
    have f:b1∈q.B.erase y:=_mer
     ⟨fun h=>(_ms q9).2 (h▸qv),(_ms q9).1⟩
    have r:b2∈q.B.erase y:=_mer
     ⟨fun h=>(_ms qe).2 (h▸qv),(_ms qe).1⟩
    by_cases qz : ∃ w∈insert q.v q.W,Hᶜ.Adj x w
    . rcases qz with ⟨w,hw,qC⟩;exact Or.inr (q.blue_of_x_P4_y_w qu qv qs qP q6 f r e (q8 a1 qc b1 q9) ((q8 a2 qj b1 q9).symm) (q8 a2 qj b2 qe) hw qC)
    . push Not at qz
      have qm:∀ w∈insert q.v q.W,H.Adj x w:=by
       intro w hw
       have hne:x≠w:=by
        intro rfl;rcases _mi hw with h1|h2
        . exact q.hvA (h1▸g)
        . exact _dl q._dAW g h2
       by_contra qy;exact qz w hw ⟨hne,qy⟩
      by_cases qN : ∃ w∈q.W,∃ b∈q.B1,H.Adj w b
      . rcases qN with ⟨w,hw,b,hb,qq⟩;obtain ⟨b',qf,qx,hbb'⟩:=q.mem_B1_exists hb;have hbB:b∈q.B:=(_ms hb).1;let L0:=q.A.erase x;let L1:=(q.B.erase b).erase b';have qp:n<=L0.card:=by rw[_ce g,q.hAcard];omega
        have qt:m<=L1.card:=by rw[_ce (_mer ⟨qx,qf⟩),_ce hbB,q.hBcard];omega
        have qn:([q.u,x,w,b,b',q.v]:List V).Nodup:=by
         simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸g),fun h=>q.not_mem_W_u (h▸hw),fun h=>q.huB (h▸hbB),fun h=>q.huB (h▸qf),q.huv⟩,⟨fun h=>_dl q._dAW g (h▸hw),fun h=>_dl q.hAB g (h▸hbB),fun h=>_dl q.hAB g (h▸qf),fun h=>q.hvA (h.symm▸g)⟩,⟨fun h=>_dl q._dBW hbB (h.symm▸hw),fun h=>_dl q._dBW qf (h.symm▸hw),fun h=>q.not_mem_W_v (h▸hw)⟩,⟨qx.symm,fun h=>q.hvB (h.symm▸hbB)⟩,fun h=>q.hvB (h.symm▸qf)⟩
        left
        refine _7 qn (q.haA x g) (qm w (_mio hw))
         qq hbb' ((q.hbB b' qf).symm) qp qt
         (q.hAB.mono (_es _ _) (_st (_es _ _) (_es _ _)))
         ?_ ?_ (fun z hz=>q.haA z (_me hz).2)
         (fun z hz=>q.hbB z (_me (_me hz).2).2)
        . intro z hz o;have q2:z∈q.A:=(_me o).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact q.huA q2
          . exact (_me o).1 rfl
          . exact _dl q._dAW q2 hw
          . exact _dl q.hAB q2 hbB
          . exact _dl q.hAB q2 qf
          . exact q.hvA q2
        . intro z hz d;have qa:z∈q.B:=(_me (_me d).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact q.huB qa
          . exact _dl q.hAB g qa
          . exact _dl q._dBW qa hw
          . exact (_me (_me d).2).1 rfl
          . exact (_me d).1 rfl
          . exact q.hvB qa
      .
       push Not at qN
       have qd:∀ w∈q.W,∀ b∈q.B1,Hᶜ.Adj w b:=fun w hw b hb =>
        ⟨fun h=>_dl q._dBW (_ms hb).1 (h▸hw),qN w hw b hb⟩
       obtain ⟨w,hw⟩:=_cp (by have:=q._W1;have:=q.hm;omega:0<q.W.card);have q0:a1∈q.A:=(_ms qc).1;have q3:b1∈q.B:=(_ms q9).1;have q1:b2∈q.B:=(_ms qe).1;let L0:=(q.A.erase x).erase a1;let L1:=((q.B.erase y).erase b1).erase b2;have qp:n<=L0.card:=by rw[_ce qs,_ce g,q.hAcard];omega
       have qt:m<=L1.card:=by rw[_ce (_mer ⟨e.symm,r⟩),_ce f,_ce qA,q.hBcard];omega
       have qn:([x,a1,b1,w,b2,y]:List V).Nodup:=by
        simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨(_me qs).1.symm,fun h=>_dl q.hAB g (h▸q3),fun h=>_dl q._dAW g (h▸hw),fun h=>_dl q.hAB g (h▸q1),fun h=>_dl q.hAB g (h▸qA)⟩,⟨fun h=>_dl q.hAB q0 (h▸q3),fun h=>_dl q._dAW q0 (h▸hw),fun h=>_dl q.hAB q0 (h▸q1),fun h=>_dl q.hAB q0 (h▸qA)⟩,⟨fun h=>_dl q._dBW q3 (h▸hw),e,(_me f).1⟩,⟨fun h=>_dl q._dBW q1 (h.symm▸hw),fun h=>_dl q._dBW qA (h.symm▸hw)⟩,(_me r).1⟩
       right
       refine _7 qn (q.mem_A0_blue qu q0 (_me qs).1.symm) (q8 a1 qc b1 q9) ((qd w hw b1 q9).symm) (qd w hw b2 qe) ((q.mem_B0_blue qv q1 (_me r).1.symm).symm)
        qp qt (q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
        ?_ ?_
        (fun z hz=>q.mem_A0_blue qu (_me (_me hz).2).2 (_me (_me hz).2).1.symm)
        (fun z hz=>q.mem_B0_blue qv (_me (_me (_me hz).2).2).2 (_me (_me (_me hz).2).2).1.symm)
       . intro z hz o;have q2:z∈q.A:=(_me (_me o).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
         . exact (_me (_me o).2).1 rfl
         . exact (_me o).1 rfl
         . exact _dl q.hAB q2 q3
         . exact _dl q._dAW q2 hw
         . exact _dl q.hAB q2 q1
         . exact _dl q.hAB q2 qA
       . intro z hz d;have qa:z∈q.B:=(_me (_me (_me d).2).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
         . exact _dl q.hAB g qa
         . exact _dl q.hAB q0 qa
         . exact (_me (_me d).2).1 rfl
         . exact _dl q._dBW qa hw
         . exact (_me d).1 rfl
         . exact (_me (_me (_me d).2).2).1 rfl
 .
  have qV:q.B1=∅\/q.A1=∅:=by
   by_cases q9 : q.B1.card<=1
   . exact Or.inl (q.B1_eq_empty_of_card_le_one q9)
   . exact Or.inr (q.A1_eq_empty_of_card_le_one (by omega))
  rcases qV with qh|qi
  .
   have q4:∀ b∈q.B,∀ b'∈q.B,b≠b'->Hᶜ.Adj b b':=by
    intro b hb b' hb' hne
    have qS:b∈q.B0:=by
     by_contra qJ
     have:b∈q.B1:=_msr ⟨hb,qJ⟩;simp[qh] at this
    exact q.mem_B0_blue qS hb' hne
   have qQ:=_06 H (q.hAB.mono (_es _ _) (_es _ _)) (by rw[_ce g,q.hAcard];have:=q.hm;have:=q.hmn;omega) (by rw[_ce qA,q.hBcard];have:=q.hm;omega)
   rcases qQ with ⟨a1,qc,a2,qj,b1,q9,b2,qe,q6,e,e1,e2,e3⟩ |
    ⟨a1,qc,a2,qj,y1,hy1,y2,hy2,q6,hy12,e1,e2,e3⟩
   . exact Or.inl (q.lemma33 (_me qc).2 (_me qj).2 (_me q9).2 (_me qe).2 q6 e e1 e2 e3)
   . by_cases qz : ∃ w∈insert q.v q.W,Hᶜ.Adj x w
     . rcases qz with ⟨w,hw,qC⟩;exact Or.inr (q.blue_of_x_P4_y_w qu qv qc qj q6 hy1 hy2 hy12 e1 e2 e3 hw qC)
     . push Not at qz
       have qm:∀ w∈insert q.v q.W,H.Adj x w:=by
        intro w hw
        have hne:x≠w:=by
         intro rfl;rcases _mi hw with h1|h2
         . exact q.hvA (h1▸g)
         . exact _dl q._dAW g h2
        by_contra qy;exact qz w hw ⟨hne,qy⟩
       have qb:y1∈q.B:=(_me hy1).2;have q0:a1∈q.A:=(_me qc).2
       by_cases qO : ∃ b3∈q.B.erase y1,∃ w∈insert q.u q.W,Hᶜ.Adj b3 w
       . rcases qO with ⟨b3,q5,w,hw,qK⟩;rw[_me0] at q5
         obtain ⟨b1,f,b2,r,e⟩:=_3
          (by rw[_ce (_mer q5),
           _ce qb,q.hBcard];have:=q.hm;omega :
           2<=((q.B.erase y1).erase b3).card)
         rw[_me0,_me0] at f r
         have qH:w∉q.A:=by
          rcases _mi hw with rfl|qG
          . exact q.huA
          . exact fun h=>_dl q._dAW h qG
         have qF:w∉q.B:=by
          rcases _mi hw with rfl|qG
          . exact q.huB
          . exact fun h=>_dl q._dBW h qG
         let L0:=(q.A.erase x).erase a1;let L1:=insert w ((((q.B.erase y1).erase b1).erase b2).erase b3);have qp:n<=L0.card:=by rw[_ce qc,_ce g,q.hAcard];omega
         have qt:m<=L1.card:=by
          have h1:b1∈q.B.erase y1:=_mer f.2
          have h2:b2∈(q.B.erase y1).erase b1 :=
           _mer ⟨e.symm,_mer r.2⟩
          have h3:b3∈((q.B.erase y1).erase b1).erase b2 :=
           _mer ⟨r.1.symm,_mer ⟨f.1.symm,_mer q5⟩⟩
          rw[_cin (fun h=>qF (_me (_me (_me (_me h).2).2).2).2),_ce h3,_ce h2,_ce h1,_ce qb,q.hBcard];omega
         have qn:([x,a1,y1,b1,b2,b3]:List V).Nodup:=by
          simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨(_me qc).1.symm,fun h=>_dl q.hAB g (h▸qb),fun h=>_dl q.hAB g (h▸f.2.2),fun h=>_dl q.hAB g (h▸r.2.2),fun h=>_dl q.hAB g (h▸q5.2)⟩,⟨fun h=>_dl q.hAB q0 (h▸qb),fun h=>_dl q.hAB q0 (h▸f.2.2),fun h=>_dl q.hAB q0 (h▸r.2.2),fun h=>_dl q.hAB q0 (h▸q5.2)⟩,⟨f.2.1.symm,r.2.1.symm,q5.1.symm⟩,⟨e,f.1⟩,r.1⟩
         right
         refine _7 qn (q.mem_A0_blue qu q0 (_me qc).1.symm)
          e1 (q4 y1 qb b1 f.2.2 f.2.1.symm) (q4 b1 f.2.2 b2 r.2.2 e)
          (q4 b2 r.2.2 b3 q5.2 r.1) qp qt ?_ ?_ ?_
          (fun z hz=>q.mem_A0_blue qu (_me (_me hz).2).2 (_me (_me hz).2).1.symm) ?_
         . refine Finset.disjoint_insert_right.mpr ⟨fun h=>qH (_me (_me h).2).2,?_⟩;exact q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
         . intro z hz o;have q2:z∈q.A:=(_me (_me o).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
           . exact (_me (_me o).2).1 rfl
           . exact (_me o).1 rfl
           . exact _dl q.hAB q2 qb
           . exact _dl q.hAB q2 f.2.2
           . exact _dl q.hAB q2 r.2.2
           . exact _dl q.hAB q2 q5.2
         . intro z hz d;rcases _mi d with rfl|hz'
           . simp only[_mc,_mn0,_of] at hz
             rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
              first|exact qH g|exact qH q0|exact qF qb|exact qF f.2.2|exact qF r.2.2|exact qF q5.2
           . have qa:z∈q.B:=(_me (_me (_me (_me hz').2).2).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
             . exact _dl q.hAB g qa
             . exact _dl q.hAB q0 qa
             . exact (_me (_me (_me (_me hz').2).2).2).1 rfl
             . exact (_me (_me (_me hz').2).2).1 rfl
             . exact (_me (_me hz').2).1 rfl
             . exact (_me hz').1 rfl
         . intro z hz;rcases _mi hz with rfl|hz'
           . exact qK
           . exact q4 b3 q5.2 z
              (_me (_me (_me (_me hz').2).2).2).2
              (_me hz').1.symm
       .
        push Not at qO
        have q7:∀ b∈q.B.erase y1,∀ w∈insert q.u q.W,H.Adj b w:=by
         intro b hb w hw;have hbB:b∈q.B:=(_me hb).2
         have hne:b≠w:=by
          intro rfl;rcases _mi hw with h1|h2
          . exact q.huB (h1▸hbB)
          . exact _dl q._dBW hbB h2
         by_contra qy;exact qO b hb w hw ⟨hne,qy⟩
        obtain ⟨b1,q9,b2,qe,e⟩:=_3
         (by rw[_ce qb,q.hBcard];have:=q.hm;omega :
          2<=(q.B.erase y1).card)
        obtain ⟨w1,qo,w2,qr,qE⟩:=_3 (by have:=q._W1;have:=q.hm;omega:2<=q.W.card);have q3:b1∈q.B:=(_me q9).2;have q1:b2∈q.B:=(_me qe).2;let L0:=q.A.erase x;let L1:=insert q.v ((q.W.erase w1).erase w2);have qp:n<=L0.card:=by rw[_ce g,q.hAcard];omega
        have qt:m<=L1.card:=by
         rw[_cin (fun h=>q.not_mem_W_v (_me (_me h).2).2),_ce (_mer ⟨qE.symm,qr⟩),_ce qo]
         have:=q._W1;omega
        have qn:([q.u,x,w1,b1,w2,b2]:List V).Nodup:=by
         simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸g),fun h=>q.not_mem_W_u (h▸qo),fun h=>q.huB (h▸q3),fun h=>q.not_mem_W_u (h▸qr),fun h=>q.huB (h▸q1)⟩,⟨fun h=>_dl q._dAW g (h▸qo),fun h=>_dl q.hAB g (h▸q3),fun h=>_dl q._dAW g (h▸qr),fun h=>_dl q.hAB g (h▸q1)⟩,⟨fun h=>_dl q._dBW q3 (h.symm▸qo),qE,fun h=>_dl q._dBW q1 (h.symm▸qo)⟩,⟨fun h=>_dl q._dBW q3 (h▸qr),e⟩,fun h=>_dl q._dBW q1 (h.symm▸qr)⟩
        left
        refine _7 qn (q.haA x g) (qm w1 (_mio qo)) ((q7 b1 q9 w1 (_mio qo)).symm) (q7 b1 q9 w2 (_mio qr)) ((q7 b2 qe w2 (_mio qr)).symm)
         qp qt ?_ ?_ ?_ (fun z hz=>q.haA z (_me hz).2) ?_
        . refine Finset.disjoint_insert_right.mpr ⟨fun h=>q.hvA (_me h).2,?_⟩;exact q._dAW.mono (_es _ _) (_st (_es _ _) (_es _ _))
        . intro z hz o;have q2:z∈q.A:=(_me o).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact q.huA q2
          . exact (_me o).1 rfl
          . exact _dl q._dAW q2 qo
          . exact _dl q.hAB q2 q3
          . exact _dl q._dAW q2 qr
          . exact _dl q.hAB q2 q1
        . intro z hz d;rcases _mi d with rfl|hz'
          . simp only[_mc,_mn0,_of] at hz;rcases hz with h1|h2|h3|h4|h5|h6
            . exact q.huv h1.symm
            . exact q.hvA (h2.symm▸g)
            . exact q.not_mem_W_v (h3.symm▸qo)
            . exact q.hvB (h4.symm▸q3)
            . exact q.not_mem_W_v (h5.symm▸qr)
            . exact q.hvB (h6.symm▸q1)
          . have qD:z∈q.W:=(_me (_me hz').2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
            . exact q.not_mem_W_u qD
            . exact _dl q._dAW g qD
            . exact (_me (_me hz').2).1 rfl
            . exact _dl q._dBW q3 qD
            . exact (_me hz').1 rfl
            . exact _dl q._dBW q1 qD
        . intro z hz;rcases _mi hz with rfl|qD
          . exact (q.hbB b2 q1).symm
          . exact q7 b2 qe z (_mio (_me (_me qD).2).2)
  .
   have qB:∀ a∈q.A,a∈q.A0:=fun a ha=>by
    by_contra qM
    have:a∈q.A1:=_msr ⟨ha,qM⟩;simp[qi] at this
   by_cases qL : ∃ a∈q.A,∃ w∈insert q.v q.W,Hᶜ.Adj a w
   . rcases qL with ⟨a,ha,w,hw,qR⟩;have qQ:=_06 H (q.hAB.mono (_es _ _) (_es _ _)) (by rw[_ce ha,q.hAcard];have:=q.hm;have:=q.hmn;omega) (by rw[_ce qA,q.hBcard];have:=q.hm;omega)
     rcases qQ with ⟨a1,qc,a2,qj,b1,q9,b2,qe,q6,e,e1,e2,e3⟩ |
      ⟨a1,qc,a2,qj,b1,q9,b2,qe,q6,e,e1,e2,e3⟩
     . exact Or.inl (q.lemma33 (_me qc).2 (_me qj).2 (_me q9).2 (_me qe).2 q6 e e1 e2 e3)
     . exact Or.inr (q.blue_of_x_P4_y_w (qB a ha) qv qc qj q6 q9 qe e e1 e2 e3 hw qR)
   . push Not at qL
     have ql:∀ a∈q.A,∀ w∈insert q.v q.W,H.Adj a w:=by
      intro a ha w hw
      have hne:a≠w:=by
       intro rfl;rcases _mi hw with h1|h2
       . exact q.hvA (h1▸ha)
       . exact _dl q._dAW ha h2
      by_contra qy;exact qL a ha w hw ⟨hne,qy⟩
     by_cases qg : ∃ a'∈q.A,∃ b∈q.B,H.Adj a' b
     . rcases qg with ⟨a',ha',b,hb,qI⟩
       obtain ⟨a'',l⟩:=_cp
        (by rw[_ce ha',q.hAcard];have:=q.hm;have:=q.hmn;omega :
         0<(q.A.erase a').card)
       rw[_me0] at l;obtain ⟨w,hw⟩:=_cp (by have:=q._W1;have:=q.hm;omega:0<q.W.card);let L0:=(q.A.erase a'').erase a';let L1:=q.B.erase b;have qp:n<=L0.card:=by rw[_ce (_mer ⟨l.1.symm,ha'⟩),_ce l.2,q.hAcard];omega
       have qt:m<=L1.card:=by rw[_ce hb,q.hBcard];omega
       have qn:([q.u,a'',w,a',b,q.v]:List V).Nodup:=by
        simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸l.2),fun h=>q.not_mem_W_u (h▸hw),fun h=>q.huA (h▸ha'),fun h=>q.huB (h▸hb),q.huv⟩,⟨fun h=>_dl q._dAW l.2 (h▸hw),l.1,fun h=>_dl q.hAB l.2 (h▸hb),fun h=>q.hvA (h.symm▸l.2)⟩,⟨fun h=>_dl q._dAW ha' (h.symm▸hw),fun h=>_dl q._dBW hb (h.symm▸hw),fun h=>q.not_mem_W_v (h▸hw)⟩,⟨fun h=>_dl q.hAB ha' (h▸hb),fun h=>q.hvA (h.symm▸ha')⟩,fun h=>q.hvB (h.symm▸hb)⟩
       left
       refine _7 qn (q.haA a'' l.2) (ql a'' l.2 w (_mio hw)) ((ql a' ha' w (_mio hw)).symm) qI ((q.hbB b hb).symm)
        qp qt (q.hAB.mono (_st (_es _ _) (_es _ _)) (_es _ _)) ?_ ?_
        (fun z hz=>q.haA z (_me (_me hz).2).2)
        (fun z hz=>q.hbB z (_me hz).2)
       . intro z hz o;have q2:z∈q.A:=(_me (_me o).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
         . exact q.huA q2
         . exact (_me (_me o).2).1 rfl
         . exact _dl q._dAW q2 hw
         . exact (_me o).1 rfl
         . exact _dl q.hAB q2 hb
         . exact q.hvA q2
       . intro z hz d;have qa:z∈q.B:=(_me d).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
         . exact q.huB qa
         . exact _dl q.hAB l.2 qa
         . exact _dl q._dBW qa hw
         . exact _dl q.hAB ha' qa
         . exact (_me d).1 rfl
         . exact q.hvB qa
     . push Not at qg
       exact q.lemma36 fun a ha b hb =>
        ⟨fun h=>_dl q.hAB ha (h▸hb),qg a ha b hb⟩
lemma lemma39 (q:_P3 H n m) (k2:q.A0.Nonempty) (k0:q.B0=∅) : _M H n m 3:=by
 obtain ⟨x,qU⟩:=k2;have d:x∈q.A:=(_mf qU).1
 have qN:∀ b∈q.B,1<=_0 H q.B b:=fun b hb=>by
  by_contra h0
  have:b∈q.B0:=_mfr ⟨hb,by omega⟩;simp[k0] at this
 by_cases qH : ∃ z∈q.B,_0 H q.B z=1
 . rcases qH with ⟨z,q0,qZ⟩;obtain ⟨z',hz'⟩:=_cp (by rw[show (_2 H q.B z).card=1 from qZ];omega);rw[_1] at hz';have hzz':z≠z':=H.ne_of_adj hz'.2
   have qa:∀ b∈q.B,b≠z->b≠z'->Hᶜ.Adj z b:=by
    intro b hb qF hbz';refine ⟨qF.symm,fun k5=>?_⟩;have h1:b∈_2 H q.B z:=_1.mpr ⟨hb,k5⟩;have h2:z'∈_2 H q.B z:=_1.mpr hz'
    have:2<=(_2 H q.B z).card:=Finset.one_lt_card.mpr ⟨b,h1,z',h2,hbz'⟩;unfold _0 at qZ;omega
   let B':=(q.B.erase z).erase z';have q5:B'.card=m+1:=by rw[_ce (_mer ⟨hzz'.symm,hz'.1⟩),_ce q0,q.hBcard];omega
   have k8:=_06 H (q.hAB.mono (_es _ _) (_st (_es _ _) (_es _ _))) (by rw[_ce d,q.hAcard];have:=q.hm;have:=q.hmn;omega) (by change 3<=B'.card;have:=q.hm;omega)
   rcases k8 with ⟨a1,qc,a2,qb,b1,qm,b2,qq,qf,q7,e1,e2,e3⟩ |
    ⟨a1,qc,a2,qb,b1,qm,b2,qq,qf,q7,e1,e2,e3⟩
   . exact Or.inl (q.lemma33 (_me qc).2 (_me qb).2 (_me (_me qm).2).2 (_me (_me qq).2).2 qf q7 e1 e2 e3)
   .
    by_cases q6 : ∃ w1∈q.W,∃ w2∈q.W,w1≠w2/\Hᶜ.Adj x w1/\Hᶜ.Adj z w2
    . rcases q6 with ⟨w1,q8,w2,qd,qK,qz,qA⟩;rw[_me0] at qc qb;have q3:=(_me (_me qm).2).2;have q2:=(_me (_me qq).2).2;have qX:b1≠z:=(_me (_me qm).2).1;have qy:b2≠z:=(_me (_me qq).2).1;have hb2z':b2≠z':=(_me qq).1;let L0:=insert w1 (((q.A.erase x).erase a1).erase a2);let L1:=insert w2 ((B'.erase b1).erase b2)
      have qo:n<=L0.card:=by
       have h1:a1∈q.A.erase x:=_mer qc;have h2:a2∈(q.A.erase x).erase a1:=_mer ⟨qf.symm,_mer qb⟩;rw[_cin (fun h=>_dl q._dAW (_me (_me (_me h).2).2).2 q8),_ce h2,_ce h1,_ce d,q.hAcard];omega
      have qp:m<=L1.card:=by
       have h2:b2∈B'.erase b1:=_mer ⟨q7.symm,qq⟩;rw[_cin (fun h=>_dl q._dBW (_me (_me (_me (_me h).2).2).2).2 qd),_ce h2,_ce qm,q5];omega
      have qn:([x,a1,b1,a2,b2,z]:List V).Nodup:=by
       simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨qc.1.symm,fun h=>_dl q.hAB d (h▸q3),qb.1.symm,fun h=>_dl q.hAB d (h▸q2),fun h=>_dl q.hAB d (h▸q0)⟩,⟨fun h=>_dl q.hAB qc.2 (h▸q3),qf,fun h=>_dl q.hAB qc.2 (h▸q2),fun h=>_dl q.hAB qc.2 (h▸q0)⟩,⟨fun h=>_dl q.hAB qb.2 (h.symm▸q3),q7,qX⟩,⟨fun h=>_dl q.hAB qb.2 (h▸q2),fun h=>_dl q.hAB qb.2 (h▸q0)⟩,qy⟩
      right
      refine _7 qn (q.mem_A0_blue qU qc.2 qc.1.symm) e1 e2 e3
       ((qa b2 q2 qy hb2z').symm) qo qp ?_ ?_ ?_ ?_ ?_
      . refine Finset.disjoint_insert_left.mpr ⟨fun h=>?_,?_⟩
        . rcases _mi h with rfl|h'
          . exact qK rfl
          . exact _dl q._dBW
             (_me (_me (_me (_me h').2).2).2).2 q8
        . refine Finset.disjoint_insert_right.mpr ⟨fun h=>_dl q._dAW (_me (_me (_me h).2).2).2 qd,?_⟩;exact q.hAB.mono (_st (_es _ _) (_st (_es _ _) (_es _ _))) (_st (_es _ _) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
      . intro y hy o;rcases _mi o with rfl|hy'
        . simp only[_mc,_mn0,_of] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;>
           first|exact _dl q._dAW d q8|exact _dl q._dAW qc.2 q8|exact _dl q._dAW qb.2 q8|exact _dl q._dBW q3 q8|exact _dl q._dBW q2 q8|exact _dl q._dBW q0 q8
        . have e:y∈q.A:=(_me (_me (_me hy').2).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
          . exact (_me (_me (_me hy').2).2).1 rfl
          . exact (_me (_me hy').2).1 rfl
          . exact _dl q.hAB e q3
          . exact (_me hy').1 rfl
          . exact _dl q.hAB e q2
          . exact _dl q.hAB e q0
      . intro y hy r;rcases _mi r with rfl|hy'
        . simp only[_mc,_mn0,_of] at hy
          rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;>
           first|exact _dl q._dAW d qd|exact _dl q._dAW qc.2 qd|exact _dl q._dAW qb.2 qd|exact _dl q._dBW q3 qd|exact _dl q._dBW q2 qd|exact _dl q._dBW q0 qd
        . have q1:y∈q.B:=(_me (_me (_me (_me hy').2).2).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
          . exact _dl q.hAB d q1
          . exact _dl q.hAB qc.2 q1
          . exact (_me (_me hy').2).1 rfl
          . exact _dl q.hAB qb.2 q1
          . exact (_me hy').1 rfl
          . exact (_me (_me (_me (_me hy').2).2).2).1 rfl
      . intro y hy;rcases _mi hy with rfl|hy'
        . exact qz
        . have qu:=_me (_me (_me hy').2).2;exact q.mem_A0_blue qU qu.2 qu.1.symm
      . intro y hy;rcases _mi hy with qV|hy'
        . rw[qV];exact qA
        . have qu:=_me (_me (_me hy').2).2;have qJ:=_me qu.2;exact qa y qJ.2 qJ.1 qu.1
    .
     by_cases l : ∃ w∈q.W,H.Adj x w/\H.Adj z w
     . rcases l with ⟨w,hw,qE,qD⟩;let L0:=q.A.erase x;let L1:=(q.B.erase z).erase z';have qo:n<=L0.card:=by rw[_ce d,q.hAcard];omega
       have qp:m<=L1.card:=by rw[_ce (_mer ⟨hzz'.symm,hz'.1⟩),_ce q0,q.hBcard];omega
       have qn:([q.u,x,w,z,z',q.v]:List V).Nodup:=by
        simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸d),fun h=>q.not_mem_W_u (h▸hw),fun h=>q.huB (h▸q0),fun h=>q.huB (h▸hz'.1),q.huv⟩,⟨fun h=>_dl q._dAW d (h▸hw),fun h=>_dl q.hAB d (h▸q0),fun h=>_dl q.hAB d (h▸hz'.1),fun h=>q.hvA (h.symm▸d)⟩,⟨fun h=>_dl q._dBW q0 (h.symm▸hw),fun h=>_dl q._dBW hz'.1 (h.symm▸hw),fun h=>q.not_mem_W_v (h▸hw)⟩,⟨hzz',fun h=>q.hvB (h.symm▸q0)⟩,fun h=>q.hvB (h.symm▸hz'.1)⟩
       left
       refine _7 qn (q.haA x d) qE (qD.symm) hz'.2 ((q.hbB z' hz'.1).symm)
        qo qp (q.hAB.mono (_es _ _) (_st (_es _ _) (_es _ _)))
        ?_ ?_ (fun y hy=>q.haA y (_me hy).2)
        (fun y hy=>q.hbB y (_me (_me hy).2).2)
       . intro y hy o;have e:y∈q.A:=(_me o).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
         . exact q.huA e
         . exact (_me o).1 rfl
         . exact _dl q._dAW e hw
         . exact _dl q.hAB e q0
         . exact _dl q.hAB e hz'.1
         . exact q.hvA e
       . intro y hy r;have q1:y∈q.B:=(_me (_me r).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
         . exact q.huB q1
         . exact _dl q.hAB d q1
         . exact _dl q._dBW q1 hw
         . exact (_me (_me r).2).1 rfl
         . exact (_me r).1 rfl
         . exact q.hvB q1
     .
      push Not at q6 l
      have qM:(∀ w∈q.W,H.Adj x w/\Hᶜ.Adj z w)\/(∀ w∈q.W,Hᶜ.Adj x w/\H.Adj z w):=by
       by_cases qh : ∃ w1∈q.W,Hᶜ.Adj x w1
       . rcases qh with ⟨w1,q8,qz⟩
         by_cases qi : ∃ w2∈q.W,Hᶜ.Adj z w2
         . rcases qi with ⟨w2,qd,qA⟩;have qY:w1=w2:=by by_contra hne;exact q6 w1 q8 w2 qd hne qz qA
           subst qY
           obtain ⟨w',hw'⟩:=_cp
            (by rw[_ce q8];have:=q._W1;have:=q.hm;omega :
             0<(q.W.erase w1).card)
           rw[_me0] at hw'
           have hxw':H.Adj x w':=by
            by_contra qr;exact q6 w' hw'.2 w1 q8 hw'.1 ⟨fun h=>_dl q._dAW d (h▸hw'.2),qr⟩ qA
           have hzw':H.Adj z w':=by
            by_contra qr;exact q6 w1 q8 w' hw'.2 hw'.1.symm qz ⟨fun h=>_dl q._dBW q0 (h▸hw'.2),qr⟩
           exact _fe (l w' hw'.2 hxw' hzw')
         . push Not at qi
           right;intro w hw
           have qD:H.Adj z w:=by
            by_contra qr;exact qi w hw ⟨fun h=>_dl q._dBW q0 (h▸hw),qr⟩
           have qE:Hᶜ.Adj x w:=⟨fun h=>_dl q._dAW d (h▸hw),fun qL=>l w hw qL qD⟩;exact ⟨qE,qD⟩
       . push Not at qh
         left;intro w hw
         have qE:H.Adj x w:=by
          by_contra qr;exact qh w hw ⟨fun h=>_dl q._dAW d (h▸hw),qr⟩
         have qD:Hᶜ.Adj z w:=⟨fun h=>_dl q._dBW q0 (h▸hw),fun qL=>l w hw qE qL⟩;exact ⟨qE,qD⟩
      rcases qM with qw|qx
      .
       by_cases qj : ∃ w∈q.W,∃ b∈q.B,H.Adj w b
       . rcases qj with ⟨w,hw,b,hb,k6⟩;have qm:b∈q.B1:=_msr ⟨hb,by simp[k0]⟩;obtain ⟨b',g,qG,hbb'⟩:=q.mem_B1_exists qm;let L0:=q.A.erase x;let L1:=(q.B.erase b).erase b';have qo:n<=L0.card:=by rw[_ce d,q.hAcard];omega
         have qp:m<=L1.card:=by rw[_ce (_mer ⟨qG,g⟩),_ce hb,q.hBcard];omega
         have qn:([q.u,x,w,b,b',q.v]:List V).Nodup:=by
          simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸d),fun h=>q.not_mem_W_u (h▸hw),fun h=>q.huB (h▸hb),fun h=>q.huB (h▸g),q.huv⟩,⟨fun h=>_dl q._dAW d (h▸hw),fun h=>_dl q.hAB d (h▸hb),fun h=>_dl q.hAB d (h▸g),fun h=>q.hvA (h.symm▸d)⟩,⟨fun h=>_dl q._dBW hb (h.symm▸hw),fun h=>_dl q._dBW g (h.symm▸hw),fun h=>q.not_mem_W_v (h▸hw)⟩,⟨qG.symm,fun h=>q.hvB (h.symm▸hb)⟩,fun h=>q.hvB (h.symm▸g)⟩
         left
         refine _7 qn (q.haA x d) (qw w hw).1 k6 hbb'
          ((q.hbB b' g).symm) qo qp
          (q.hAB.mono (_es _ _) (_st (_es _ _) (_es _ _)))
          ?_ ?_ (fun y hy=>q.haA y (_me hy).2)
          (fun y hy=>q.hbB y (_me (_me hy).2).2)
         . intro y hy o;have e:y∈q.A:=(_me o).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
           . exact q.huA e
           . exact (_me o).1 rfl
           . exact _dl q._dAW e hw
           . exact _dl q.hAB e hb
           . exact _dl q.hAB e g
           . exact q.hvA e
         . intro y hy r;have q1:y∈q.B:=(_me (_me r).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
           . exact q.huB q1
           . exact _dl q.hAB d q1
           . exact _dl q._dBW q1 hw
           . exact (_me (_me r).2).1 rfl
           . exact (_me r).1 rfl
           . exact q.hvB q1
       .
        push Not at qj
        have qe:∀ w∈q.W,∀ b∈q.B,Hᶜ.Adj w b:=fun w hw b hb =>
         ⟨fun h=>_dl q._dBW hb (h▸hw),qj w hw b hb⟩
        by_cases f : ∃ a∈q.A.erase x,∃ b∈q.B.erase z,Hᶜ.Adj a b
        . rcases f with ⟨a,qt,b,qC,qT⟩;rw[_me0] at qt qC;obtain ⟨w,hw,w',hw',hww'⟩:=_3 (by have:=q._W1;have:=q.hm;omega:2<=q.W.card)
          obtain ⟨b',hb'⟩:=_cp
           (by
            have:=q5;have:=q.hm
            have:B'.card - 1<=(B'.erase b).card:=pred_card_le_card_erase
            omega:0<(B'.erase b).card)
          have qB:b'≠b:=(_me hb').1;have hb'B':b'∈B':=(_me hb').2;have g:b'∈q.B:=(_me (_me hb'B').2).2;have qv:b'≠z:=(_me (_me hb'B').2).1;have hb'z':b'≠z':=(_me hb'B').1;let L0:=(q.A.erase x).erase a;let L1:=insert w' ((B'.erase b).erase b');have qo:n<=L0.card:=by rw[_ce (_mer qt),_ce d,q.hAcard];omega
          have qp:m<=L1.card:=by
           rw[_cin (fun h=>_dl q._dBW (_me (_me (_me (_me h).2).2).2).2 hw'),_ce hb']
           have:B'.card - 1<=(B'.erase b).card:=pred_card_le_card_erase;omega
          have qn:([x,a,b,w,b',z]:List V).Nodup:=by
           simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨qt.1.symm,fun h=>_dl q.hAB d (h▸qC.2),fun h=>_dl q._dAW d (h▸hw),fun h=>_dl q.hAB d (h▸g),fun h=>_dl q.hAB d (h▸q0)⟩,⟨fun h=>_dl q.hAB qt.2 (h▸qC.2),fun h=>_dl q._dAW qt.2 (h▸hw),fun h=>_dl q.hAB qt.2 (h▸g),fun h=>_dl q.hAB qt.2 (h▸q0)⟩,⟨fun h=>_dl q._dBW qC.2 (h▸hw),qB.symm,qC.1⟩,⟨fun h=>_dl q._dBW g (h.symm▸hw),fun h=>_dl q._dBW q0 (h.symm▸hw)⟩,qv⟩
          right
          refine _7 qn (q.mem_A0_blue qU qt.2 qt.1.symm)
           qT ((qe w hw b qC.2).symm) (qe w hw b' g)
           ((qa b' g qv hb'z').symm) qo qp ?_ ?_ ?_
           (fun y hy=>q.mem_A0_blue qU (_me (_me hy).2).2 (_me (_me hy).2).1.symm) ?_
          . refine Finset.disjoint_insert_right.mpr ⟨fun h=>_dl q._dAW (_me (_me h).2).2 hw',?_⟩;exact q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
          . intro y hy o;have e:y∈q.A:=(_me (_me o).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
            . exact (_me (_me o).2).1 rfl
            . exact (_me o).1 rfl
            . exact _dl q.hAB e qC.2
            . exact _dl q._dAW e hw
            . exact _dl q.hAB e g
            . exact _dl q.hAB e q0
          . intro y hy r;rcases _mi r with rfl|hy'
            . simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
              . exact _dl q._dAW d hw'
              . exact _dl q._dAW qt.2 hw'
              . exact _dl q._dBW qC.2 hw'
              . exact hww' rfl
              . exact _dl q._dBW g hw'
              . exact _dl q._dBW q0 hw'
            . have q1:y∈q.B:=(_me (_me (_me (_me hy').2).2).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
              . exact _dl q.hAB d q1
              . exact _dl q.hAB qt.2 q1
              . exact (_me (_me hy').2).1 rfl
              . exact _dl q._dBW q1 hw
              . exact (_me hy').1 rfl
              . exact (_me (_me (_me (_me hy').2).2).2).1 rfl
          . intro y hy;rcases _mi hy with qV|hy'
            . rw[qV];exact (qe w' hw' z q0).symm
            . have qu:=_me (_me (_me hy').2).2;have qJ:=_me qu.2;exact qa y qJ.2 qJ.1 qu.1
        .
         push Not at f
         obtain ⟨a1',ha1',a2',ha2',ha12'⟩:=_3
          (by rw[_ce d,q.hAcard];have:=q.hm;have:=q.hmn;omega :
           2<=(q.A.erase x).card)
         obtain ⟨b1',hb1',b2',hb2',hb12'⟩:=_3
          (by rw[_ce q0,q.hBcard];have:=q.hm;omega :
           2<=(q.B.erase z).card)
         have qk:∀ a∈q.A.erase x,∀ b∈q.B.erase z,H.Adj a b:=fun a ha b hb=>by
          by_contra qr;exact f a ha b hb ⟨fun h=>_dl q.hAB (_me ha).2 (h▸(_me hb).2),qr⟩
         exact Or.inl (q.lemma33 (_me ha1').2 (_me ha2').2 (_me hb1').2 (_me hb2').2 ha12' hb12' (qk a1' ha1' b1' hb1') ((qk a2' ha2' b1' hb1').symm) (qk a2' ha2' b2' hb2'))
      .
       by_cases qg : ∃ a∈q.A,∃ w∈q.W,H.Adj a w
       . rcases qg with ⟨a,ha,w,hw,k4⟩;let L0:=q.A.erase a;let L1:=(q.B.erase z).erase z';have qo:n<=L0.card:=by rw[_ce ha,q.hAcard];omega
         have qp:m<=L1.card:=by rw[_ce (_mer ⟨hzz'.symm,hz'.1⟩),_ce q0,q.hBcard];omega
         have qn:([q.u,a,w,z,z',q.v]:List V).Nodup:=by
          simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸ha),fun h=>q.not_mem_W_u (h▸hw),fun h=>q.huB (h▸q0),fun h=>q.huB (h▸hz'.1),q.huv⟩,⟨fun h=>_dl q._dAW ha (h▸hw),fun h=>_dl q.hAB ha (h▸q0),fun h=>_dl q.hAB ha (h▸hz'.1),fun h=>q.hvA (h.symm▸ha)⟩,⟨fun h=>_dl q._dBW q0 (h.symm▸hw),fun h=>_dl q._dBW hz'.1 (h.symm▸hw),fun h=>q.not_mem_W_v (h▸hw)⟩,⟨hzz',fun h=>q.hvB (h.symm▸q0)⟩,fun h=>q.hvB (h.symm▸hz'.1)⟩
         left
         refine _7 qn (q.haA a ha) k4 ((qx w hw).2.symm) hz'.2
          ((q.hbB z' hz'.1).symm) qo qp
          (q.hAB.mono (_es _ _) (_st (_es _ _) (_es _ _)))
          ?_ ?_ (fun y hy=>q.haA y (_me hy).2)
          (fun y hy=>q.hbB y (_me (_me hy).2).2)
         . intro y hy o;have e:y∈q.A:=(_me o).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
           . exact q.huA e
           . exact (_me o).1 rfl
           . exact _dl q._dAW e hw
           . exact _dl q.hAB e q0
           . exact _dl q.hAB e hz'.1
           . exact q.hvA e
         . intro y hy r;have q1:y∈q.B:=(_me (_me r).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
           . exact q.huB q1
           . exact _dl q.hAB ha q1
           . exact _dl q._dBW q1 hw
           . exact (_me (_me r).2).1 rfl
           . exact (_me r).1 rfl
           . exact q.hvB q1
       .
        push Not at qg
        have q4:∀ a∈q.A,∀ w∈q.W,Hᶜ.Adj a w:=fun a ha w hw =>
         ⟨fun h=>_dl q._dAW ha (h▸hw),qg a ha w hw⟩
        by_cases hblueAB' : ∃ a∈q.A,∃ b∈B',Hᶜ.Adj a b
        . rcases hblueAB' with ⟨a,ha,b,hb,qT⟩;have hbB:b∈q.B:=(_me (_me hb).2).2;have qF:b≠z:=(_me (_me hb).2).1;have hbz':b≠z':=(_me hb).1
          obtain ⟨a',q9⟩:=_cp
           (by rw[_ce ha,q.hAcard];have:=q.hm;have:=q.hmn;omega :
            0<(q.A.erase a).card)
          rw[_me0] at q9;obtain ⟨w1,q8,w2,qd,qK⟩:=_3 (by have:=q._W1;have:=q.hm;omega:2<=q.W.card);let L0:=(q.A.erase a).erase a';let L1:=B'.erase b;have qo:n<=L0.card:=by rw[_ce (_mer q9),_ce ha,q.hAcard];omega
          have qp:m<=L1.card:=by rw[_ce hb,q5];omega
          have qn:([w1,a',w2,a,b,z]:List V).Nodup:=by
           simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>_dl q._dAW q9.2 (h.symm▸q8),qK,fun h=>_dl q._dAW ha (h.symm▸q8),fun h=>_dl q._dBW hbB (h.symm▸q8),fun h=>_dl q._dBW q0 (h.symm▸q8)⟩,⟨fun h=>_dl q._dAW q9.2 (h▸qd),q9.1,fun h=>_dl q.hAB q9.2 (h▸hbB),fun h=>_dl q.hAB q9.2 (h▸q0)⟩,⟨fun h=>_dl q._dAW ha (h.symm▸qd),fun h=>_dl q._dBW hbB (h.symm▸qd),fun h=>_dl q._dBW q0 (h.symm▸qd)⟩,⟨fun h=>_dl q.hAB ha (h▸hbB),fun h=>_dl q.hAB ha (h▸q0)⟩,qF⟩
          right
          refine _7 qn ((q4 a' q9.2 w1 q8).symm)
           (q4 a' q9.2 w2 qd) ((q4 a ha w2 qd).symm) qT
           ((qa b hbB qF hbz').symm) qo qp
           (q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
           ?_ ?_
           (fun y hy=>(q4 y (_me (_me hy).2).2 w1 q8).symm)
           (fun y hy=>by
            have qu:=_me (_me hy).2;have qJ:=_me qu.2
            exact qa y qJ.2 qJ.1 qu.1)
          . intro y hy o;have e:y∈q.A:=(_me (_me o).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
            . exact _dl q._dAW e q8
            . exact (_me o).1 rfl
            . exact _dl q._dAW e qd
            . exact (_me (_me o).2).1 rfl
            . exact _dl q.hAB e hbB
            . exact _dl q.hAB e q0
          . intro y hy r;have q1:y∈q.B:=(_me (_me (_me r).2).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
            . exact _dl q._dBW q1 q8
            . exact _dl q.hAB q9.2 q1
            . exact _dl q._dBW q1 qd
            . exact _dl q.hAB ha q1
            . exact (_me r).1 rfl
            . exact (_me (_me (_me r).2).2).1 rfl
        . push Not at hblueAB';obtain ⟨a1',ha1',a2',ha2',ha12'⟩:=_3 (by have:=q.hAcard;have:=q.hm;have:=q.hmn;omega:2<=q.A.card);obtain ⟨b1',hb1',b2',hb2',hb12'⟩:=_3 (by have:=q5;have:=q.hm;omega:2<=B'.card)
          have qk:∀ a∈q.A,∀ b∈B',H.Adj a b:=fun a ha b hb=>by
           by_contra qr;exact hblueAB' a ha b hb ⟨fun h=>_dl q.hAB ha (h▸(_me (_me hb).2).2),qr⟩
          exact Or.inl (q.lemma33 ha1' ha2' (_me (_me hb1').2).2 (_me (_me hb2').2).2 ha12' hb12' (qk a1' ha1' b1' hb1') ((qk a2' ha2' b1' hb1').symm) (qk a2' ha2' b2' hb2'))
 .
  have qP:∀ b∈q.B,2<=_0 H q.B b:=fun b hb=>by
   have h1:=qN b hb;have h2:_0 H q.B b≠1:=fun qY=>qH ⟨b,hb,qY⟩;omega
  by_cases ql : ∃ a∈q.A,∃ b∈q.B,H.Adj a b
  . rcases ql with ⟨a,ha,b,hb,qT⟩;obtain ⟨P,qW,qs,k1,qI⟩:=_P (G:=H) (S:=q.B) qP hb;let b1:=P ⟨1,by omega⟩;let b2:=P ⟨2,by omega⟩;have q3:b1∈q.B:=k1 ⟨1,by omega⟩;have q2:b2∈q.B:=k1 ⟨2,by omega⟩
    have qQ:b≠b1:=fun h=>by
     have:=qs (qW.trans h);simp at this
    have qS:b≠b2:=fun h=>by
     have:=qs (qW.trans h);simp at this
    have q7:b1≠b2:=fun h=>by
     have:=qs h;simp at this
    have qR:H.Adj b b1:=by
     have h:=qI 0 (by omega);change H.Adj (P ⟨0,by omega⟩) (P ⟨1,by omega⟩) at h;rw[qW] at h;exact h
    have qO:H.Adj b1 b2:=qI 1 (by omega);let L0:=q.A.erase a;let L1:=((q.B.erase b).erase b1).erase b2;have qo:n<=L0.card:=by rw[_ce ha,q.hAcard];omega
    have qp:m<=L1.card:=by rw[_ce (_mer ⟨q7.symm,_mer ⟨qS.symm,q2⟩⟩),_ce (_mer ⟨qQ.symm,q3⟩),_ce hb,q.hBcard];omega
    have qn:([q.u,a,b,b1,b2,q.v]:List V).Nodup:=by
     simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸ha),fun h=>q.huB (h▸hb),fun h=>q.huB (h▸q3),fun h=>q.huB (h▸q2),q.huv⟩,⟨fun h=>_dl q.hAB ha (h▸hb),fun h=>_dl q.hAB ha (h▸q3),fun h=>_dl q.hAB ha (h▸q2),fun h=>q.hvA (h.symm▸ha)⟩,⟨qQ,qS,fun h=>q.hvB (h.symm▸hb)⟩,⟨q7,fun h=>q.hvB (h.symm▸q3)⟩,fun h=>q.hvB (h.symm▸q2)⟩
    left
    refine _7 qn (q.haA a ha) qT qR qO ((q.hbB b2 q2).symm)
     qo qp (q.hAB.mono (_es _ _) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
     ?_ ?_ (fun y hy=>q.haA y (_me hy).2)
     (fun y hy=>q.hbB y (_me (_me (_me hy).2).2).2)
    . intro y hy o;have e:y∈q.A:=(_me o).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      . exact q.huA e
      . exact (_me o).1 rfl
      . exact _dl q.hAB e hb
      . exact _dl q.hAB e q3
      . exact _dl q.hAB e q2
      . exact q.hvA e
    . intro y hy r;have q1:y∈q.B:=(_me (_me (_me r).2).2).2;simp only[_mc,_mn0,_of] at hy;rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      . exact q.huB q1
      . exact _dl q.hAB ha q1
      . exact (_me (_me (_me r).2).2).1 rfl
      . exact (_me (_me r).2).1 rfl
      . exact (_me r).1 rfl
      . exact q.hvB q1
  . push Not at ql
    exact q.lemma36 fun a ha b hb =>
     ⟨fun h=>_dl q.hAB ha (h▸hb),ql a ha b hb⟩
lemma lemma40 (q:_P3 H n m) (k3:q.A0=∅) (k8:q.B0.Nonempty) : _M H n m 3:=by
 obtain ⟨y,qK⟩:=k8;have qp:y∈q.B:=(_mf qK).1
 by_cases qH : ∃ w∈q.W,(∃ a∈q.A,H.Adj w a)/\(∃ b∈q.B,H.Adj w b)
 . rcases qH with ⟨w,hw,⟨a,ha,qZ⟩,⟨b,hb,k0⟩⟩;have qc:a∈q.A1:=_msr ⟨ha,by simp[k3]⟩;obtain ⟨a',e,qk,haa'⟩:=q.mem_A1_exists qc;let L0:=(q.A.erase a').erase a;let L1:=q.B.erase b;have qE:n<=L0.card:=by rw[_ce (_mer ⟨qk.symm,ha⟩),_ce e,q.hAcard];omega
   have qz:m<=L1.card:=by rw[_ce hb,q.hBcard];omega
   have qu:([q.u,a',a,w,b,q.v]:List V).Nodup:=by
    simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸e),fun h=>q.huA (h▸ha),fun h=>q.not_mem_W_u (h▸hw),fun h=>q.huB (h▸hb),q.huv⟩,⟨qk,fun h=>_dl q._dAW e (h▸hw),fun h=>_dl q.hAB e (h▸hb),fun h=>q.hvA (h.symm▸e)⟩,⟨fun h=>_dl q._dAW ha (h▸hw),fun h=>_dl q.hAB ha (h▸hb),fun h=>q.hvA (h.symm▸ha)⟩,⟨fun h=>_dl q._dBW hb (h.symm▸hw),fun h=>q.not_mem_W_v (h▸hw)⟩,fun h=>q.hvB (h.symm▸hb)⟩
   left
   refine _7 qu (q.haA a' e) (haa'.symm) (qZ.symm) k0
    ((q.hbB b hb).symm) qE qz
    (q.hAB.mono (_st (_es _ _) (_es _ _)) (_es _ _)) ?_ ?_
    (fun z hz=>q.haA z (_me (_me hz).2).2)
    (fun z hz=>q.hbB z (_me hz).2)
   . intro z hz g;have l:z∈q.A:=(_me (_me g).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
     . exact q.huA l
     . exact (_me (_me g).2).1 rfl
     . exact (_me g).1 rfl
     . exact _dl q._dAW l hw
     . exact _dl q.hAB l hb
     . exact q.hvA l
   . intro z hz o;have q0:z∈q.B:=(_me o).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
     . exact q.huB q0
     . exact _dl q.hAB e q0
     . exact _dl q.hAB ha q0
     . exact _dl q._dBW q0 hw
     . exact (_me o).1 rfl
     . exact q.hvB q0
 .
  let WA:=q.W.filter (fun w=>∀ a∈q.A,Hᶜ.Adj w a);let WB:=q.W.filter (fun w=>∀ b∈q.B,Hᶜ.Adj w b)
  have qf:∀ w∈q.W,w∈WA\/w∈WB:=by
   intro w hw
   by_cases h1 : ∀ a∈q.A,Hᶜ.Adj w a
   . exact Or.inl (_mfr ⟨hw,h1⟩)
   . push Not at h1;rcases h1 with ⟨a,ha,qN⟩;have qZ:H.Adj w a:=by by_contra hna';exact qN ⟨fun h=>_dl q._dAW ha (h▸hw),hna'⟩
     right;refine _mfr ⟨hw,fun b hb=>?_⟩;exact ⟨fun h=>_dl q._dBW hb (h▸hw),fun k0=>qH ⟨w,hw,⟨a,ha,qZ⟩,⟨b,hb,k0⟩⟩⟩
  by_cases qo : WA.Nonempty/\WB.Nonempty
  .
   obtain ⟨w1,q7⟩:=qo.1;obtain ⟨w2,q9⟩:=qo.2
   have qx:∃ w∈WA,∃ w'∈WB,w≠w':=by
    by_cases hne : w1≠w2
    . exact ⟨w1,q7,w2,q9,hne⟩
    . push Not at hne;subst hne
      obtain ⟨w3,qa⟩:=_cp
       (by
        rw[_ce (_mf q7).1];
        have:=q._W1;have:=q.hm;omega:0<(q.W.erase w1).card)
      rw[_me0] at qa;rcases qf w3 qa.2 with qX|qT
      . exact ⟨w3,qX,w1,q9,qa.1⟩
      . exact ⟨w1,q7,w3,qT,qa.1.symm⟩
   rcases qx with ⟨w,qC,w',qe,hww'⟩;rw[_mf0] at qC qe;have ka:=_06 H q.hAB (by have:=q.hAcard;have:=q.hm;have:=q.hmn;omega) (by have:=q.hBcard;have:=q.hm;omega)
   rcases ka with ⟨a1,qc,a2,qm,b1,q5,b2,q4,qr,d,e1,e2,e3⟩ |
    ⟨a1,qc,a2,qm,b1,q5,b2,q4,qr,d,e1,e2,e3⟩
   . exact Or.inl (q.lemma33 qc qm q5 q4 qr d e1 e2 e3)
   . let L0:=(q.A.erase a1).erase a2;let L1:=(q.B.erase b1).erase b2;have qE:n<=L0.card:=by rw[_ce (_mer ⟨qr.symm,qm⟩),_ce qc,q.hAcard];omega
     have qz:m<=L1.card:=by rw[_ce (_mer ⟨d.symm,q4⟩),_ce q5,q.hBcard];omega
     have qu:([w,a1,b1,a2,b2,w']:List V).Nodup:=by
      simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>_dl q._dAW qc (h.symm▸qC.1),fun h=>_dl q._dBW q5 (h.symm▸qC.1),fun h=>_dl q._dAW qm (h.symm▸qC.1),fun h=>_dl q._dBW q4 (h.symm▸qC.1),hww'⟩,⟨fun h=>_dl q.hAB qc (h▸q5),qr,fun h=>_dl q.hAB qc (h▸q4),fun h=>_dl q._dAW qc (h▸qe.1)⟩,⟨fun h=>_dl q.hAB qm (h.symm▸q5),d,fun h=>_dl q._dBW q5 (h▸qe.1)⟩,⟨fun h=>_dl q.hAB qm (h▸q4),fun h=>_dl q._dAW qm (h▸qe.1)⟩,fun h=>_dl q._dBW q4 (h▸qe.1)⟩
     right
     refine _7 qu (qC.2 a1 qc) e1 e2 e3 ((qe.2 b2 q4).symm)
      qE qz (q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_es _ _))) ?_ ?_
      (fun z hz=>qC.2 z (_me (_me hz).2).2)
      (fun z hz=>qe.2 z (_me (_me hz).2).2)
     . intro z hz g;have l:z∈q.A:=(_me (_me g).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
       . exact _dl q._dAW l qC.1
       . exact (_me (_me g).2).1 rfl
       . exact _dl q.hAB l q5
       . exact (_me g).1 rfl
       . exact _dl q.hAB l q4
       . exact _dl q._dAW l qe.1
     . intro z hz o;have q0:z∈q.B:=(_me (_me o).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
       . exact _dl q._dBW q0 qC.1
       . exact _dl q.hAB qc q0
       . exact (_me (_me o).2).1 rfl
       . exact _dl q.hAB qm q0
       . exact (_me o).1 rfl
       . exact _dl q._dBW q0 qe.1
  .
   by_cases qd : WB=∅
   . have q2:∀ w∈q.W,∀ a∈q.A,Hᶜ.Adj w a:=fun w hw =>
      (_mf ((qf w hw).resolve_right (by simp[qd]))).2
     by_cases qg : ∃ a∈q.A,∃ b∈q.B.erase y,Hᶜ.Adj a b
     . rcases qg with ⟨a,ha,b,q6,k9⟩;rw[_me0] at q6
       obtain ⟨a',q8⟩:=_cp
        (by rw[_ce ha,q.hAcard];have:=q.hm;have:=q.hmn;omega :
         0<(q.A.erase a).card)
       rw[_me0] at q8;obtain ⟨w,hw,w',hw',hww'⟩:=_3 (by have:=q._W1;have:=q.hm;omega:2<=q.W.card);let L0:=(q.A.erase a).erase a';let L1:=(q.B.erase y).erase b;have qE:n<=L0.card:=by rw[_ce (_mer q8),_ce ha,q.hAcard];omega
       have qz:m<=L1.card:=by rw[_ce (_mer q6),_ce qp,q.hBcard];omega
       have qu:([w',a',w,a,b,y]:List V).Nodup:=by
        simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>_dl q._dAW q8.2 (h.symm▸hw'),hww'.symm,fun h=>_dl q._dAW ha (h.symm▸hw'),fun h=>_dl q._dBW q6.2 (h.symm▸hw'),fun h=>_dl q._dBW qp (h.symm▸hw')⟩,⟨fun h=>_dl q._dAW q8.2 (h▸hw),q8.1,fun h=>_dl q.hAB q8.2 (h▸q6.2),fun h=>_dl q.hAB q8.2 (h▸qp)⟩,⟨fun h=>_dl q._dAW ha (h.symm▸hw),fun h=>_dl q._dBW q6.2 (h.symm▸hw),fun h=>_dl q._dBW qp (h.symm▸hw)⟩,⟨fun h=>_dl q.hAB ha (h▸q6.2),fun h=>_dl q.hAB ha (h▸qp)⟩,q6.1⟩
       right
       refine _7 qu (q2 w' hw' a' q8.2) ((q2 w hw a' q8.2).symm) (q2 w hw a ha) k9 ((q.mem_B0_blue qK q6.2 q6.1.symm).symm)
        qE qz (q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_es _ _))) ?_ ?_
        (fun z hz=>q2 w' hw' z (_me (_me hz).2).2)
        (fun z hz=>q.mem_B0_blue qK (_me (_me hz).2).2 (_me (_me hz).2).1.symm)
       . intro z hz g;have l:z∈q.A:=(_me (_me g).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
         . exact _dl q._dAW l hw'
         . exact (_me g).1 rfl
         . exact _dl q._dAW l hw
         . exact (_me (_me g).2).1 rfl
         . exact _dl q.hAB l q6.2
         . exact _dl q.hAB l qp
       . intro z hz o;have q0:z∈q.B:=(_me (_me o).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
         . exact _dl q._dBW q0 hw'
         . exact _dl q.hAB q8.2 q0
         . exact _dl q._dBW q0 hw
         . exact _dl q.hAB ha q0
         . exact (_me o).1 rfl
         . exact (_me (_me o).2).1 rfl
     . push Not at qg;obtain ⟨a1,qc,a2,qm,qr⟩:=_3 (by have:=q.hAcard;have:=q.hm;have:=q.hmn;omega:2<=q.A.card)
       obtain ⟨b1,q5,b2,q4,d⟩:=_3
        (by rw[_ce qp,q.hBcard];have:=q.hm;omega :
         2<=(q.B.erase y).card)
       have qL:∀ a∈q.A,∀ b∈q.B.erase y,H.Adj a b:=fun a ha b hb=>by
        by_contra qN;exact qg a ha b hb ⟨fun h=>_dl q.hAB ha (h▸(_me hb).2),qN⟩
       exact Or.inl (q.lemma33 qc qm (_me q5).2 (_me q4).2 qr d (qL a1 qc b1 q5) ((qL a2 qm b1 q5).symm) (qL a2 qm b2 q4))
   .
    have qt:WA=∅:=by
     by_contra hne;exact qo ⟨Finset.nonempty_iff_ne_empty.mpr hne,Finset.nonempty_iff_ne_empty.mpr qd⟩
    have r:∀ w∈q.W,∀ b∈q.B,Hᶜ.Adj w b:=fun w hw =>
     (_mf ((qf w hw).resolve_left (by simp[qt]))).2
    by_cases qy : ∃ b1∈q.B.erase y,∃ b2∈q.B.erase y,H.Adj b1 b2
    . rcases qy with ⟨b1,f,b2,qi,d⟩;rw[_me0] at f qi
      by_cases q3 : ∃ a∈q.A,H.Adj b1 a
      . rcases q3 with ⟨a,ha,qV⟩;have qc:a∈q.A1:=_msr ⟨ha,by simp[k3]⟩;obtain ⟨a',e,qk,haa'⟩:=q.mem_A1_exists qc;let L0:=(q.A.erase a').erase a;let L1:=(q.B.erase b1).erase b2;have qE:n<=L0.card:=by rw[_ce (_mer ⟨qk.symm,ha⟩),_ce e,q.hAcard];omega
        have qz:m<=L1.card:=by rw[_ce (_mer ⟨(H.ne_of_adj d).symm,qi.2⟩),_ce f.2,q.hBcard];omega
        have qu:([q.u,a',a,b1,b2,q.v]:List V).Nodup:=by
         simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>q.huA (h▸e),fun h=>q.huA (h▸ha),fun h=>q.huB (h▸f.2),fun h=>q.huB (h▸qi.2),q.huv⟩,⟨qk,fun h=>_dl q.hAB e (h▸f.2),fun h=>_dl q.hAB e (h▸qi.2),fun h=>q.hvA (h.symm▸e)⟩,⟨fun h=>_dl q.hAB ha (h▸f.2),fun h=>_dl q.hAB ha (h▸qi.2),fun h=>q.hvA (h.symm▸ha)⟩,⟨H.ne_of_adj d,fun h=>q.hvB (h.symm▸f.2)⟩,fun h=>q.hvB (h.symm▸qi.2)⟩
        left
        refine _7 qu (q.haA a' e) (haa'.symm) (qV.symm) d
         ((q.hbB b2 qi.2).symm) qE qz
         (q.hAB.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) (_es _ _))) ?_ ?_
         (fun z hz=>q.haA z (_me (_me hz).2).2)
         (fun z hz=>q.hbB z (_me (_me hz).2).2)
        . intro z hz g;have l:z∈q.A:=(_me (_me g).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact q.huA l
          . exact (_me (_me g).2).1 rfl
          . exact (_me g).1 rfl
          . exact _dl q.hAB l f.2
          . exact _dl q.hAB l qi.2
          . exact q.hvA l
        . intro z hz o;have q0:z∈q.B:=(_me (_me o).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact q.huB q0
          . exact _dl q.hAB e q0
          . exact _dl q.hAB ha q0
          . exact (_me (_me o).2).1 rfl
          . exact (_me o).1 rfl
          . exact q.hvB q0
      .
       push Not at q3
       have qs:∀ a∈q.A,Hᶜ.Adj b1 a:=fun a ha =>
        ⟨fun h=>_dl q.hAB ha (h.symm▸f.2),q3 a ha⟩
       obtain ⟨b,q6,b',q1,hbb'⟩:=_3
        (by rw[_ce (_mer f),
         _ce qp,q.hBcard];have:=q.hm;omega :
         2<=((q.B.erase y).erase b1).card)
       rw[_me0,_me0] at q6 q1;obtain ⟨w1,q7,w2,q9,w3,qa,qB,qG,qF⟩:=_H (by have:=q._W1;have:=q.hm;omega:3<=q.W.card);let L1:=insert w3 ((((q.B.erase y).erase b1).erase b).erase b')
       have qz:m<=L1.card:=by
        have h1:b1∈q.B.erase y:=_mer f;have h2:b∈(q.B.erase y).erase b1:=_mer ⟨q6.1,_mer q6.2⟩
        have h3:b'∈((q.B.erase y).erase b1).erase b :=
         _mer ⟨hbb'.symm,_mer ⟨q1.1,_mer q1.2⟩⟩
        rw[_cin (fun h=>_dl q._dBW (_me (_me (_me (_me h).2).2).2).2 qa),_ce h3,_ce h2,_ce h1,_ce qp,q.hBcard];omega
       have qu:([b1,w1,b,w2,b',y]:List V).Nodup:=by
        simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>_dl q._dBW f.2 (h▸q7),q6.1.symm,fun h=>_dl q._dBW f.2 (h▸q9),q1.1.symm,f.1⟩,⟨fun h=>_dl q._dBW q6.2.2 (h.symm▸q7),qB,fun h=>_dl q._dBW q1.2.2 (h.symm▸q7),fun h=>_dl q._dBW qp (h.symm▸q7)⟩,⟨fun h=>_dl q._dBW q6.2.2 (h▸q9),hbb',q6.2.1⟩,⟨fun h=>_dl q._dBW q1.2.2 (h.symm▸q9),fun h=>_dl q._dBW qp (h.symm▸q9)⟩,q1.2.1⟩
       right
       refine _7 qu ((r w1 q7 b1 f.2).symm) (r w1 q7 b q6.2.2) ((r w2 q9 b q6.2.2).symm) (r w2 q9 b' q1.2.2) ((q.mem_B0_blue qK q1.2.2 q1.2.1.symm).symm)
        (by have:=q.hAcard;omega) qz ?_ ?_ ?_ qs ?_
       . refine Finset.disjoint_insert_right.mpr ⟨fun h=>_dl q._dAW h qa,?_⟩;exact q.hAB.mono_right (_st (_es _ _) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
       . intro z hz l;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
         . exact _dl q.hAB l f.2
         . exact _dl q._dAW l q7
         . exact _dl q.hAB l q6.2.2
         . exact _dl q._dAW l q9
         . exact _dl q.hAB l q1.2.2
         . exact _dl q.hAB l qp
       . intro z hz o;rcases _mi o with rfl|hz'
         . simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
           . exact _dl q._dBW f.2 qa
           . exact qG rfl
           . exact _dl q._dBW q6.2.2 qa
           . exact qF rfl
           . exact _dl q._dBW q1.2.2 qa
           . exact _dl q._dBW qp qa
         . have q0:z∈q.B:=(_me (_me (_me (_me hz').2).2).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
           . exact (_me (_me (_me hz').2).2).1 rfl
           . exact _dl q._dBW q0 q7
           . exact (_me (_me hz').2).1 rfl
           . exact _dl q._dBW q0 q9
           . exact (_me hz').1 rfl
           . exact (_me (_me (_me (_me hz').2).2).2).1 rfl
       . intro z hz;rcases _mi hz with qU|hz'
         . rw[qU];exact (r w3 qa y qp).symm
         . have k6:=_me (_me (_me (_me hz').2).2).2;exact q.mem_B0_blue qK k6.2 k6.1.symm
    .
     push Not at qy
     have qq:∀ b∈q.B,∀ b'∈q.B,b≠b'->Hᶜ.Adj b b':=by
      intro b hb b' hb' hne
      by_cases k2 : b=y
      . subst k2;exact q.mem_B0_blue qK hb' hne
      . by_cases qQ : b'=y
        . subst qQ;exact (q.mem_B0_blue qK hb hne.symm).symm
        . exact ⟨hne,qy b (_mer ⟨k2,hb⟩) b' (_mer ⟨qQ,hb'⟩)⟩
     have qb:∀ b0∈q.B,
      n<=_0 Hᶜ q.A b0+(q.W.card - 3)->_E Hᶜ n m 3:=by
      intro b0 ql qY
      obtain ⟨b1,q5,b2,q4,b3,qv,d,qP,qJ⟩:=_H
       (by rw[_ce ql,q.hBcard];have:=q.hm;omega :
        3<=(q.B.erase b0).card)
      rw[_me0] at q5 q4 qv;obtain ⟨w1,q7,w2,q9,w3,qa,qB,qG,qF⟩:=_H (by have:=q._W1;have:=q.hm;omega:3<=q.W.card);let Wrest:=((q.W.erase w1).erase w2).erase w3;have qj:Wrest.card=q.W.card - 3:=by rw[_ce (_mer ⟨qF.symm,_mer ⟨qG.symm,qa⟩⟩),_ce (_mer ⟨qB.symm,q9⟩),_ce q7];omega
      let L0:=_2 Hᶜ q.A b0∪Wrest;let L1:=insert w3 ((((q.B.erase b0).erase b1).erase b2).erase b3)
      have qh:Disjoint (_2 Hᶜ q.A b0) Wrest :=
       q._dAW.mono _4 (_st (_es _ _) (_st (_es _ _) (_es _ _)))
      have qE:n<=L0.card:=by rw[_cud qh,qj];exact qY
      have qz:m<=L1.card:=by
       have h1:b1∈q.B.erase b0:=_mer q5;have h2:b2∈(q.B.erase b0).erase b1:=_mer ⟨d.symm,_mer q4⟩
       have h3:b3∈((q.B.erase b0).erase b1).erase b2 :=
        _mer ⟨qJ.symm,_mer ⟨qP.symm,_mer qv⟩⟩
       rw[_cin (fun h=>_dl q._dBW (_me (_me (_me (_me h).2).2).2).2 qa),_ce h3,_ce h2,_ce h1,_ce ql,q.hBcard];omega
      have qu:([b0,w1,b1,w2,b2,b3]:List V).Nodup:=by
       simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];refine ⟨⟨fun h=>_dl q._dBW ql (h▸q7),q5.1.symm,fun h=>_dl q._dBW ql (h▸q9),q4.1.symm,qv.1.symm⟩,⟨fun h=>_dl q._dBW q5.2 (h.symm▸q7),qB,fun h=>_dl q._dBW q4.2 (h.symm▸q7),fun h=>_dl q._dBW qv.2 (h.symm▸q7)⟩,⟨fun h=>_dl q._dBW q5.2 (h▸q9),d,qP⟩,⟨fun h=>_dl q._dBW q4.2 (h.symm▸q9),fun h=>_dl q._dBW qv.2 (h.symm▸q9)⟩,qJ⟩
      refine _7 qu ((r w1 q7 b0 ql).symm) (r w1 q7 b1 q5.2) ((r w2 q9 b1 q5.2).symm) (r w2 q9 b2 q4.2) (qq b2 q4.2 b3 qv.2 qJ)
       qE qz ?_ ?_ ?_ ?_ ?_
      . refine Finset.disjoint_union_left.mpr ⟨?_,?_⟩
        . refine Finset.disjoint_insert_right.mpr ⟨fun h=>_dl q._dAW (_4 h) qa,?_⟩;exact q.hAB.mono _4 (_st (_es _ _) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
        . refine Finset.disjoint_insert_right.mpr ⟨_nme w3 _,?_⟩;exact q._dBW.symm.mono (_st (_es _ _) (_st (_es _ _) (_es _ _))) (_st (_es _ _) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
      . intro z hz g;rcases _mu g with l|qA
        . have hzA':z∈q.A:=_4 l;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact _dl q.hAB hzA' ql
          . exact _dl q._dAW hzA' q7
          . exact _dl q.hAB hzA' q5.2
          . exact _dl q._dAW hzA' q9
          . exact _dl q.hAB hzA' q4.2
          . exact _dl q.hAB hzA' qv.2
        . have hzW':z∈q.W:=(_me (_me (_me qA).2).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact _dl q._dBW ql hzW'
          . exact (_me (_me (_me qA).2).2).1 rfl
          . exact _dl q._dBW q5.2 hzW'
          . exact (_me (_me qA).2).1 rfl
          . exact _dl q._dBW q4.2 hzW'
          . exact _dl q._dBW qv.2 hzW'
      . intro z hz o;rcases _mi o with rfl|hz'
        . simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact _dl q._dBW ql qa
          . exact qG rfl
          . exact _dl q._dBW q5.2 qa
          . exact qF rfl
          . exact _dl q._dBW q4.2 qa
          . exact _dl q._dBW qv.2 qa
        . have q0:z∈q.B:=(_me (_me (_me (_me hz').2).2).2).2;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
          . exact (_me (_me (_me (_me hz').2).2).2).1 rfl
          . exact _dl q._dBW q0 q7
          . exact (_me (_me (_me hz').2).2).1 rfl
          . exact _dl q._dBW q0 q9
          . exact (_me (_me hz').2).1 rfl
          . exact (_me hz').1 rfl
      . intro z hz;rcases _mu hz with l|qA
        . exact (_1.mp l).2
        . exact (r z (_me (_me (_me qA).2).2).2 b0 ql).symm
      . intro z hz;rcases _mi hz with qU|hz'
        . rw[qU];exact (r w3 qa b3 qv.2).symm
        . exact qq b3 qv.2 z
           (_me (_me (_me (_me hz').2).2).2).2
           (_me hz').1.symm
     by_cases qM : ∃ b0∈q.B,n<=_0 Hᶜ q.A b0
     . rcases qM with ⟨b0,ql,hd⟩;exact Or.inr (qb b0 ql (by omega))
     . push Not at qM
       have qI:∀ b∈q.B,3<=_0 H q.A b:=fun b hb=>by
        have h1:=_5 (G:=H) (S:=q.A) (_dr q.hAB hb);have h2:=qM b hb;have h3:=q.hAcard;omega
       by_cases qn : ∃ b∈q.B,∃ b'∈q.B,b≠b'/\∃ a∈q.A,H.Adj b a/\H.Adj b' a
       . rcases qn with ⟨b,hb,b',hb',hbb',a,ha,k5,k1⟩
         obtain ⟨a',ha'⟩:=_cp
          (by
           rw[_ce (_1.mpr ⟨ha,k5⟩)];have:=qI b hb;
           unfold _0 at this;omega:0<((_2 H q.A b).erase a).card)
         rw[_me0,_1] at ha';exact Or.inl (q.lemma33 ha'.2.1 ha hb hb' ha'.1 hbb' (ha'.2.2.symm) k5 (k1.symm))
       .
        push Not at qn
        have k7:(q.B:Set V).PairwiseDisjoint (fun b=>_2 H q.A b):=by
         intro b hb b' hb' hne;refine _dlr fun a qc qm=>?_;rw[_1] at qc qm;exact qn b hb b' hb' hne a qc.1 qc.2 qm.2
        have qD:∑ b∈q.B,_0 H q.A b<=q.A.card:=by
         have qw:(q.B.biUnion (fun b=>_2 H q.A b)).card =
          ∑ b∈q.B,_0 H q.A b:=Finset.card_biUnion k7
         rw[<- qw];exact _clc (Finset.biUnion_subset.mpr fun _ _=>_4)
        obtain ⟨b0,ql⟩:=_cp (by have:=q.hBcard;omega:0<q.B.card)
        have k4:3*(q.B.card - 1)<=∑ b∈q.B.erase b0,_0 H q.A b:=by
         calc 3*(q.B.card - 1)=(q.B.erase b0).card*3:=by
               rw[_ce ql];ring
           _ =∑ _b∈q.B.erase b0,3:=by rw[_sc,_sm]
           _ <=∑ b∈q.B.erase b0,_0 H q.A b :=
                 _sls fun b hb=>qI b (_me hb).2
        rw[<- add_sum_erase _ _ ql] at qD
        have qO:3*m+6<=_0 Hᶜ q.A b0:=by
         have h1:=_5 (G:=H) (S:=q.A) (_dr q.hAB ql);have hA':=q.hAcard;have hB':=q.hBcard;omega
        have kb:=q._W2;have kd:=q._W1;have kc:=q.hm;exact Or.inr (qb b0 ql (by omega))
end _P3
theorem _0R (G:_G V) {n m:ℕ} (hm:2<=m) (hmn:m<=n) (hN1:2*n+5<=Fintype.card V) (hN2:n+2*m+8<=Fintype.card V) : _M G n m 3:=by
 let s:=max (n+2) (m+3);let t:=min (n+2) (m+3);have e:1<=t:=(by omega);have g:t<=s:=min_le_max;have h1:2*s+1<=Fintype.card V:=(by omega);have d:s+2*t<=Fintype.card V:=(by omega);have h3:s+t+3<=Fintype.card V:=(by omega);have w:=_08 G e g h1 d h3
 suffices z:∀ H:_G V,
  _c H (n+2) (m+3)->_M H n m 3 by
  have q:∀ H:_G V,_c H s t->_c H (n+2) (m+3):=by
   intro H hH
   by_cases h : n+2<=m+3
   . have hs:s=m+3:=max_eq_right h;have ht':t=n+2:=min_eq_left h;rw[hs,ht'] at hH;exact hH.symm
   . have hs:s=n+2:=max_eq_left (by omega);have ht':t=m+3:=min_eq_right (by omega);rw[hs,ht'] at hH;exact hH
  rcases w with f|hB
  . exact z G (q G f)
  . exact (z Gᶜ (q Gᶜ hB)).of_compl
 intro H ⟨u,v,A,B,huv,hAB,huA,huB,hvA,hvB,hAcard,hBcard,haA,hbB⟩
 let r:_P3 H n m :=
  ⟨u,v,A,B,hm,hmn,hN1,hN2,huv,hAB,huA,huB,hvA,hvB,hAcard,hBcard,haA,hbB⟩
 by_cases l : r.A0.Nonempty<;>by_cases o : r.B0.Nonempty
 . exact r.lemma38 l o
 . exact r.lemma39 l (Finset.not_nonempty_iff_eq_empty.mp o)
 . exact r.lemma40 (Finset.not_nonempty_iff_eq_empty.mp l) o
 . exact r.lemma37 (Finset.not_nonempty_iff_eq_empty.mp l) (Finset.not_nonempty_iff_eq_empty.mp o)
end BaseP3
section Cycles
variable {V:Type*}
def _J (G:_G V) (S:_F V) (L:ℕ) (c:Fin L->V):Prop :=
 3<=L/\Injective c/\(∀ i,c i∈S) /\
 (∀ i:Fin L,G.Adj (c i) (c ⟨(i.val+1)%L,_nl _ (Fin.pos i)⟩))
def _n (G:_G V) (S:_F V) (L:ℕ):Prop :=
 ∃ c:Fin L->V,_J G S L c
def _l (G:_G V) (X Y:_F V) (a:ℕ) (x y:Fin a->V):Prop :=
 2<=a/\Injective x/\Injective y /\
 (∀ i,x i∈X)/\(∀ i,y i∈Y) /\
 (∀ i:Fin a,G.Adj (y i) (x i)) /\
 (∀ i:Fin a,G.Adj (x i) (y ⟨(i.val+1)%a,_nl _ (Fin.pos i)⟩))
def _9 (G:_G V) (X Y:_F V) (a:ℕ):Prop :=
 ∃ x y:Fin a->V,_l G X Y a x y
lemma _l.mono {G:_G V} {X X' Y Y':_F V} {a:ℕ} {x y:Fin a->V} (h:_l G X Y a x y) (hX:X⊆X') (hY:Y⊆Y') : _l G X' Y' a x y :=
 ⟨h.1,h.2.1,h.2.2.1,fun i=>hX (h.2.2.2.1 i),fun i=>hY (h.2.2.2.2.1 i),h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
lemma _9.mono {G:_G V} {X X' Y Y':_F V} {a:ℕ} (h:_9 G X Y a) (z:X⊆X') (w:Y⊆Y') : _9 G X' Y' a:=by rcases h with ⟨x,y,q⟩;exact ⟨x,y,q.mono z w⟩
lemma _l.symm {G:_G V} {X Y:_F V} {a:ℕ} {x y:Fin a->V} (h:_l G X Y a x y) : _l G Y X a (fun i=>y ⟨a - 1 - i.val,by omega⟩) (fun i=>x ⟨a - 1 - i.val,by omega⟩):=by
 rcases h with ⟨ha,d,hy,f,g,e1,e⟩;refine ⟨ha,?_,?_,fun i=>g _,fun i=>f _,fun i=>(e1 _).symm,fun i=>?_⟩
 . intro i j l;have:=hy l;exact _fx (by simp at this;omega)
 . intro i j l;have:=d l;exact _fx (by simp at this;omega)
 . dsimp only
   by_cases hi : i.val+1<a
   . have z:(i.val+1)%a=i.val+1:=_nm hi;have o:(a - 1 - (i.val+1)+1)%a=a - 1 - i.val:=by rw[_nm (by omega)];omega
     have ha':=e ⟨a - 1 - (i.val+1),by omega⟩
     have w:(⟨(a - 1 - (i.val+1)+1)%a,_nl _ (by omega)⟩:Fin a) =
      ⟨a - 1 - i.val,by omega⟩:=_fx o
     have q:(⟨a - 1 - (i.val+1)%a,by omega⟩:Fin a) =
      ⟨a - 1 - (i.val+1),by omega⟩:=_fx (by (try dsimp only);rw[z])
     rw[w] at ha';rw[q];exact ha'.symm
   . have z:(i.val+1)%a=0:=(by rw[show i.val+1=a by omega,_ms0]);have ha':=e ⟨a - 1,by omega⟩
     have w:(⟨(a - 1+1)%a,_nl _ (by omega)⟩:Fin a)=⟨0,by omega⟩ :=
      _fx (by (try dsimp only);rw[show a - 1+1=a by omega,_ms0])
     have q:(⟨a - 1 - i.val,by omega⟩:Fin a)=⟨0,by omega⟩:=_fx (by (try dsimp only);omega)
     have r:(⟨a - 1 - (i.val+1)%a,by omega⟩:Fin a)=⟨a - 1,by omega⟩ :=
      _fx (by (try dsimp only);rw[z];omega)
     rw[w] at ha';rw[q,r];exact ha'.symm
lemma _9.symm {G:_G V} {X Y:_F V} {a:ℕ} (h:_9 G X Y a):_9 G Y X a:=by rcases h with ⟨x,y,q⟩;exact ⟨_,_,q.symm⟩
lemma _l.rev {G:_G V} {X Y:_F V} {a:ℕ} {x y:Fin a->V} (h:_l G X Y a x y) : _l G X Y a (fun i=>x ⟨a - 1 - i.val,by omega⟩) (fun i=>y ⟨(a - i.val)%a,_nl _ (by have:=h.1;omega)⟩):=by
 rcases h with ⟨ha,d,hy,g,o,e1,e⟩
 have q:Injective (fun i:Fin a=>(⟨(a - i.val)%a,_nl _ (by omega)⟩:Fin a)):=by
  intro i j r;have h1:(a - i.val)%a=(a - j.val)%a:=_cv r
  by_cases f : i.val=0<;>by_cases l : j.val=0
  . exact _fx (by omega)
  . rw[f,_sz,_ms0,_nm (by omega)] at h1;omega
  . rw[l,_sz,_ms0,_nm (by omega)] at h1;omega
  . rw[_nm (by omega),_nm (by omega)] at h1;exact _fx (by omega)
 refine ⟨ha,fun i j r=>_fx (by have:=_cv (d r);simp at this;omega),fun i j r=>q (hy r),fun i=>g _,fun i=>o _,fun i=>?_,fun i=>?_⟩
 . have ha':=e ⟨a - 1 - i.val,by omega⟩;have z:(a - 1 - i.val+1)%a=(a - i.val)%a:=by congr 1;omega
   have w:(⟨(a - 1 - i.val+1)%a,_nl _ (by omega)⟩:Fin a) =
    ⟨(a - i.val)%a,_nl _ (by omega)⟩:=_fx z
   rw[w] at ha';exact ha'.symm
 . dsimp only;have ha':=e1 ⟨a - 1 - i.val,by omega⟩
   have z:(a - (i.val+1)%a)%a=a - 1 - i.val:=by
    by_cases hi : i.val+1<a
    . rw[_nm hi,_nm (by omega)];omega
    . rw[show i.val+1=a by omega,_ms0,_sz,_ms0];omega
   have w:(⟨(a - (i.val+1)%a)%a,_nl _ (by omega)⟩:Fin a) =
    ⟨a - 1 - i.val,by omega⟩:=_fx z
   rw[w];exact ha'.symm
lemma _l.rotate {G:_G V} {X Y:_F V} {a:ℕ} {x y:Fin a->V} (h:_l G X Y a x y) (s:ℕ) : _l G X Y a (fun i=>x ⟨(i.val+s)%a,_nl _ (by have:=h.1;omega)⟩)
 (fun i=>y ⟨(i.val+s)%a,_nl _ (by have:=h.1;omega)⟩):=by
 rcases h with ⟨ha,d,hy,g,o,e1,e⟩
 have q:∀ i j:Fin a,(i.val+s)%a=(j.val+s)%a->i=j:=by
  intro i j w;have h2:(i.val+s+(a - s%a))%a=(j.val+s+(a - s%a))%a:=by rw[_am0 (i.val+s),_am0 (j.val+s),w]
  have h3:∀ k<a,(k+s+(a - s%a))%a=k:=by
   intro k hk;have hs:s=a*(s/a)+s%a:=(Nat.div_add_mod s a).symm;have f:s%a<a:=_nl s (by omega);have z:k+s+(a - s%a)=k+a*(s/a+1):=by rw[Nat.mul_add,Nat.mul_one];omega
   rw[z,Nat.add_mul_mod_self_left,_nm hk]
  exact _fx (by rw[<- h3 i.val i.isLt,<- h3 j.val j.isLt];exact h2)
 refine ⟨ha,fun i j w=>q i j (by simpa using _cv (d w)),fun i j w=>q i j (by simpa using _cv (hy w)),fun i=>g _,fun i=>o _,fun i=>e1 _,fun i=>?_⟩;dsimp only
 have l:(((i.val+1)%a+s)%a)=((i.val+s)%a+1)%a:=by
  conv_lhs=>rw[_am0,_mm1,<- _am0]
  conv_rhs=>rw[_am0,_mm1,<- _am0]
  congr 1;omega
 have ha':=e ⟨(i.val+s)%a,_nl _ (by omega)⟩
 have r:(⟨((i.val+1)%a+s)%a,_nl _ (by omega)⟩:Fin a) =
  ⟨((i.val+s)%a+1)%a,_nl _ (by omega)⟩:=_fx l
 rw[r];exact ha'
lemma _l.to_isCycle {G:_G V} {X Y:_F V} {a:ℕ} {x y:Fin a->V} (d:Disjoint X Y) (h:_l G X Y a x y) : _n G (X∪Y) (2*a):=by
 rcases h with ⟨ha,hx,hy,f,g,e1,e2⟩
 let c:Fin (2*a)->V:=fun i =>
  if i.val%2=0 then y ⟨i.val/2,by omega⟩ else x ⟨i.val/2,by omega⟩
 refine ⟨c,by omega,?_,?_,?_⟩
 . intro i j z;dsimp only[c] at z
   by_cases hi : i.val%2=0<;>by_cases hj : j.val%2=0
   . simp only[hi,hj,↓reduceIte] at z
     have:=_cv (hy z);simp at this;exact _fx (by omega)
   . simp only[hi,hj,↓reduceIte] at z;exact _fe (_dl d (f _) (z▸g _))
   . simp only[hi,hj,↓reduceIte] at z;exact _fe (_dl d (f _) (z.symm▸g _))
   . simp only[hi,hj,↓reduceIte] at z
     have:=_cv (hx z);simp at this;exact _fx (by omega)
 . intro i;dsimp only[c];split_ifs
   . exact _mur _ (g _)
   . exact _mul _ (f _)
 . intro i;dsimp only[c]
   by_cases hi : i.val%2=0
   . have l:(i.val+1)%(2*a)=i.val+1:=_nm (by omega);have e:(i.val+1)%(2*a)%2≠0:=by rw[l];omega
     have r:(i.val+1)%(2*a)/2=i.val/2:=by rw[l];omega
     simp only[hi,e,↓reduceIte]
     have w:(⟨(i.val+1)%(2*a)/2,by omega⟩:Fin a)=⟨i.val/2,by omega⟩ :=
      _fx r
     rw[w];exact e1 _
   . have o:(i.val+1)%(2*a)%2=0:=by
      by_cases q : i.val+1<2*a
      . rw[_nm q];omega
      . rw[show i.val+1=2*a by omega,_ms0]
     have r:(i.val+1)%(2*a)/2=(i.val/2+1)%a:=by
      by_cases q : i.val+1<2*a
      . rw[_nm q,_nm (by omega)];omega
      . rw[show i.val+1=2*a by omega,_ms0,
         show i.val/2+1=a by omega,_ms0]
     simp only[hi,o,↓reduceIte]
     have w:(⟨(i.val+1)%(2*a)/2,by have:=_nl (i.val+1) (by omega:0<2*a);omega⟩:Fin a) =
      ⟨(i.val/2+1)%a,_nl _ (by omega)⟩:=_fx r
     rw[w];exact e2 _
lemma _9.to_isCycle {G:_G V} {X Y:_F V} {a:ℕ} (q:Disjoint X Y) (h:_9 G X Y a):_n G (X∪Y) (2*a):=by rcases h with ⟨x,y,z⟩;exact z.to_isCycle q
lemma _U {G:_G V} {X Y:_F V} {k:ℕ} (hk:3<=k) (qc:Disjoint X Y) (hX:X.card=k) (hY:Y.card=k) (q1:∀ x∈X,_0 G Y x<=1) (q3:∀ y∈Y,_0 G X y<=1) : _9 Gᶜ X Y k:=by
 have q4:∀ n,∀ A B:_F V,A.card=n->B.card=n ->
  (∀ x∈A,_0 G B x<=1)->(∀ y∈B,_0 G A y<=1) ->
  ∃ (fx gy:Fin n->V),Injective fx/\Injective gy /\
   (∀ i,fx i∈A)/\(∀ i,gy i∈B) /\
   (∀ i j:Fin n,G.Adj (fx i) (gy j)->i=j):=by
  intro n
  induction n with
  |zero =>
   intro A B _ _ _ _;exact ⟨fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
  |succ n ih =>
   intro A B hA hB qd qe
   have q2:∃ a∈A,∃ b∈B,
    (∀ x∈A.erase a,¬ G.Adj x b)/\(∀ y∈B.erase b,¬ G.Adj a y):=by
    by_cases z : ∃ a∈A,∃ b∈B,G.Adj a b
    . rcases z with ⟨a,ha,b,hb,q6⟩;refine ⟨a,ha,b,hb,fun x hx qg=>?_,fun y hy qh=>?_⟩
      . rw[_me0] at hx
        have:2<=(_2 G A b).card:=Finset.one_lt_card.mpr
         ⟨a,_1.mpr ⟨ha,q6.symm⟩,x,_1.mpr ⟨hx.2,qg.symm⟩,hx.1.symm⟩
        have:=qe b hb;unfold _0 at this;omega
      . rw[_me0] at hy
        have:2<=(_2 G B a).card:=Finset.one_lt_card.mpr
         ⟨b,_1.mpr ⟨hb,q6⟩,y,_1.mpr ⟨hy.2,qh⟩,hy.1.symm⟩
        have:=qd a ha;unfold _0 at this;omega
    . push Not at z;obtain ⟨a,ha⟩:=_cp (by omega:0<A.card);obtain ⟨b,hb⟩:=_cp (by omega:0<B.card);exact ⟨a,ha,b,hb,fun x hx=>z x (_me hx).2 b hb,fun y hy=>z a ha y (_me hy).2⟩
   rcases q2 with ⟨a,ha,b,hb,q9,q8⟩;obtain ⟨fx,gy,qa,qb,l,r,hm⟩:=ih (A.erase a) (B.erase b) (by rw[_ce ha,hA];omega) (by rw[_ce hb,hB];omega) (fun x hx=>_lt0 (_Y (_es _ _)) (qd x (_me hx).2)) (fun y hy=>_lt0 (_Y (_es _ _)) (qe y (_me hy).2));let fx':Fin (n+1)->V:=fun i=>if h:i.val<n then fx ⟨i.val,h⟩ else a;let gy':Fin (n+1)->V:=fun i=>if h:i.val<n then gy ⟨i.val,h⟩ else b;refine ⟨fx',gy',?_,?_,?_,?_,?_⟩
   . intro i j q;dsimp only[fx'] at q
     by_cases hi : i.val<n<;>by_cases hj : j.val<n
     . rw[_dp hi,_dp hj] at q;exact _fx (by simpa using _cv (qa q))
     . rw[_dp hi,_dn hj] at q;exact _fe ((_me (l ⟨i.val,hi⟩)).1 q)
     . rw[_dn hi,_dp hj] at q;exact _fe ((_me (l ⟨j.val,hj⟩)).1 q.symm)
     . exact _fx (by omega)
   . intro i j q;dsimp only[gy'] at q
     by_cases hi : i.val<n<;>by_cases hj : j.val<n
     . rw[_dp hi,_dp hj] at q;exact _fx (by simpa using _cv (qb q))
     . rw[_dp hi,_dn hj] at q;exact _fe ((_me (r ⟨i.val,hi⟩)).1 q)
     . rw[_dn hi,_dp hj] at q;exact _fe ((_me (r ⟨j.val,hj⟩)).1 q.symm)
     . exact _fx (by omega)
   . intro i;dsimp only[fx'];split_ifs with hi
     . exact (_me (l ⟨i.val,hi⟩)).2
     . exact ha
   . intro i;dsimp only[gy'];split_ifs with hi
     . exact (_me (r ⟨i.val,hi⟩)).2
     . exact hb
   . intro i j q;dsimp only[fx',gy'] at q
     by_cases hi : i.val<n<;>by_cases hj : j.val<n
     . rw[_dp hi,_dp hj] at q;exact _fx (by simpa using _cv (hm _ _ q))
     . rw[_dp hi,_dn hj] at q;exact _fe (q9 _ (l ⟨i.val,hi⟩) q)
     . rw[_dn hi,_dp hj] at q;exact _fe (q8 _ (r ⟨j.val,hj⟩) q)
     . exact _fx (by omega)
 obtain ⟨fx,gy,qa,qb,f,e,w⟩:=q4 k X Y hX hY q1 q3;let iy:Fin k->Fin k:=fun j=>⟨(j.val+1)%k,_nl _ (by omega)⟩
 have o:Injective iy:=by
  intro a b q6;have h1:(a.val+1)%k=(b.val+1)%k:=_cv q6
  by_cases ha : a.val+1<k<;>by_cases hb : b.val+1<k
  . rw[_nm ha,_nm hb] at h1;exact _fx (by omega)
  . rw[_nm ha,show b.val+1=k by omega,_ms0] at h1;omega
  . rw[show a.val+1=k by omega,_ms0,_nm hb] at h1;omega
  . exact _fx (by omega)
 refine ⟨fx,fun j=>gy (iy j),by omega,qa,qb.comp o,f,fun j=>e _,?_,?_⟩
 . intro j;refine ⟨fun h=>_dl qc (f j) (h.symm▸e _),fun q0=>?_⟩;have g:=_cv (w j (iy j) q0.symm);dsimp only[iy] at g
   by_cases hj : j.val+1<k
   . rw[_nm hj] at g;omega
   . rw[show j.val+1=k by omega,_ms0] at g;omega
 . intro j;refine ⟨fun h=>_dl qc (f j) (h▸e _),fun q0=>?_⟩;have g:=_cv (w j (iy ⟨(j.val+1)%k,_nl _ (by omega)⟩) q0);dsimp only[iy] at g;have q5:((j.val+1)%k+1)%k=(j.val+2)%k:=(by conv_lhs=>rw[_am0,_mm1,<- _am0]);rw[q5] at g
   by_cases hj : j.val+2<k
   . rw[_nm hj] at g;omega
   . have qf:j.val+2 - k<k:=by omega
     have q7:(j.val+2)%k=j.val+2 - k:=by
      have d:j.val+2=(j.val+2 - k)+k:=by omega
      conv_lhs=>rw[d]
      rw[_am,_nm qf]
     rw[q7] at g;omega
lemma _R {G:_G V} {X Y:_F V} {l:ℕ} {x y:Fin l->V} (hc:_l G X Y l x y) {xs ynew:V} (q0:xs∈X) (g:ynew∈Y) (o:∀ i,x i≠xs) (q:∀ i,y i≠ynew) (h1:G.Adj xs (y ⟨0,by have:=hc.1;omega⟩))
 (h2:G.Adj xs ynew) (h3:G.Adj (x ⟨0,by have:=hc.1;omega⟩) ynew) :
 _9 G X Y (l+1):=by
 rcases hc with ⟨hl,hx,hy,q7,q4,e1,e2⟩;let x':Fin (l+1)->V:=fun r=>if hr:r.val=0 then xs else x ⟨r.val - 1,by omega⟩
 let y':Fin (l+1)->V:=fun r =>
  if h:r.val=0 then y ⟨0,by omega⟩
  else if d:r.val=1 then ynew
  else y ⟨r.val - 1,by omega⟩
 refine ⟨x',y',by omega,?_,?_,?_,?_,?_,?_⟩
 . intro i j z;dsimp only[x'] at z
   by_cases hi : i.val=0<;>by_cases hj : j.val=0
   . exact _fx (by omega)
   . rw[_dp hi,_dn hj] at z;exact _fe (o _ z.symm)
   . rw[_dn hi,_dp hj] at z;exact _fe (o _ z)
   . rw[_dn hi,_dn hj] at z
     have:=_cv (hx z);simp at this;exact _fx (by omega)
 . intro i j z;dsimp only[y'] at z
   by_cases q2 : i.val=0<;>by_cases q1 : j.val=0
   . exact _fx (by omega)
   . rw[_dp q2,_dn q1] at z
     by_cases e : j.val=1
     . rw[_dp e] at z;exact _fe (q _ z)
     . rw[_dn e] at z;have:=_cv (hy z);simp at this;omega
   . rw[_dn q2,_dp q1] at z
     by_cases f : i.val=1
     . rw[_dp f] at z;exact _fe (q _ z.symm)
     . rw[_dn f] at z;have:=_cv (hy z);simp at this;omega
   . rw[_dn q2,_dn q1] at z
     by_cases f : i.val=1<;>by_cases e : j.val=1
     . exact _fx (by omega)
     . rw[_dp f,_dn e] at z;exact _fe (q _ z.symm)
     . rw[_dn f,_dp e] at z;exact _fe (q _ z)
     . rw[_dn f,_dn e] at z
       have:=_cv (hy z);simp at this;exact _fx (by omega)
 . intro r;dsimp only[x'];split_ifs
   . exact q0
   . exact q7 _
 . intro r;dsimp only[y'];split_ifs
   . exact q4 _
   . exact g
   . exact q4 _
 . intro r;dsimp only[x',y']
   by_cases h : r.val=0
   . rw[_dp h,_dp h];exact h1.symm
   . rw[_dn h,_dn h]
     by_cases d : r.val=1
     . rw[_dp d];have q6:(⟨r.val - 1,by omega⟩:Fin l)=⟨0,by omega⟩:=_fx (by (try dsimp only);omega);rw[q6];exact h3.symm
     . rw[_dn d];exact e1 _
 . intro r;dsimp only[x',y']
   by_cases h : r.val=0
   . have w:(r.val+1)%(l+1)=1:=(by rw[h,_nm (by omega)]);rw[_dp h,_dn (by rw[w];omega),_dp w];exact h2
   . rw[_dn h]
     by_cases q5 : r.val=l
     . have w:(r.val+1)%(l+1)=0:=(by rw[q5,_ms0]);rw[_dp w];have ha':=e2 ⟨l - 1,by omega⟩;have h1':(⟨r.val - 1,by omega⟩:Fin l)=⟨l - 1,by omega⟩:=_fx (by (try dsimp only);omega)
       have h2':(⟨(l - 1+1)%l,_nl _ (by omega)⟩:Fin l)=⟨0,by omega⟩ :=
        _fx (by (try dsimp only);rw[show l - 1+1=l by omega,_ms0])
       rw[h1'];rw[h2'] at ha';exact ha'
     . have w:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[w];omega),_dn (by rw[w];omega)];have ha':=e2 ⟨r.val - 1,by omega⟩
       have q3:(⟨((r.val+1)%(l+1) - 1),by omega⟩:Fin l) =
        ⟨(r.val - 1+1)%l,_nl _ (by omega)⟩ :=
        _fx (by (try dsimp only);rw[w,_nm (by omega)];omega)
       rw[q3];exact ha'
lemma _0s {G:_G V} {X Y:_F V} {l:ℕ} {x y:Fin l->V} (hc:_l G X Y l x y) {j:ℕ} (qe:1<=j) (q4:j<l) {xs ynew:V} (q7:xs∈X) (q3:ynew∈Y) (g:∀ i,x i≠xs) (q:∀ i,y i≠ynew) (h0:G.Adj xs (y ⟨0,by have:=hc.1;omega⟩))
 (hj:G.Adj xs (y ⟨j,q4⟩))
 (qc:G.Adj (x ⟨0,by have:=hc.1;omega⟩) ynew)
 (qb:G.Adj (x ⟨j,q4⟩) ynew) :
 _9 G X Y (l+1):=by
 rcases hc with ⟨hl,hx,hy,qd,q8,e1,e2⟩
 let x':Fin (l+1)->V:=fun r =>
  if d:r.val=0 then xs
  else if q0:r.val<=j then x ⟨j - r.val,by omega⟩
  else if h:r.val=j+1 then x ⟨j,q4⟩
  else x ⟨r.val - 1,by omega⟩
 let y':Fin (l+1)->V:=fun r =>
  if d:r.val=0 then y ⟨0,by omega⟩
  else if q0:r.val<=j then y ⟨j+1 - r.val,by omega⟩
  else if h:r.val=j+1 then ynew
  else y ⟨r.val - 1,by omega⟩
 refine ⟨x',y',by omega,?_,?_,?_,?_,?_,?_⟩
 . intro a b z;dsimp only[x'] at z
   by_cases q2 : a.val=0<;>by_cases q1 : b.val=0
   . exact _fx (by omega)
   . rw[_dp q2,_dn q1] at z
     split_ifs at z<;>exact _fe (g _ z.symm)
   . rw[_dn q2,_dp q1] at z
     split_ifs at z<;>exact _fe (g _ z)
   . rw[_dn q2,_dn q1] at z
     split_ifs at z <;> (have:=_cv (hx z);simp at this;exact _fx (by omega))
 . intro a b z;dsimp only[y'] at z
   by_cases q2 : a.val=0<;>by_cases q1 : b.val=0
   . exact _fx (by omega)
   . rw[_dp q2,_dn q1] at z
     split_ifs at z
     . have:=_cv (hy z);simp at this;omega
     . exact _fe (q _ z)
     . have:=_cv (hy z);simp at this;omega
   . rw[_dn q2,_dp q1] at z
     split_ifs at z
     . have:=_cv (hy z);simp at this;omega
     . exact _fe (q _ z.symm)
     . have:=_cv (hy z);simp at this;omega
   . rw[_dn q2,_dn q1] at z
     by_cases q6 : a.val<=j<;>by_cases q5 : b.val<=j
     . rw[_dp q6,_dp q5] at z
       have:=_cv (hy z);simp at this;exact _fx (by omega)
     . rw[_dp q6,_dn q5] at z
       by_cases f : b.val=j+1
       . rw[_dp f] at z;exact _fe (q _ z)
       . rw[_dn f] at z;have:=_cv (hy z);simp at this;omega
     . rw[_dn q6,_dp q5] at z
       by_cases e : a.val=j+1
       . rw[_dp e] at z;exact _fe (q _ z.symm)
       . rw[_dn e] at z;have:=_cv (hy z);simp at this;omega
     . rw[_dn q6,_dn q5] at z
       by_cases e : a.val=j+1<;>by_cases f : b.val=j+1
       . exact _fx (by omega)
       . rw[_dp e,_dn f] at z;exact _fe (q _ z.symm)
       . rw[_dn e,_dp f] at z;exact _fe (q _ z)
       . rw[_dn e,_dn f] at z
         have:=_cv (hy z);simp at this;exact _fx (by omega)
 . intro r;dsimp only[x'];split_ifs<;>first|exact q7|exact qd _
 . intro r;dsimp only[y'];split_ifs<;>first|exact q3|exact q8 _
 . intro r;dsimp only[x',y']
   by_cases d : r.val=0
   . rw[_dp d,_dp d];exact h0.symm
   . rw[_dn d,_dn d]
     by_cases q0 : r.val<=j
     . rw[_dp q0,_dp q0];have ha':=e2 ⟨j - r.val,by omega⟩
       have o:(⟨(j - r.val+1)%l,_nl _ (by omega)⟩:Fin l) =
        ⟨j+1 - r.val,by omega⟩:=_fx (by (try dsimp only);rw[_nm (by omega)];omega)
       rw[o] at ha';exact ha'.symm
     . rw[_dn q0,_dn q0]
       by_cases h : r.val=j+1
       . rw[_dp h,_dp h];exact qb.symm
       . rw[_dn h,_dn h];exact e1 _
 . intro r;dsimp only[x',y']
   by_cases d : r.val=0
   . have w:(r.val+1)%(l+1)=1:=(by rw[d,_nm (by omega)]);rw[_dp d,_dn (by rw[w];omega),_dp (by rw[w];omega)]
     have o:(⟨j+1 - (r.val+1)%(l+1),by omega⟩:Fin l)=⟨j,q4⟩ :=
      _fx (by (try dsimp only);rw[w];omega)
     rw[o];exact hj
   . rw[_dn d]
     by_cases q0 : r.val<=j
     . rw[_dp q0];have w:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[w];omega)]
       by_cases q9 : r.val=j
       . rw[_dn (by rw[w];omega),_dp (by rw[w];omega)];have o:(⟨j - r.val,by omega⟩:Fin l)=⟨0,by omega⟩:=_fx (by (try dsimp only);omega);rw[o];exact qc
       . rw[_dp (by rw[w];omega)]
         have o:(⟨j+1 - (r.val+1)%(l+1),by omega⟩:Fin l)=⟨j - r.val,by omega⟩ :=
          _fx (by (try dsimp only);rw[w];omega)
         rw[o];exact (e1 _).symm
     . rw[_dn q0]
       by_cases qa : r.val=l
       . have w:(r.val+1)%(l+1)=0:=(by rw[qa,_ms0]);rw[_dp w];have ha':=e2 ⟨l - 1,by omega⟩
         have h2':(⟨(l - 1+1)%l,_nl _ (by omega)⟩:Fin l)=⟨0,by omega⟩ :=
          _fx (by (try dsimp only);rw[show l - 1+1=l by omega,_ms0])
         rw[h2'] at ha'
         by_cases h : r.val=j+1
         . rw[_dp h];have o:(⟨j,q4⟩:Fin l)=⟨l - 1,by omega⟩:=_fx (by (try dsimp only);omega);rw[o];exact ha'
         . rw[_dn h];have o:(⟨r.val - 1,by omega⟩:Fin l)=⟨l - 1,by omega⟩:=_fx (by (try dsimp only);omega);rw[o];exact ha'
       . have w:(r.val+1)%(l+1)=r.val+1:=_nm (by omega)
         by_cases h : r.val=j+1
         . rw[_dp h,_dn (by rw[w];omega),_dn (by rw[w];omega),_dn (by rw[w];omega)];have ha':=e2 ⟨j,q4⟩
           have o:(⟨(r.val+1)%(l+1) - 1,by omega⟩:Fin l) =
            ⟨(j+1)%l,_nl _ (by omega)⟩ :=
            _fx (by (try dsimp only);rw[w,_nm (by omega)];omega)
           rw[o];exact ha'
         . rw[_dn h,_dn (by rw[w];omega),_dn (by rw[w];omega),_dn (by rw[w];omega)];have ha':=e2 ⟨r.val - 1,by omega⟩
           have o:(⟨(r.val+1)%(l+1) - 1,by omega⟩:Fin l) =
            ⟨(r.val - 1+1)%l,_nl _ (by omega)⟩ :=
            _fx (by (try dsimp only);rw[w,_nm (by omega)];omega)
           rw[o];exact ha'
lemma _0j {G:_G V} {X Y:_F V} {l:ℕ} {x y:Fin l->V} (hc:_l G X Y l x y) {xs y1 y2:V} (q7:xs∈X) (q9:y1∈Y) (q8:y2∈Y) (q5:y1≠y2) (h:∀ i,x i≠xs) (w:∀ i,y i≠y1) (o:∀ i,y i≠y2) (h1:G.Adj (x ⟨0,by have:=hc.1;omega⟩) y1) (h2:G.Adj xs y1)
 (h3:G.Adj xs y2) (h4:G.Adj (x ⟨1,by have:=hc.1;omega⟩) y2) :
 _9 G X Y (l+1):=by
 rcases hc with ⟨hl,hx,hy,qc,qa,e1,e2⟩
 let x':Fin (l+1)->V:=fun r =>
  if d:r.val=0 then x ⟨0,by omega⟩
  else if g:r.val=1 then xs
  else x ⟨r.val - 1,by omega⟩
 let y':Fin (l+1)->V:=fun r =>
  if d:r.val=0 then y ⟨0,by omega⟩
  else if g:r.val=1 then y1
  else if q6:r.val=2 then y2
  else y ⟨r.val - 1,by omega⟩
 refine ⟨x',y',by omega,?_,?_,?_,?_,?_,?_⟩
 . intro a b q;dsimp only[x'] at q
   by_cases q1 : a.val=0<;>by_cases q0 : b.val=0
   . exact _fx (by omega)
   . rw[_dp q1,_dn q0] at q
     by_cases f : b.val=1
     . rw[_dp f] at q;exact _fe (h _ q)
     . rw[_dn f] at q;have:=_cv (hx q);simp at this;omega
   . rw[_dn q1,_dp q0] at q
     by_cases e : a.val=1
     . rw[_dp e] at q;exact _fe (h _ q.symm)
     . rw[_dn e] at q;have:=_cv (hx q);simp at this;omega
   . rw[_dn q1,_dn q0] at q
     by_cases e : a.val=1<;>by_cases f : b.val=1
     . exact _fx (by omega)
     . rw[_dp e,_dn f] at q;exact _fe (h _ q.symm)
     . rw[_dn e,_dp f] at q;exact _fe (h _ q)
     . rw[_dn e,_dn f] at q
       have:=_cv (hx q);simp at this;exact _fx (by omega)
 . intro a b q;dsimp only[y'] at q
   by_cases q1 : a.val=0<;>by_cases q0 : b.val=0
   . exact _fx (by omega)
   . rw[_dp q1,_dn q0] at q
     split_ifs at q
     . exact _fe (w _ q)
     . exact _fe (o _ q)
     . have:=_cv (hy q);simp at this;omega
   . rw[_dn q1,_dp q0] at q
     split_ifs at q
     . exact _fe (w _ q.symm)
     . exact _fe (o _ q.symm)
     . have:=_cv (hy q);simp at this;omega
   . rw[_dn q1,_dn q0] at q
     by_cases e : a.val=1<;>by_cases f : b.val=1
     . exact _fx (by omega)
     . rw[_dp e,_dn f] at q
       by_cases q3 : b.val=2
       . rw[_dp q3] at q;exact _fe (q5 q)
       . rw[_dn q3] at q;exact _fe (w _ q.symm)
     . rw[_dn e,_dp f] at q
       by_cases q4 : a.val=2
       . rw[_dp q4] at q;exact _fe (q5 q.symm)
       . rw[_dn q4] at q;exact _fe (w _ q)
     . rw[_dn e,_dn f] at q
       by_cases q4 : a.val=2<;>by_cases q3 : b.val=2
       . exact _fx (by omega)
       . rw[_dp q4,_dn q3] at q;exact _fe (o _ q.symm)
       . rw[_dn q4,_dp q3] at q;exact _fe (o _ q)
       . rw[_dn q4,_dn q3] at q
         have:=_cv (hy q);simp at this;exact _fx (by omega)
 . intro r;dsimp only[x'];split_ifs<;>first|exact q7|exact qc _
 . intro r;dsimp only[y'];split_ifs<;>first|exact q9|exact q8|exact qa _
 . intro r;dsimp only[x',y']
   by_cases d : r.val=0
   . rw[_dp d,_dp d];exact e1 _
   . rw[_dn d,_dn d]
     by_cases g : r.val=1
     . rw[_dp g,_dp g];exact h2.symm
     . rw[_dn g,_dn g]
       by_cases q6 : r.val=2
       . rw[_dp q6];have q2:(⟨r.val - 1,by omega⟩:Fin l)=⟨1,by omega⟩:=_fx (by (try dsimp only);omega);rw[q2];exact h4.symm
       . rw[_dn q6];exact e1 _
 . intro r;dsimp only[x',y']
   by_cases d : r.val=0
   . have z:(r.val+1)%(l+1)=1:=(by rw[d,_nm (by omega)]);rw[_dp d,_dn (by rw[z];omega),_dp z];exact h1
   . rw[_dn d]
     by_cases g : r.val=1
     . have z:(r.val+1)%(l+1)=2:=(by rw[g,_nm (by omega)]);rw[_dp g,_dn (by rw[z];omega),_dn (by rw[z];omega),_dp z];exact h3
     . rw[_dn g]
       by_cases qb : r.val=l
       . have z:(r.val+1)%(l+1)=0:=(by rw[qb,_ms0]);rw[_dp z];have ha':=e2 ⟨l - 1,by omega⟩;have h1':(⟨r.val - 1,by omega⟩:Fin l)=⟨l - 1,by omega⟩:=_fx (by (try dsimp only);omega)
         have h2':(⟨(l - 1+1)%l,_nl _ (by omega)⟩:Fin l)=⟨0,by omega⟩ :=
          _fx (by (try dsimp only);rw[show l - 1+1=l by omega,_ms0])
         rw[h1'];rw[h2'] at ha';exact ha'
       . have z:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[z];omega),_dn (by rw[z];omega),_dn (by rw[z];omega)];have ha':=e2 ⟨r.val - 1,by omega⟩
         have q2:(⟨(r.val+1)%(l+1) - 1,by omega⟩:Fin l) =
          ⟨(r.val - 1+1)%l,_nl _ (by omega)⟩ :=
          _fx (by (try dsimp only);rw[z,_nm (by omega)];omega)
         rw[q2];exact ha'
lemma _09 {G:_G V} {X Y:_F V} (f:_9 G X Y 2) : ∃ l,2<=l/\l<=X.card/\_9 G X Y l/\¬ _9 G X Y (l+1):=by
 let S:=(Finset.range (X.card+1)).filter (fun l=>2<=l/\_9 G X Y l)
 have w:2∈S:=by
  rcases f with ⟨x,y,e⟩
  have h:2<=X.card:=by
   have:(univ.image x).card<=X.card :=
    _clc (_isi fun i _=>e.2.2.2.1 i)
   rw[_cii _ e.2.1,_cfn] at this;exact this
  exact _mfr ⟨Finset.mem_range.mpr (by omega),le_rfl,⟨x,y,e⟩⟩
 obtain ⟨l,r,q⟩:=Finset.exists_max_image S id ⟨2,w⟩;rw[_mf0,Finset.mem_range] at r;refine ⟨l,r.2.1,by omega,r.2.2,fun z=>?_⟩;rcases z with ⟨x,y,e⟩
 have g:l+1<=X.card:=by
  have:(univ.image x).card<=X.card :=
   _clc (_isi fun i _=>e.2.2.2.1 i)
  rw[_cii _ e.2.1,_cfn] at this;exact this
 have o:l+1∈S:=_mfr ⟨Finset.mem_range.mpr (by omega),by omega,⟨x,y,e⟩⟩
 have:=q (l+1) o;simp at this
lemma _X {G:_G V} {X Y:_F V} {l k:ℕ} {x y:Fin l->V} (hc:_l G X Y l x y) (qd:¬ _9 G X Y (l+1)) (qb:∀ u∈X,k<=_0 G Y u) {xs:V} (q6:xs∈X) (q1:∀ i,x i≠xs) : let Y_C:=univ.image y
 let T:=univ.filter (fun i:Fin l=>G.Adj xs (y i))
 (∀ i∈T,Disjoint (_2 G (Y \ Y_C) xs) (_2 G (Y \ Y_C) (x i))) /\
 (∀ i∈T,∀ j∈T,i≠j->Disjoint (_2 G (Y \ Y_C) (x i)) (_2 G (Y \ Y_C) (x j))) /\
 l+(k - T.card)+T.card*(k - l)<=Y.card:=by
 intro Y_C T
 have o:∀ i∈T,Disjoint (_2 G (Y \ Y_C) xs) (_2 G (Y \ Y_C) (x i)):=by
  intro i hi;rw[_mf0] at hi;refine _dlr fun q9 h1 h2=>?_;rw[_1,_ms2] at h1 h2
  have q:∀ r,y r≠q9:=fun r qh =>
   h1.1.2 (Finset.mem_image.mpr ⟨r,_mv r,qh⟩)
  have q7:=hc.rotate i.val;have e:(0+i.val)%l=i.val:=(by rw[zero_add,_nm i.isLt]);have f:(⟨(0+i.val)%l,_nl _ (by have:=hc.1;omega)⟩:Fin l)=i:=_fx e;exact qd (_R q7 q6 h1.1.1 (fun r=>q1 _) (fun r=>q _) (by dsimp only;rw[f];exact hi.2) h1.2 (by dsimp only;rw[f];exact h2.2))
 have g:∀ i∈T,∀ j∈T,i≠j ->
  Disjoint (_2 G (Y \ Y_C) (x i)) (_2 G (Y \ Y_C) (x j)):=by
  intro i hi j hj qi;rw[_mf0] at hi hj;refine _dlr fun q9 h1 h2=>?_;rw[_1,_ms2] at h1 h2
  have q:∀ r,y r≠q9:=fun r qh =>
   h1.1.2 (Finset.mem_image.mpr ⟨r,_mv r,qh⟩)
  have q7:=hc.rotate i.val;let d:=(j.val+l - i.val)%l
  have qp:1<=d:=by
   by_contra h0;have ql:d=0:=by omega
   by_cases qq : i.val<=j.val
   . have qf:j.val+l - i.val=(j.val - i.val)+l:=(by omega);have qg:j.val - i.val<l:=(by omega);rw[show d=(j.val+l - i.val)%l from rfl,qf,_am,_nm qg] at ql;exact qi (_fx (by omega))
   . have qg:j.val+l - i.val<l:=(by omega);rw[show d=(j.val+l - i.val)%l from rfl,_nm qg] at ql;omega
  have qm:d<l:=_nl _ (by have:=hc.1;omega);have e:(0+i.val)%l=i.val:=by rw[zero_add,_nm i.isLt]
  have q8:(d+i.val)%l=j.val:=by
   have h1':(d+i.val)%l=((j.val+l - i.val)+i.val)%l:=by conv_lhs=>rw[_am0,_mm1,<- _am0]
   rw[h1',show j.val+l - i.val+i.val=j.val+l by omega,_am,
    _nm j.isLt]
  have f:(⟨(0+i.val)%l,_nl _ (by have:=hc.1;omega)⟩:Fin l)=i:=_fx e;have q4:(⟨(d+i.val)%l,_nl _ (by have:=hc.1;omega)⟩:Fin l)=j:=_fx q8;exact qd (_0s q7 qp qm q6 h1.1.1 (fun r=>q1 _) (fun r=>q _) (by dsimp only;rw[f];exact hi.2) (by dsimp only;rw[q4];exact hj.2) (by dsimp only;rw[f];exact h1.2) (by dsimp only;rw[q4];exact h2.2))
 refine ⟨o,g,?_⟩;have q3:Y_C⊆Y:=_isi fun i _=>hc.2.2.2.2.1 i;have q2:Y_C.card=l:=by rw[_cii _ hc.2.2.1,_cfn]
 have q5:k - T.card<=(_2 G (Y \ Y_C) xs).card:=by
  have qk:_2 G Y xs⊆_2 G (Y \ Y_C) xs∪T.image y:=by
   intro w hw;rw[_1] at hw
   by_cases qa : w∈Y_C
   . obtain ⟨i,_,rfl⟩:=_mg qa;exact _mur _ (_mgo y (_mfr ⟨_mv i,hw.2⟩))
   . exact _mul _ (_1.mpr ⟨_msr ⟨hw.1,qa⟩,hw.2⟩)
  have h1:=_lt0 (_clc qk) (Finset.card_union_le _ _);have h2:(T.image y).card=T.card:=_cii _ hc.2.2.1;have h3:=qb xs q6;unfold _0 at h3;omega
 have h:∀ i:Fin l,k - l<=(_2 G (Y \ Y_C) (x i)).card:=by
  intro i;have h1:=_q (G:=G) (S:=Y) (T:=Y_C) (u:=x i);have h2:=qb (x i) (hc.2.2.2.1 i);unfold _0 at h1 h2;omega
 let U:=T.biUnion (fun i=>_2 G (Y \ Y_C) (x i))
 have qe:T.card*(k - l)<=U.card:=by
  rw[Finset.card_biUnion (fun i hi j hj qi=>g i hi j hj qi)]
  calc T.card*(k - l)=∑ _i∈T,(k - l):=by rw[_sc,_sm]
    _ <=∑ i∈T,(_2 G (Y \ Y_C) (x i)).card:=_sls fun i _=>h i
 have q0:Disjoint (_2 G (Y \ Y_C) xs) U :=
  Finset.disjoint_right.mpr fun w hw qn=>by
   rw[Finset.mem_biUnion] at hw;rcases hw with ⟨i,hi,qj⟩;exact _dl (o i hi) qn qj
 have z:Disjoint Y_C (_2 G (Y \ Y_C) xs∪U):=by
  refine Finset.disjoint_union_right.mpr ⟨_dlr fun w qa hw => (_ms (_4 hw)).2 qa,
   Finset.disjoint_right.mpr fun w hw qa=>by
    rw[Finset.mem_biUnion] at hw;rcases hw with ⟨i,_,qj⟩
    exact (_ms (_4 qj)).2 qa⟩
 have qc:Y_C∪(_2 G (Y \ Y_C) xs∪U)⊆Y:=(by refine _us q3 (_us (_st _4 _ss) (Finset.biUnion_subset.mpr fun i _=>_st _4 _ss)));have qo:=_clc qc;rw[_cud z,_cud q0,q2] at qo;omega
theorem _Q (G:_G V) {X Y:_F V} {k:ℕ} (q9:2<=X.card) (qg:X.card<=k) (qk:Y.card<=2*k - 2) (f:∀ x∈X,k<=_0 G Y x) : _9 G X Y X.card:=by
 have q:∀ u∈X,∀ v∈X,2<=(_2 G Y u∩_2 G Y v).card:=by
  intro u hu v hv;have o:=f u hu;have h:=f v hv;have qi:=_cui (_2 G Y u) (_2 G Y v)
  have qj:(_2 G Y u∪_2 G Y v).card<=Y.card :=
   _clc (_us _4 _4)
  unfold _0 at o h;omega
 have qc:_9 G X Y 2:=by
  obtain ⟨u,hu,v,hv,huv⟩:=_3 q9;obtain ⟨y0,q3,y1,r,q0⟩:=_3 (q u hu v hv);rw[_mn1,_1,_1] at q3 r;let xf:Fin 2->V:=fun i=>if i.val=0 then u else v;let yf:Fin 2->V:=fun i=>if i.val=0 then y0 else y1;refine ⟨xf,yf,le_rfl,?_,?_,?_,?_,?_,?_⟩
  . intro ⟨a,ha⟩ ⟨b,hb⟩ hab;interval_cases a<;>interval_cases b<;>simp[xf] at hab ⊢
    . exact _fe (huv hab)
    . exact _fe (huv hab.symm)
  . intro ⟨a,ha⟩ ⟨b,hb⟩ hab;interval_cases a<;>interval_cases b<;>simp[yf] at hab ⊢
    . exact _fe (q0 hab)
    . exact _fe (q0 hab.symm)
  . intro ⟨a,ha⟩;interval_cases a<;>simp[xf,hu,hv]
  . intro ⟨a,ha⟩;interval_cases a<;>simp[yf,q3.1.1,r.1.1]
  . intro ⟨a,ha⟩;interval_cases a<;>simp[xf,yf,q3.1.2.symm,r.2.2.symm]
  . intro ⟨a,ha⟩;interval_cases a<;>simp[xf,yf,r.1.2,q3.2.2]
 obtain ⟨l,ql,qm,⟨x,y,hc⟩,hmax⟩:=_09 qc
 by_cases q5 : l=X.card
 . exact q5▸⟨x,y,hc⟩
 . exfalso;have qh:l<X.card:=(by omega);have q4:l<=k - 1:=(by omega);let X_C:=univ.image x;have q1:X_C.card=l:=by rw[_cii _ hc.2.1,_cfn]
   obtain ⟨xs,d⟩:=_cp
    (by
     have hs:=_csd
      (_isi fun i _=>hc.2.2.2.1 i:X_C⊆X)
     change (X \ X_C).card+X_C.card=X.card at hs;omega :
     0<(X \ X_C).card)
   rw[_ms2] at d
   have w:∀ i,x i≠xs:=fun i q2 =>
    d.2 (Finset.mem_image.mpr ⟨i,_mv i,q2⟩)
   obtain ⟨_,_,e⟩:=_X hc hmax f d.1 w;let T:=univ.filter (fun i:Fin l=>G.Adj xs (y i))
   by_cases qf : T.card=0
   .
    have z:∀ i:Fin l,¬ G.Adj xs (y i):=fun i q6=>by
     have:0<T.card:=Finset.card_pos.mpr ⟨i,_mfr ⟨_mv i,q6⟩⟩;omega
    let x0:=x ⟨0,by omega⟩;let x1:=x ⟨1,by omega⟩;have h1:=q xs d.1 x0 (hc.2.2.2.1 _);have h2:=q xs d.1 x1 (hc.2.2.2.1 _);obtain ⟨y1,r⟩:=_cp (by omega:0<(_2 G Y xs∩_2 G Y x0).card)
    obtain ⟨y2,g⟩:=_cp
     (by
      have:=pred_card_le_card_erase (s:=_2 G Y xs∩_2 G Y x1) (a:=y1);
      omega:0<((_2 G Y xs∩_2 G Y x1).erase y1).card)
    rw[_me0] at g;rw[_mn1,_1,_1] at r;have hy2':=g.2;rw[_mn1,_1,_1] at hy2';exact hmax (_0j hc d.1 r.1.1 hy2'.1.1 g.1.symm w (fun i q2=>z i (q2▸r.1.2)) (fun i q2=>z i (q2▸hy2'.1.2)) r.2.2 r.1.2 hy2'.1.2 hy2'.2.2)
   .
    have qe:1<=T.card:=by omega
    have qa:T.card<=l:=by
     have:=_clc (_fs (fun i:Fin l=>G.Adj xs (y i)) univ);simpa using this
    have qb:2*k - 1<=l+(k - T.card)+T.card*(k - l):=by
     have h1:(T.card:ℤ)>=1:=(by omega);have h2:(k:ℤ) - 1 - (l:ℤ)>=0:=(by omega);have q7:((T.card:ℤ) - 1)*((k:ℤ) - 1 - (l:ℤ))>=0:=mul_nonneg (by omega) h2
     have qd:(l:ℤ)+((k:ℤ) - (T.card:ℤ))+(T.card:ℤ)*((k:ℤ) - (l:ℤ)) =
      2*(k:ℤ) - 1+((T.card:ℤ) - 1)*((k:ℤ) - 1 - (l:ℤ)):=by ring
     have q8:((l+(k - T.card)+T.card*(k - l):ℕ):ℤ) =
      (l:ℤ)+((k:ℤ) - (T.card:ℤ))+(T.card:ℤ)*((k:ℤ) - (l:ℤ)):=by
      push_cast [Nat.cast_sub (by omega:T.card<=k),Nat.cast_sub (by omega:l<=k)];ring
     omega
    change l+(k - T.card)+T.card*(k - l)<=Y.card at e;omega
lemma _0b {G:_G V} {X Y:_F V} {l:ℕ} {x y:Fin l->V} (hc:_l G X Y l x y) (e:∀ i:Fin l,G.Adj (x ⟨0,by have:=hc.1;omega⟩) (y i))
 {j:ℕ} (qa:1<=j) (qb:j+1<l)
 {xs ynew:V} (q5:xs∈X) (q1:ynew∈Y)
 (h:∀ i,x i≠xs) (q:∀ i,y i≠ynew)
 (h1:G.Adj xs (y ⟨0,by have:=hc.1;omega⟩))
 (h2:G.Adj xs ynew) (h3:G.Adj (x ⟨j,by omega⟩) ynew) :
 _9 G X Y (l+1):=by
 rcases hc with ⟨hl,hx,hy,q9,q6,e1,e2⟩
 let x':Fin (l+1)->V:=fun r =>
  if g:r.val=0 then xs
  else if f:r.val<=j+1 then x ⟨j+1 - r.val,by omega⟩
  else x ⟨r.val - 1,by omega⟩
 let y':Fin (l+1)->V:=fun r =>
  if g:r.val=0 then y ⟨0,by omega⟩
  else if q2:r.val=1 then ynew
  else if f:r.val<=j+1 then y ⟨j+2 - r.val,by omega⟩
  else y ⟨r.val - 1,by omega⟩
 refine ⟨x',y',by omega,?_,?_,?_,?_,?_,?_⟩
 . intro a b z;dsimp only[x'] at z
   by_cases q0 : a.val=0<;>by_cases d : b.val=0
   . exact _fx (by omega)
   . rw[_dp q0,_dn d] at z;split_ifs at z<;>exact _fe (h _ z.symm)
   . rw[_dn q0,_dp d] at z;split_ifs at z<;>exact _fe (h _ z)
   . rw[_dn q0,_dn d] at z
     split_ifs at z<;>(have:=_cv (hx z);simp at this;exact _fx (by omega))
 . intro a b z;dsimp only[y'] at z
   by_cases q0 : a.val=0<;>by_cases d : b.val=0
   . exact _fx (by omega)
   . rw[_dp q0,_dn d] at z
     split_ifs at z
     . exact _fe (q _ z)
     . have:=_cv (hy z);simp at this;omega
     . have:=_cv (hy z);simp at this;omega
   . rw[_dn q0,_dp d] at z
     split_ifs at z
     . exact _fe (q _ z.symm)
     . have:=_cv (hy z);simp at this;omega
     . have:=_cv (hy z);simp at this;omega
   . rw[_dn q0,_dn d] at z
     by_cases q4 : a.val=1<;>by_cases q3 : b.val=1
     . exact _fx (by omega)
     . rw[_dp q4,_dn q3] at z;split_ifs at z<;>exact _fe (q _ z.symm)
     . rw[_dn q4,_dp q3] at z;split_ifs at z<;>exact _fe (q _ z)
     . rw[_dn q4,_dn q3] at z
       split_ifs at z<;>(have:=_cv (hy z);simp at this;exact _fx (by omega))
 . intro r;dsimp only[x'];split_ifs<;>first|exact q5|exact q9 _
 . intro r;dsimp only[y'];split_ifs<;>first|exact q1|exact q6 _
 . intro r;dsimp only[x',y']
   by_cases g : r.val=0
   . rw[_dp g,_dp g];exact h1.symm
   . rw[_dn g,_dn g]
     by_cases q2 : r.val=1
     . rw[_dp q2,_dp (by omega:r.val<=j+1)];have o:(⟨j+1 - r.val,by omega⟩:Fin l)=⟨j,by omega⟩:=_fx (by (try dsimp only);omega);rw[o];exact h3.symm
     . rw[_dn q2]
       by_cases f : r.val<=j+1
       . rw[_dp f,_dp f];have ha':=e2 ⟨j+1 - r.val,by omega⟩
         have o:(⟨(j+1 - r.val+1)%l,_nl _ (by omega)⟩:Fin l) =
          ⟨j+2 - r.val,by omega⟩:=_fx (by (try dsimp only);rw[_nm (by omega)];omega)
         rw[o] at ha';exact ha'.symm
       . rw[_dn f,_dn f];exact e1 _
 . intro r;dsimp only[x',y']
   by_cases g : r.val=0
   . have w:(r.val+1)%(l+1)=1:=(by rw[g,_nm (by omega)]);rw[_dp g,_dn (by rw[w];omega),_dp w];exact h2
   . rw[_dn g]
     by_cases f : r.val<=j+1
     . rw[_dp f];have w:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[w];omega),_dn (by rw[w];omega)]
       by_cases q7 : r.val=j+1
       . rw[_dn (by rw[w];omega)];have o:(⟨j+1 - r.val,by omega⟩:Fin l)=⟨0,by omega⟩:=_fx (by (try dsimp only);omega);rw[o];exact e _
       . rw[_dp (by rw[w];omega)]
         have o:(⟨j+2 - (r.val+1)%(l+1),by omega⟩:Fin l)=⟨j+1 - r.val,by omega⟩ :=
          _fx (by (try dsimp only);rw[w];omega)
         rw[o];exact (e1 _).symm
     . rw[_dn f]
       by_cases q8 : r.val=l
       . have w:(r.val+1)%(l+1)=0:=(by rw[q8,_ms0]);rw[_dp w];have ha':=e2 ⟨l - 1,by omega⟩;have h1':(⟨r.val - 1,by omega⟩:Fin l)=⟨l - 1,by omega⟩:=_fx (by (try dsimp only);omega)
         have h2':(⟨(l - 1+1)%l,_nl _ (by omega)⟩:Fin l)=⟨0,by omega⟩ :=
          _fx (by (try dsimp only);rw[show l - 1+1=l by omega,_ms0])
         rw[h1'];rw[h2'] at ha';exact ha'
       . have w:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[w];omega),_dn (by rw[w];omega),_dn (by rw[w];omega)];have ha':=e2 ⟨r.val - 1,by omega⟩
         have o:(⟨(r.val+1)%(l+1) - 1,by omega⟩:Fin l) =
          ⟨(r.val - 1+1)%l,_nl _ (by omega)⟩ :=
          _fx (by (try dsimp only);rw[w,_nm (by omega)];omega)
         rw[o];exact ha'
lemma _0u {G:_G V} {X Y:_F V} {l:ℕ} {x y:Fin l->V} (hc:_l G X Y l x y) {b j:ℕ} (qp:1<=b) (q4:b<l) (qq:1<=j) (qa:j<l) (qo:j≠b) (q0:∀ i:Fin l,G.Adj (x ⟨0,by have:=hc.1;omega⟩) (y i))
 (d:∀ i:Fin l,G.Adj (x ⟨b,q4⟩) (y i))
 {xs ynew:V} (q9:xs∈X) (q1:ynew∈Y)
 (h:∀ i,x i≠xs) (w:∀ i,y i≠ynew)
 (qh:G.Adj xs (y ⟨0,by have:=hc.1;omega⟩)) (qj:G.Adj xs (y ⟨b,q4⟩))
 (qi:G.Adj (x ⟨0,by have:=hc.1;omega⟩) ynew) (qk:G.Adj (x ⟨j,qa⟩) ynew) :
 _9 G X Y (l+1):=by
 rcases hc with ⟨hl,hx,hy,ql,qg,e1,e2⟩
 by_cases qn : j<b
 .
  let m:=l - b
  let x':Fin (l+1)->V:=fun r =>
   if f:r.val=0 then xs
   else if q3:r.val<=m then x ⟨l - r.val,by omega⟩
   else if e:r.val<=m+j then x ⟨r.val - m,by omega⟩
   else if o:r.val=m+j+1 then x ⟨0,by omega⟩
   else x ⟨r.val - m - 1,by omega⟩
  let y':Fin (l+1)->V:=fun r =>
   if f:r.val=0 then y ⟨b,q4⟩
   else if qb:r.val=1 then y ⟨0,by omega⟩
   else if q3:r.val<=m then y ⟨l+1 - r.val,by omega⟩
   else if e:r.val<=m+j then y ⟨r.val - m,by omega⟩
   else if o:r.val=m+j+1 then ynew
   else y ⟨r.val - m - 1,by omega⟩
  refine ⟨x',y',by omega,?_,?_,?_,?_,?_,?_⟩
  . intro u v huv;dsimp only[x'] at huv
    by_cases q7 : u.val=0<;>by_cases q6 : v.val=0
    . exact _fx (by omega)
    . rw[_dp q7,_dn q6] at huv;split_ifs at huv<;>exact _fe (h _ huv.symm)
    . rw[_dn q7,_dp q6] at huv;split_ifs at huv<;>exact _fe (h _ huv)
    . rw[_dn q7,_dn q6] at huv
      split_ifs at huv<;>(have:=_cv (hx huv);simp at this;exact _fx (by omega))
  . intro u v huv
    by_cases qf : u.val=m+j+1<;>by_cases qe : v.val=m+j+1
    . exact _fx (by omega)
    . have hu':y' u=ynew:=by dsimp only[y'];rw[_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dp qf]
      rw[hu'] at huv;dsimp only[y'] at huv
      split_ifs at huv<;>first|omega|exact _fe (w _ huv.symm)
    . have hv':y' v=ynew:=by dsimp only[y'];rw[_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dp qe]
      rw[hv'] at huv;dsimp only[y'] at huv
      split_ifs at huv<;>first|omega|exact _fe (w _ huv)
    . dsimp only[y'] at huv
      split_ifs at huv<;>try omega
      all_goals (have:=_cv (hy huv);simp at this;exact _fx (by omega))
  . intro r;dsimp only[x'];split_ifs<;>first|exact q9|exact ql _
  . intro r;dsimp only[y'];split_ifs<;>first|exact q1|exact qg _
  . intro r;dsimp only[x',y']
    by_cases f : r.val=0
    . rw[_dp f,_dp f];exact qj.symm
    . rw[_dn f,_dn f]
      by_cases qb : r.val=1
      . rw[_dp qb,_dp (by omega:r.val<=m)];have ha':=e2 ⟨l - 1,by omega⟩;have h1':(⟨l - r.val,by omega⟩:Fin l)=⟨l - 1,by omega⟩:=_fx (by (try dsimp only);omega)
        have h2':(⟨(l - 1+1)%l,_nl _ (by omega)⟩:Fin l)=⟨0,by omega⟩ :=
         _fx (by (try dsimp only);rw[show l - 1+1=l by omega,_ms0])
        rw[h1'];rw[h2'] at ha';exact ha'.symm
      . rw[_dn qb]
        by_cases q3 : r.val<=m
        . rw[_dp q3,_dp q3];have ha':=e2 ⟨l - r.val,by omega⟩
          have z:(⟨(l - r.val+1)%l,_nl _ (by omega)⟩:Fin l) =
           ⟨l+1 - r.val,by omega⟩:=_fx (by (try dsimp only);rw[_nm (by omega)];omega)
          rw[z] at ha';exact ha'.symm
        . rw[_dn q3,_dn q3]
          by_cases e : r.val<=m+j
          . rw[_dp e,_dp e];exact e1 _
          . rw[_dn e,_dn e]
            by_cases o : r.val=m+j+1
            . rw[_dp o,_dp o];exact qi.symm
            . rw[_dn o,_dn o];exact e1 _
  . intro r;dsimp only[x',y']
    by_cases f : r.val=0
    . have q:(r.val+1)%(l+1)=1:=(by rw[f,_nm (by omega)]);rw[_dp f,_dn (by rw[q];omega),_dp q];exact qh
    . rw[_dn f]
      by_cases q3 : r.val<=m
      . rw[_dp q3];have q:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega)]
        by_cases q5 : r.val=m
        . rw[_dn (by rw[q];omega),_dp (by rw[q];omega)];have z:(⟨l - r.val,by omega⟩:Fin l)=⟨b,q4⟩:=_fx (by (try dsimp only);omega);rw[z];exact d _
        . rw[_dp (by rw[q];omega)]
          have z:(⟨l+1 - (r.val+1)%(l+1),by omega⟩:Fin l)=⟨l - r.val,by omega⟩ :=
           _fx (by (try dsimp only);rw[q];omega)
          rw[z];exact (e1 _).symm
      . rw[_dn q3]
        by_cases e : r.val<=m+j
        . rw[_dp e];have q:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)]
          by_cases q5 : r.val=m+j
          . rw[_dn (by rw[q];omega),_dp (by rw[q];omega)];have z:(⟨r.val - m,by omega⟩:Fin l)=⟨j,qa⟩:=_fx (by (try dsimp only);omega);rw[z];exact qk
          . rw[_dp (by rw[q];omega)];have ha':=e2 ⟨r.val - m,by omega⟩
            have z:(⟨(r.val+1)%(l+1) - m,by omega⟩:Fin l) =
             ⟨(r.val - m+1)%l,_nl _ (by omega)⟩ :=
             _fx (by (try dsimp only);rw[q,_nm (by omega)];omega)
            rw[z];exact ha'
        . rw[_dn e]
          by_cases q8 : r.val=l
          . have q:(r.val+1)%(l+1)=0:=(by rw[q8,_ms0]);rw[_dp q]
            by_cases o : r.val=m+j+1
            . rw[_dp o];exact q0 _
            . rw[_dn o];have ha':=e2 ⟨b - 1,by omega⟩;have h1':(⟨r.val - m - 1,by omega⟩:Fin l)=⟨b - 1,by omega⟩:=_fx (by (try dsimp only);omega)
              have h2':(⟨(b - 1+1)%l,_nl _ (by omega)⟩:Fin l)=⟨b,q4⟩ :=
               _fx (by (try dsimp only);rw[_nm (by omega)];omega)
              rw[h1'];rw[h2'] at ha';exact ha'
          . have q:(r.val+1)%(l+1)=r.val+1:=_nm (by omega)
            by_cases o : r.val=m+j+1
            . rw[_dp o,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)];exact q0 _
            . rw[_dn o,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)];have ha':=e2 ⟨r.val - m - 1,by omega⟩
              have z:(⟨(r.val+1)%(l+1) - m - 1,by omega⟩:Fin l) =
               ⟨(r.val - m - 1+1)%l,_nl _ (by omega)⟩ :=
               _fx (by (try dsimp only);rw[q,_nm (by omega)];omega)
              rw[z];exact ha'
 .
  have qm:b<j:=by omega
  let x':Fin (l+1)->V:=fun r =>
   if f:r.val=0 then xs
   else if q2:r.val<=b then x ⟨b - r.val,by omega⟩
   else if g:r.val=b+1 then x ⟨j,qa⟩
   else if e:r.val<=j+1 then x ⟨j+b+1 - r.val,by omega⟩
   else x ⟨r.val - 1,by omega⟩
  let y':Fin (l+1)->V:=fun r =>
   if f:r.val=0 then y ⟨0,by omega⟩
   else if q2:r.val<=b then y ⟨b+1 - r.val,by omega⟩
   else if g:r.val=b+1 then ynew
   else if e:r.val<=j+1 then y ⟨j+b+2 - r.val,by omega⟩
   else y ⟨r.val - 1,by omega⟩
  refine ⟨x',y',by omega,?_,?_,?_,?_,?_,?_⟩
  . intro u v huv;dsimp only[x'] at huv
    by_cases q7 : u.val=0<;>by_cases q6 : v.val=0
    . exact _fx (by omega)
    . rw[_dp q7,_dn q6] at huv;split_ifs at huv<;>exact _fe (h _ huv.symm)
    . rw[_dn q7,_dp q6] at huv;split_ifs at huv<;>exact _fe (h _ huv)
    . rw[_dn q7,_dn q6] at huv
      split_ifs at huv<;>(have:=_cv (hx huv);simp at this;exact _fx (by omega))
  . intro u v huv
    by_cases qc : u.val=b+1<;>by_cases qd : v.val=b+1
    . exact _fx (by omega)
    . have hu':y' u=ynew:=by dsimp only[y'];rw[_dn (by omega),_dn (by omega),_dp qc]
      rw[hu'] at huv;dsimp only[y'] at huv
      split_ifs at huv<;>first|omega|exact _fe (w _ huv.symm)
    . have hv':y' v=ynew:=by dsimp only[y'];rw[_dn (by omega),_dn (by omega),_dp qd]
      rw[hv'] at huv;dsimp only[y'] at huv
      split_ifs at huv<;>first|omega|exact _fe (w _ huv)
    . dsimp only[y'] at huv
      split_ifs at huv<;>try omega
      all_goals (have:=_cv (hy huv);simp at this;exact _fx (by omega))
  . intro r;dsimp only[x'];split_ifs<;>first|exact q9|exact ql _
  . intro r;dsimp only[y'];split_ifs<;>first|exact q1|exact qg _
  . intro r;dsimp only[x',y']
    by_cases f : r.val=0
    . rw[_dp f,_dp f];exact qh.symm
    . rw[_dn f,_dn f]
      by_cases q2 : r.val<=b
      . rw[_dp q2,_dp q2];have ha':=e2 ⟨b - r.val,by omega⟩
        have z:(⟨(b - r.val+1)%l,_nl _ (by omega)⟩:Fin l) =
         ⟨b+1 - r.val,by omega⟩:=_fx (by (try dsimp only);rw[_nm (by omega)];omega)
        rw[z] at ha';exact ha'.symm
      . rw[_dn q2,_dn q2]
        by_cases g : r.val=b+1
        . rw[_dp g,_dp g];exact qk.symm
        . rw[_dn g,_dn g]
          by_cases e : r.val<=j+1
          . rw[_dp e,_dp e];have ha':=e2 ⟨j+b+1 - r.val,by omega⟩
            have z:(⟨(j+b+1 - r.val+1)%l,_nl _ (by omega)⟩:Fin l) =
             ⟨j+b+2 - r.val,by omega⟩:=_fx (by (try dsimp only);rw[_nm (by omega)];omega)
            rw[z] at ha';exact ha'.symm
          . rw[_dn e,_dn e];exact e1 _
  . intro r;dsimp only[x',y']
    by_cases f : r.val=0
    . have q:(r.val+1)%(l+1)=1:=(by rw[f,_nm (by omega)]);rw[_dp f,_dn (by rw[q];omega),_dp (by rw[q];omega)]
      have z:(⟨b+1 - (r.val+1)%(l+1),by omega⟩:Fin l)=⟨b,q4⟩ :=
       _fx (by (try dsimp only);rw[q];omega)
      rw[z];exact qj
    . rw[_dn f]
      by_cases q2 : r.val<=b
      . rw[_dp q2];have q:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega)]
        by_cases q5 : r.val=b
        . rw[_dn (by rw[q];omega),_dp (by rw[q];omega)];have z:(⟨b - r.val,by omega⟩:Fin l)=⟨0,by omega⟩:=_fx (by (try dsimp only);omega);rw[z];exact qi
        . rw[_dp (by rw[q];omega)]
          have z:(⟨b+1 - (r.val+1)%(l+1),by omega⟩:Fin l)=⟨b - r.val,by omega⟩ :=
           _fx (by (try dsimp only);rw[q];omega)
          rw[z];exact (e1 _).symm
      . rw[_dn q2]
        by_cases g : r.val=b+1
        . rw[_dp g];have q:(r.val+1)%(l+1)=b+2:=(by rw[g,_nm (by omega)]);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp (by rw[q];omega)]
          have z:(⟨j+b+2 - (r.val+1)%(l+1),by omega⟩:Fin l)=⟨j,qa⟩ :=
           _fx (by (try dsimp only);rw[q];omega)
          rw[z];exact (e1 _).symm
        . rw[_dn g]
          by_cases e : r.val<=j+1
          . rw[_dp e]
            by_cases q8 : r.val=l
            . have q:(r.val+1)%(l+1)=0:=(by rw[q8,_ms0]);rw[_dp q];have z:(⟨j+b+1 - r.val,by omega⟩:Fin l)=⟨b,q4⟩:=_fx (by (try dsimp only);omega);rw[z];exact d _
            . have q:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)]
              by_cases q5 : r.val=j+1
              . rw[_dn (by rw[q];omega)];have z:(⟨j+b+1 - r.val,by omega⟩:Fin l)=⟨b,q4⟩:=_fx (by (try dsimp only);omega);rw[z];exact d _
              . rw[_dp (by rw[q];omega)]
                have z:(⟨j+b+2 - (r.val+1)%(l+1),by omega⟩:Fin l) =
                 ⟨j+b+1 - r.val,by omega⟩:=_fx (by (try dsimp only);rw[q];omega)
                rw[z];exact (e1 _).symm
          . rw[_dn e]
            by_cases q8 : r.val=l
            . have q:(r.val+1)%(l+1)=0:=(by rw[q8,_ms0]);rw[_dp q];have ha':=e2 ⟨l - 1,by omega⟩;have h1':(⟨r.val - 1,by omega⟩:Fin l)=⟨l - 1,by omega⟩:=_fx (by (try dsimp only);omega)
              have h2':(⟨(l - 1+1)%l,_nl _ (by omega)⟩:Fin l)=⟨0,by omega⟩ :=
               _fx (by (try dsimp only);rw[show l - 1+1=l by omega,_ms0])
              rw[h1'];rw[h2'] at ha';exact ha'
            . have q:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)];have ha':=e2 ⟨r.val - 1,by omega⟩
              have z:(⟨(r.val+1)%(l+1) - 1,by omega⟩:Fin l) =
               ⟨(r.val - 1+1)%l,_nl _ (by omega)⟩ :=
               _fx (by (try dsimp only);rw[q,_nm (by omega)];omega)
              rw[z];exact ha'
lemma _0x {G:_G V} {X Y:_F V} {k l:ℕ} {x y:Fin l->V} (hc:_l G X Y l x y) (hk:3<=k) (kk:X.card=k) (kf:Y.card=2*k - 1) (qw:∀ x∈X,k<=_0 G Y x) (k7:l<k) (qx:¬ _9 G X Y (l+1)) {xs:V} (ql:xs∈X \ univ.image x) (q5:∀ i,x i≠xs) (e:∀ i∈univ.filter (fun i:Fin l=>G.Adj xs (y i)), Disjoint (_2 G (Y \ univ.image y) xs) (_2 G (Y \ univ.image y) (x i))) (q0:∀ i∈univ.filter (fun i:Fin l=>G.Adj xs (y i)), ∀ j∈univ.filter (fun i:Fin l=>G.Adj xs (y i)),i≠j -> Disjoint (_2 G (Y \ univ.image y) (x i)) (_2 G (Y \ univ.image y) (x j))) (qA:l+(k - (univ.filter (fun i:Fin l=>G.Adj xs (y i))).card) + (univ.filter (fun i:Fin l=>G.Adj xs (y i))).card*(k - l)<=Y.card) (k9:2<=(univ.filter (fun i:Fin l=>G.Adj xs (y i))).card) : ∃ Y0⊆Y,Y0.card=k - 1 /\ (∀ x∈X,_0 G (Y \ Y0) x<=1)/\(∀ y∈Y \ Y0,_0 G X y<=1):=by
 have kq:2<=l:=hc.1;let X_C:_F V:=univ.image x;let Y_C:_F V:=univ.image y;have qn:X_C⊆X:=_isi fun i _=>hc.2.2.2.1 i;have q7:Y_C⊆Y:=_isi fun i _=>hc.2.2.2.2.1 i;have qg:X_C.card=l:=(by rw[_cii _ hc.2.1,_cfn]);have qd:Y_C.card=l:=(by rw[_cii _ hc.2.2.1,_cfn]);rw[_ms2] at ql;let T:=univ.filter (fun i:Fin l=>G.Adj xs (y i));have hT2':2<=T.card:=k9
 have kd:T.card<=l:=by
  have:=_clc (_fs (fun i:Fin l=>G.Adj xs (y i)) univ);simpa using this
 have k6:l=k - 1:=by
  have h1:(T.card:ℤ)>=2:=(by omega);have h2:(k:ℤ) - 1 - (l:ℤ)>=0:=(by omega);have kc:0<=((T.card:ℤ) - 1)*((k:ℤ) - 1 - (l:ℤ)):=mul_nonneg (by omega) (by omega)
  have kh:(l:ℤ)+((k:ℤ) - (T.card:ℤ))+(T.card:ℤ)*((k:ℤ) - (l:ℤ)) =
   2*(k:ℤ) - 1+((T.card:ℤ) - 1)*((k:ℤ) - 1 - (l:ℤ)):=by ring
  have qP:((l+(k - T.card)+T.card*(k - l):ℕ):ℤ) =
   (l:ℤ)+((k:ℤ) - (T.card:ℤ))+(T.card:ℤ)*((k:ℤ) - (l:ℤ)):=by
   push_cast [Nat.cast_sub (by omega:T.card<=k),Nat.cast_sub (by omega:l<=k)];ring
  change l+(k - T.card)+T.card*(k - l)<=Y.card at qA;have qJ:((l+(k - T.card)+T.card*(k - l):ℕ):ℤ)<=2*(k:ℤ) - 1:=(by omega);have qz:((T.card:ℤ) - 1)*((k:ℤ) - 1 - (l:ℤ))=0:=(by linarith [qP,kh,qJ,kc]);rcases mul_eq_zero.mp qz with hA|hB<;>omega
 have qq:X=insert xs X_C :=
  (_eqc (_is ql.1 qn) (by rw[_cin ql.2,qg,kk];omega)).symm
 have qu:k - T.card<=(_2 G (Y \ Y_C) xs).card:=by
  have k3:_2 G Y xs⊆_2 G (Y \ Y_C) xs∪T.image y:=by
   intro w hw;rw[_1] at hw
   by_cases qE : w∈Y_C
   . obtain ⟨i,_,rfl⟩:=_mg qE;exact _mur _ (_mgo y (_mfr ⟨_mv i,hw.2⟩))
   . exact _mul _ (_1.mpr ⟨_msr ⟨hw.1,qE⟩,hw.2⟩)
  have h1:=_lt0 (_clc k3) (Finset.card_union_le _ _);have h2:(T.image y).card=T.card:=_cii _ hc.2.2.1;have h3:=qw xs ql.1;unfold _0 at h3;omega
 have q:∀ i:Fin l,1<=(_2 G (Y \ Y_C) (x i)).card:=fun i=>by
  have h1:=_q (G:=G) (S:=Y) (T:=Y_C) (u:=x i);have h2:=qw (x i) (hc.2.2.2.1 i);unfold _0 at h1 h2;omega
 let U:=T.biUnion (fun i=>_2 G (Y \ Y_C) (x i))
 have f:Disjoint (_2 G (Y \ Y_C) xs) U :=
  Finset.disjoint_right.mpr fun w hw hxs'=>by
   rw[Finset.mem_biUnion] at hw;rcases hw with ⟨i,hi,k5⟩;exact _dl (e i hi) hxs' k5
 have g:Disjoint Y_C (_2 G (Y \ Y_C) xs∪U) :=
  Finset.disjoint_union_right.mpr ⟨_dlr fun w qE hw=>(_ms (_4 hw)).2 qE,
   Finset.disjoint_right.mpr fun w hw qE=>by
    rw[Finset.mem_biUnion] at hw;rcases hw with ⟨i,_,k5⟩
    exact (_ms (_4 k5)).2 qE⟩
 have qt:Y_C∪(_2 G (Y \ Y_C) xs∪U)⊆Y :=
  _us q7 (_us (_st _4 _ss) (Finset.biUnion_subset.mpr fun i _=>_st _4 _ss))
 have ka:T.card<=U.card:=by
  rw[Finset.card_biUnion (fun i hi j hj qV=>q0 i hi j hj qV)]
  calc T.card=∑ _i∈T,1:=by simp
    _ <=∑ i∈T,(_2 G (Y \ Y_C) (x i)).card:=_sls fun i _=>q i
 have qT:Y_C.card+(_2 G (Y \ Y_C) xs).card+U.card<=2*k - 1:=by
  have ke:=_clc qt;rw[_cud g,_cud f] at ke;omega
 have qa:(_2 G (Y \ Y_C) xs).card=k - T.card:=(by omega);have qL:U.card=T.card:=by omega
 have q8:Y_C∪(_2 G (Y \ Y_C) xs∪U)=Y :=
  _eqc qt (by
   rw[_cud g,_cud f,qd,qa,qL,kf];omega)
 have q1:∀ i∈T,(_2 G (Y \ Y_C) (x i)).card=1:=by
  intro i hi;by_contra hne;have k4:1<(_2 G (Y \ Y_C) (x i)).card:=lt_of_le_of_ne (q i) (Ne.symm hne)
  have q4:∑ _r∈T,1<∑ r∈T,(_2 G (Y \ Y_C) (x r)).card :=
   Finset.sum_lt_sum (fun r _=>q r) ⟨i,hi,k4⟩
  rw[<- Finset.card_biUnion (fun a ha b hb kj=>q0 a ha b hb kj)] at q4;change ∑ _r∈T,1<U.card at q4;simp only[_sc,_sm,mul_one] at q4;omega
 by_cases qr : T.card=l
 . have q9:∀ i:Fin l,i∈T:=by
    have qo:T=univ:=_eqc (_su T) (by simp[qr]);intro i;rw[qo];exact _mv i
   refine ⟨Y_C,q7,by omega,?_,?_⟩
   . intro u hu;rw[qq] at hu;rcases _mi hu with qK|kg
     . rw[qK];change (_2 G (Y \ Y_C) xs).card<=1;omega
     . obtain ⟨i,_,rfl⟩:=_mg kg;change (_2 G (Y \ Y_C) (x i)).card<=1;rw[q1 i (q9 i)]
   . intro w hw
     by_contra k4;obtain ⟨u1,qD,u2,qC,qN⟩:=_3 (by unfold _0 at k4;omega:2<=(_2 G X w).card);rw[_1] at qD qC;rw[qq] at qD qC;rcases _mi qD.1 with qi|qG<;>rcases _mi qC.1 with qf|qO
     . exact qN (qi.trans qf.symm)
     . obtain ⟨i,_,rfl⟩:=_mg qO;exact _dl (e i (q9 i)) (_1.mpr ⟨hw,(qi▸qD.2).symm⟩) (_1.mpr ⟨hw,qC.2.symm⟩)
     . obtain ⟨i,_,rfl⟩:=_mg qG;exact _dl (e i (q9 i)) (_1.mpr ⟨hw,(qf▸qC.2).symm⟩) (_1.mpr ⟨hw,qD.2.symm⟩)
     . obtain ⟨i,_,rfl⟩:=_mg qG;obtain ⟨j,_,rfl⟩:=_mg qO;have qV:i≠j:=fun h=>qN (by rw[h]);exact _dl (q0 i (q9 i) j (q9 j) qV) (_1.mpr ⟨hw,qD.2.symm⟩) (_1.mpr ⟨hw,qC.2.symm⟩)
 . exfalso
   have qS:∃ j:Fin l,j∉T:=by
    by_contra qR;push Not at qR
    have:T=univ:=Finset.ext fun i=>⟨fun _=>_mv i,fun _=>qR i⟩;exact qr (by rw[this,_cfn])
   obtain ⟨j0,q6⟩:=qS;obtain ⟨qp,z⟩:=_cp (by have:=q j0;omega:0<(_2 G (Y \ Y_C) (x j0)).card);rw[_1,_ms2] at z
   have q3:∀ i∈T,∀ r:Fin l,G.Adj (x i) (y r):=by
    intro i hi r;have qy:Y=Y_C∪(Y \ Y_C):=(Finset.union_sdiff_of_subset q7).symm;have kb:=_d (G:=G) (S:=Y_C) (T:=Y \ Y_C) (u:=x i) (_dlr fun _ h1 h2=>(_ms h2).2 h1);rw[<- qy] at kb;have kn:=qw (x i) (hc.2.2.2.1 i);have kl:=q1 i hi
    have qo:_2 G Y_C (x i)=Y_C :=
     _eqc _4 (by unfold _0 at kb kn;omega)
    exact (_1.mp (qo.symm▸(show y r∈Y_C from _mgo y (_mv r)))).2
   have qc:qp∈_2 G (Y \ Y_C) xs∪U:=by
    have:qp∈Y_C∪(_2 G (Y \ Y_C) xs∪U):=q8.symm▸z.1.1;exact (_mu this).resolve_left z.1.2
   rcases _mu qc with qv|k1
   . obtain ⟨a,qj⟩:=_cp (by omega:0<T.card);have qm:=hc.rotate a.val;let d:=(j0.val+l - a.val)%l
     have k2:d≠0:=by
      intro k8
      have qh:j0=a:=by
       by_cases ki : a.val<=j0.val
       . rw[show d=((j0.val - a.val)+l)%l by dsimp only[d];congr 1;omega,
          _am,_nm (by have:=j0.isLt;omega)] at k8
         exact _fx (by omega)
       . rw[show d=(j0.val+l - a.val)%l from rfl,_nm (by have:=a.isLt;omega)] at k8;omega
      exact q6 (qh▸qj)
     have ko:d<l:=_nl _ (by omega);have qB:(0+a.val)%l=a.val:=by rw[zero_add,_nm a.isLt]
     have qe:(d+a.val)%l=j0.val:=by
      have h1':(d+a.val)%l=((j0.val+l - a.val)+a.val)%l:=(by conv_lhs=>rw[_am0,_mm1,<- _am0]);rw[h1',show j0.val+l - a.val+a.val=j0.val+l by omega,_am,_nm j0.isLt]
     have q2:(⟨(0+a.val)%l,_nl _ (by omega)⟩:Fin l)=a:=_fx qB;have qF:(⟨(d+a.val)%l,_nl _ (by omega)⟩:Fin l)=j0:=_fx qe
     have o:∀ r:Fin l,y ⟨(r.val+a.val)%l,_nl _ (by omega)⟩≠qp:=fun r qo =>
      z.1.2 (Finset.mem_image.mpr ⟨_,_mv _,qo⟩)
     by_cases qX : d=l - 1
     . have k0:=qm.rev
       exact qx (_R k0 ql.1 z.1.1 (fun r=>q5 _) (fun r=>o _)
        (by
         convert (_mf qj).2 using 2
         exact _fx (by dsimp only;rw[_sz,_ms0,_za,_nm a.isLt]))
        (_1.mp qv).2
        (by
         convert z.2 using 2
         exact _fx (by dsimp only;rw[_sz,<- qX];exact qe)))
     . exact qx (_0b qm
        (fun r=>by dsimp only;rw[q2];exact q3 a qj _)
        (by omega:1<=d) (by omega:d+1<l) ql.1 z.1.1
        (fun r=>q5 _) o
        (by dsimp only;rw[q2];exact (_mf qj).2)
        (_1.mp qv).2 (by dsimp only;rw[qF];exact z.2))
   . obtain ⟨a,qj,qk⟩:=Finset.mem_biUnion.mp k1;obtain ⟨b,qI⟩:=_cp (by rw[_ce qj];omega:0<(T.erase a).card);rw[_me0] at qI;have qm:=hc.rotate a.val;let db:=(b.val+l - a.val)%l;let dj:=(j0.val+l - a.val)%l
     have qW:1<=db:=by
      by_contra h0;have:db=0:=by omega
      by_cases kp : a.val<=b.val
      . rw[show db=((b.val - a.val)+l)%l by dsimp only[db];congr 1;omega,
         _am,_nm (by have:=b.isLt;omega)] at this
        exact qI.1 (_fx (by omega))
      . rw[show db=(b.val+l - a.val)%l from rfl,_nm (by have:=a.isLt;omega)] at this;omega
     have qY:1<=dj:=by
      by_contra h0;have:dj=0:=by omega
      have qh:j0=a:=by
       by_cases ki : a.val<=j0.val
       . rw[show dj=((j0.val - a.val)+l)%l by dsimp only[dj];congr 1;omega,
          _am,_nm (by have:=j0.isLt;omega)] at this
         exact _fx (by omega)
       . rw[show dj=(j0.val+l - a.val)%l from rfl,_nm (by have:=a.isLt;omega)] at this;omega
      exact q6 (qh▸qj)
     have qU:db<l:=_nl _ (by omega);have qZ:dj<l:=_nl _ (by omega);have km:(0+a.val)%l=a.val:=by rw[zero_add,_nm a.isLt]
     have qQ:(db+a.val)%l=b.val:=by
      have h1':(db+a.val)%l=((b.val+l - a.val)+a.val)%l:=(by conv_lhs=>rw[_am0,_mm1,<- _am0]);rw[h1',show b.val+l - a.val+a.val=b.val+l by omega,_am,_nm b.isLt]
     have qM:(dj+a.val)%l=j0.val:=by
      have h1':(dj+a.val)%l=((j0.val+l - a.val)+a.val)%l:=(by conv_lhs=>rw[_am0,_mm1,<- _am0]);rw[h1',show j0.val+l - a.val+a.val=j0.val+l by omega,_am,_nm j0.isLt]
     have qb:dj≠db:=fun qo=>by
      have qh:j0=b:=_fx (by rw[<- qM,qo,qQ]);exact q6 (qh▸qI.2)
     have q2:(⟨(0+a.val)%l,_nl _ (by omega)⟩:Fin l)=a:=_fx km;have qs:(⟨(db+a.val)%l,_nl _ (by omega)⟩:Fin l)=b:=_fx qQ;have qH:(⟨(dj+a.val)%l,_nl _ (by omega)⟩:Fin l)=j0:=_fx qM
     have o:∀ r:Fin l,y ⟨(r.val+a.val)%l,_nl _ (by omega)⟩≠qp:=fun r qo =>
      z.1.2 (Finset.mem_image.mpr ⟨_,_mv _,qo⟩)
     exact qx (_0u qm qW qU qY qZ qb
      (fun r=>by dsimp only;rw[q2];exact q3 a qj _)
      (fun r=>by dsimp only;rw[qs];exact q3 b qI.2 _)
      ql.1 z.1.1 (fun r=>q5 _) o
      (by dsimp only;rw[q2];exact (_mf qj).2)
      (by dsimp only;rw[qs];exact (_mf qI.2).2)
      (by dsimp only;rw[q2];exact (_1.mp qk).2)
      (by dsimp only;rw[qH];exact z.2))
theorem _0y (G:_G V) {X Y:_F V} {k:ℕ} (hk:3<=k) (kn:X.card=k) (ky:Y.card=2*k - 1) (q4:∀ x∈X,k<=_0 G Y x) : _9 G X Y k \/ (∃ Y0⊆Y,Y0.card=k - 1 /\ (∀ x∈X,_0 G (Y \ Y0) x<=1)/\(∀ y∈Y \ Y0,_0 G X y<=1)) \/ (∃ X1 X2 Y1 Y2:_F V,∃ q∈Y, X1∪X2=X/\Disjoint X1 X2/\X1.Nonempty/\X2.Nonempty /\ Y1∪Y2=Y.erase q/\Disjoint Y1 Y2/\Y1.card=k - 1/\Y2.card=k - 1 /\ (∀ x∈X1,∀ y∈Y2,¬ G.Adj x y)/\(∀ x∈X2,∀ y∈Y1,¬ G.Adj x y)):=by
 by_cases kd : _9 G X Y k
 . exact Or.inl kd
 have z1:_9 G X Y 2:=by
  suffices h2:∃ u∈X,∃ v∈X,u≠v/\2<=(_2 G Y u∩_2 G Y v).card by
   rcases h2 with ⟨u,hu,v,hv,huv,qY⟩;obtain ⟨y0,kl,y1,kk,kf⟩:=_3 qY;rw[_mn1,_1,_1] at kl kk;let xf:Fin 2->V:=fun i=>if i.val=0 then u else v;let yf:Fin 2->V:=fun i=>if i.val=0 then y0 else y1;refine ⟨xf,yf,le_rfl,?_,?_,?_,?_,?_,?_⟩
   . intro ⟨a,ha⟩ ⟨b,hb⟩ f;interval_cases a<;>interval_cases b<;>simp[xf] at f ⊢
     . exact _fe (huv f)
     . exact _fe (huv f.symm)
   . intro ⟨a,ha⟩ ⟨b,hb⟩ f;interval_cases a<;>interval_cases b<;>simp[yf] at f ⊢
     . exact _fe (kf f)
     . exact _fe (kf f.symm)
   . intro ⟨a,ha⟩;interval_cases a<;>simp[xf,hu,hv]
   . intro ⟨a,ha⟩;interval_cases a<;>simp[yf,kl.1.1,kk.1.1]
   . intro ⟨a,ha⟩;interval_cases a<;>simp[xf,yf,kl.1.2.symm,kk.2.2.symm]
   . intro ⟨a,ha⟩;interval_cases a<;>simp[xf,yf,kk.1.2,kl.2.2]
  by_contra k5;push Not at k5
  have kp:∑ y∈Y,_0 G X y*(_0 G X y - 1)<=k*(k - 1):=by
   have q9:∑ y∈Y,_0 G X y*(_0 G X y - 1) =
    ∑ u∈X,∑ v∈X.erase u,(_2 G Y u∩_2 G Y v).card:=by
    have z5:∀ y∈Y,_0 G X y*(_0 G X y - 1) =
     ∑ u∈X,∑ v∈X.erase u,(if G.Adj u y/\G.Adj v y then 1 else 0):=by
     intro y _
     have h1:∀ u∈X,(∑ v∈X.erase u,(if G.Adj u y/\G.Adj v y then 1 else 0)) =
      if G.Adj u y then _0 G X y - 1 else 0:=by
      intro u hu
      by_cases kr : G.Adj u y
      . simp only[kr,_ta,↓reduceIte]
        have kb:(∑ v∈X.erase u,if G.Adj v y then 1 else 0)=((_2 G X y).erase u).card:=by
         have qD:(_2 G X y).erase u=(X.erase u).filter (fun v=>G.Adj v y):=by ext v;simp[_1,adj_comm];tauto
         rw[qD,_cfl]
        rw[kb,_ce (_1.mpr ⟨hu,kr.symm⟩)];rfl
      . simp[kr]
     rw[_sc2 rfl h1]
     have h2:(∑ u∈X,if G.Adj u y then _0 G X y - 1 else 0) =
      (_2 G X y).card*(_0 G X y - 1):=by
      rw[<- Finset.sum_filter,_sc,_sm];congr 1;congr 1;ext u;simp[_1,adj_comm]
     rw[h2];rfl
    rw[_sc2 rfl z5];rw[sum_comm];refine _sc2 rfl fun u _=>?_;rw[sum_comm];refine _sc2 rfl fun v _=>?_;have qD:_2 G Y u∩_2 G Y v=Y.filter (fun y=>G.Adj u y/\G.Adj v y):=by ext y;simp[_1];tauto
    rw[qD,_cfl]
   rw[q9]
   calc ∑ u∈X,∑ v∈X.erase u,(_2 G Y u∩_2 G Y v).card
      <=∑ u∈X,∑ _v∈X.erase u,1:=_sls fun u hu =>
           _sls fun v hv=>by
             have:=k5 u hu v (_me hv).2 (_me hv).1.symm;omega
     _ =∑ u∈X,(k - 1):=_sc2 rfl fun u hu=>by
           rw[_sc,_sm,mul_one,_ce hu,kn]
     _ =k*(k - 1):=by rw[_sc,_sm,kn]
  have qJ:k*k<=∑ y∈Y,_0 G X y:=by
   rw[<- _L G X Y]
   calc k*k=X.card*k:=by rw[kn]
     _ =∑ _x∈X,k:=by rw[_sc,_sm]
     _ <=∑ x∈X,_0 G Y x:=_sls q4
  set S1:ℤ:=∑ y∈Y,(_0 G X y:ℤ);set S2:ℤ:=∑ y∈Y,((_0 G X y:ℤ)*(_0 G X y:ℤ))
  have kY:S1*S1<=(Y.card:ℤ)*S2:=by
   have z3:(0:ℤ)<=∑ y∈Y,((Y.card:ℤ)*(_0 G X y:ℤ) - S1) *
    ((Y.card:ℤ)*(_0 G X y:ℤ) - S1) :=
    Finset.sum_nonneg fun y _=>mul_self_nonneg _
   have kv:∑ y∈Y,((Y.card:ℤ)*(_0 G X y:ℤ) - S1) *
    ((Y.card:ℤ)*(_0 G X y:ℤ) - S1) =
    (Y.card:ℤ)*((Y.card:ℤ)*S2 - S1*S1):=by
    have h1:∀ y∈Y,((Y.card:ℤ)*(_0 G X y:ℤ) - S1) *
     ((Y.card:ℤ)*(_0 G X y:ℤ) - S1) =
     (Y.card:ℤ)*(Y.card:ℤ)*((_0 G X y:ℤ)*(_0 G X y:ℤ)) -
     2*(Y.card:ℤ)*S1*(_0 G X y:ℤ)+S1*S1:=fun y _=>by ring
    rw[_sc2 rfl h1,_sad,Finset.sum_sub_distrib,<- Finset.mul_sum,<- Finset.mul_sum,_sc,nsmul_eq_mul];change (Y.card:ℤ)*(Y.card:ℤ)*S2 - 2*(Y.card:ℤ)*S1*S1+(Y.card:ℤ)*(S1*S1)=_;ring
   rw[kv] at z3;have kV:(0:ℤ)<(Y.card:ℤ):=by omega
   nlinarith
  have kK:S2 - S1<=(k:ℤ)*((k:ℤ) - 1):=by
   have q9:S2 - S1=∑ y∈Y,((_0 G X y*(_0 G X y - 1):ℕ):ℤ):=by
    rw[show S2 - S1=∑ y∈Y,((_0 G X y:ℤ)*(_0 G X y:ℤ) - (_0 G X y:ℤ)) from by
     simp[S1,S2,Finset.sum_sub_distrib]]
    refine _sc2 rfl fun y _=>?_
    cases hd:_0 G X y with
    |zero=>simp
    |succ m=>push_cast;ring
   rw[q9];have ke:((∑ y∈Y,_0 G X y*(_0 G X y - 1):ℕ):ℤ)<=((k*(k - 1):ℕ):ℤ):=(by exact_mod_cast kp);have qc:((k*(k - 1):ℕ):ℤ)=(k:ℤ)*((k:ℤ) - 1):=by rw[Nat.cast_mul,Nat.cast_sub (by omega:1<=k)];simp
   rw[Nat.cast_sum] at ke;linarith
  have kw:(k:ℤ)*(k:ℤ)<=S1:=by
   have:((k*k:ℕ):ℤ)<=((∑ y∈Y,_0 G X y:ℕ):ℤ):=by exact_mod_cast qJ
   simpa[S1,Nat.cast_sum] using this
  have kI:(Y.card:ℤ)=2*(k:ℤ) - 1:=(by omega);rw[kI] at kY;have kC:S1*(S1 - (2*(k:ℤ) - 1))<=(2*(k:ℤ) - 1)*((k:ℤ)*((k:ℤ) - 1)):=by nlinarith
  have kG:(k:ℤ)*(k:ℤ)*((k:ℤ)*(k:ℤ) - (2*(k:ℤ) - 1))<=S1*(S1 - (2*(k:ℤ) - 1)):=by
   have hA:(0:ℤ)<=S1 - (k:ℤ)*(k:ℤ):=(by linarith);have hB:(0:ℤ)<=S1+(k:ℤ)*(k:ℤ) - (2*(k:ℤ) - 1):=by nlinarith
   nlinarith
  have kt:(2*(k:ℤ) - 1)*((k:ℤ)*((k:ℤ) - 1)) <
   (k:ℤ)*(k:ℤ)*((k:ℤ)*(k:ℤ) - (2*(k:ℤ) - 1)):=by
   have z7:(3:ℤ)<=(k:ℤ):=by omega
   have kT:(k:ℤ)*(k:ℤ)*((k:ℤ)*(k:ℤ) - (2*(k:ℤ) - 1)) -
    (2*(k:ℤ) - 1)*((k:ℤ)*((k:ℤ) - 1)) =
    (k:ℤ)*((k:ℤ) - 1)*((k:ℤ)*((k:ℤ) - 3)+1):=by ring
   have z0:(0:ℤ)<(k:ℤ)*((k:ℤ) - 1)*((k:ℤ)*((k:ℤ) - 3)+1):=by
    have h1:(0:ℤ)<(k:ℤ):=(by omega);have h2:(0:ℤ)<(k:ℤ) - 1:=(by omega);have h3:(0:ℤ)<(k:ℤ)*((k:ℤ) - 3)+1:=(by nlinarith);exact mul_pos (mul_pos h1 h2) h3
   linarith
  linarith
 obtain ⟨l,zb,z8,⟨x,y,hc⟩,hmax⟩:=_09 z1;have kP:l<k:=lt_of_le_of_ne (by omega) (fun q9=>kd (q9▸⟨x,y,hc⟩));let X_C:=univ.image x;let Y_C:=univ.image y;have qp:X_C⊆X:=_isi fun i _=>hc.2.2.2.1 i;have qm:Y_C⊆Y:=_isi fun i _=>hc.2.2.2.2.1 i;have kg:X_C.card=l:=(by rw[_cii _ hc.2.1,_cfn]);have k8:Y_C.card=l:=(by rw[_cii _ hc.2.2.1,_cfn]);obtain ⟨xs,ql⟩:=_cp (by have hs:=_csd qp;omega:0<(X \ X_C).card);rw[_ms2] at ql
 have o:∀ i,x i≠xs:=fun i q9 =>
  ql.2 (Finset.mem_image.mpr ⟨i,_mv i,q9⟩)
 have qe:∀ (q:V) (Y1 Y2:_F V),
  q∈Y->Y1∪Y2=Y.erase q->Disjoint Y1 Y2 ->
  Y1.card=k - 1->Y2.card=k - 1 ->
  (∀ u∈X_C,∀ w∈Y2,¬ G.Adj u w) ->
  (∀ w∈Y1,¬ G.Adj xs w) ->
  ∃ X1 X2 Y1' Y2':_F V,∃ ys∈Y,
   X1∪X2=X/\Disjoint X1 X2/\X1.Nonempty/\X2.Nonempty /\
   Y1'∪Y2'=Y.erase ys/\Disjoint Y1' Y2'/\Y1'.card=k - 1/\Y2'.card=k - 1 /\
   (∀ u∈X1,∀ w∈Y2',¬ G.Adj u w)/\(∀ u∈X2,∀ w∈Y1',¬ G.Adj u w):=by
  intro q Y1 Y2 kL qr q7 qk qs g q1
  have e:q∉Y1:=fun h =>
   (_me (qr▸_mul Y2 h)).1 rfl
  have q5:q∉Y2:=fun h =>
   (_me (qr▸_mur Y1 h)).1 rfl
  have qo:Y=insert q (Y1∪Y2):=by rw[qr,_ie kL]
  have q0:∀ u∈X_C,∀ w∈insert q Y1,G.Adj u w:=by
   intro u hu w hw
   have qc:_2 G Y u⊆insert q Y1:=by
    intro z hz;rw[_1] at hz;rw[qo] at hz;rcases _mi hz.1 with rfl|qM
    . exact _mis _ _
    . rcases _mu qM with kJ|kB
      . exact _mio kJ
      . exact _fe (g u hu z kB hz.2)
   have qA:(insert q Y1).card=k:=by rw[_cin e,qk];omega
   have kx:=q4 u (qp hu);have q9:_2 G Y u=insert q Y1:=_eqc qc (by unfold _0 at kx;omega);exact (_1.mp (q9.symm▸hw)).2
  have q6:∀ w∈insert q Y2,G.Adj xs w:=by
   intro w hw
   have qc:_2 G Y xs⊆insert q Y2:=by
    intro z hz;rw[_1] at hz;rw[qo] at hz;rcases _mi hz.1 with rfl|qM
    . exact _mis _ _
    . rcases _mu qM with kJ|kB
      . exact _fe (q1 z kJ hz.2)
      . exact _mio kB
   have qA:(insert q Y2).card=k:=by rw[_cin q5,qs];omega
   have kx:=q4 xs ql.1;have q9:_2 G Y xs=insert q Y2:=_eqc qc (by unfold _0 at kx;omega);exact (_1.mp (q9.symm▸hw)).2
  have qC:∀ u∈X,(∀ w∈Y2,¬ G.Adj u w)\/(∀ w∈Y1,¬ G.Adj u w):=by
   intro u hu
   by_contra qK;push Not at qK;rcases qK with ⟨⟨yb,qf,k4⟩,⟨ya,qj,kh⟩⟩;have qh:u∉X_C:=fun z2=>g u z2 yb qf k4;have qg:u≠xs:=fun h=>q1 ya qj (h▸kh);have qw:l - 2<=(Y1.erase ya).card:=by rw[_ce qj,qk];omega
   obtain ⟨Z,q3,qV⟩:=_esc qw;let eZ:Fin (l - 2) ≃ Z:=_fi qV
   let xf:Fin (l+1)->V:=fun r =>
    if h1:r.val<l - 1 then x ⟨r.val,by omega⟩
    else if h2:r.val=l - 1 then u
    else xs
   let yf:Fin (l+1)->V:=fun r =>
    if h0:r.val=0 then q
    else if h1:r.val<l - 1 then (eZ ⟨r.val - 1,by omega⟩).1
    else if h2:r.val=l - 1 then ya
    else yb
   have qu:Y1⊆Y:=fun w hw=>(_me (qr▸_mul Y2 hw)).2;have qN:Y2⊆Y:=fun w hw=>(_me (qr▸_mur Y1 hw)).2
   have kN:_l G X Y (l+1) xf yf:=by
    refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
    . intro a b f;dsimp only[xf] at f
      by_cases qG : a.val<l - 1<;>by_cases qI : b.val<l - 1
      . rw[_dp qG,_dp qI] at f
        have:=_cv (hc.2.1 f);simp at this;exact _fx (by omega)
      . rw[_dp qG,_dn qI] at f
        split_ifs at f
        . exact _fe (qh (f▸_mgo x (_mv _)))
        . exact _fe (o _ f)
      . rw[_dn qG,_dp qI] at f
        split_ifs at f
        . exact _fe (qh (f.symm▸_mgo x (_mv _)))
        . exact _fe (o _ f.symm)
      . rw[_dn qG,_dn qI] at f
        by_cases k3 : a.val=l - 1<;>by_cases k6 : b.val=l - 1
        . exact _fx (by omega)
        . rw[_dp k3,_dn k6] at f;exact _fe (qg f)
        . rw[_dn k3,_dp k6] at f;exact _fe (qg f.symm)
        . exact _fx (by omega)
    . intro a b f;dsimp only[yf] at f
      by_cases kO : a.val=0<;>by_cases kq : b.val=0
      . exact _fx (by omega)
      . rw[_dp kO,_dn kq] at f
        split_ifs at f
        . exact _fe (e (f▸(_me (q3 (eZ _).2)).2))
        . exact _fe (e (f▸qj))
        . exact _fe (q5 (f▸qf))
      . rw[_dn kO,_dp kq] at f
        split_ifs at f
        . exact _fe (e (f.symm▸(_me (q3 (eZ _).2)).2))
        . exact _fe (e (f.symm▸qj))
        . exact _fe (q5 (f.symm▸qf))
      . rw[_dn kO,_dn kq] at f
        by_cases qG : a.val<l - 1<;>by_cases qI : b.val<l - 1
        . rw[_dp qG,_dp qI] at f
          have:=_cv (eZ.injective (_sx f));simp at this;exact _fx (by omega)
        . rw[_dp qG,_dn qI] at f
          split_ifs at f
          . exact _fe ((_me (q3 (eZ _).2)).1 f)
          . exact _fe (_dl q7 (_me (q3 (eZ _).2)).2 (f▸qf))
        . rw[_dn qG,_dp qI] at f
          split_ifs at f
          . exact _fe ((_me (q3 (eZ _).2)).1 f.symm)
          . exact _fe (_dl q7 (_me (q3 (eZ _).2)).2 (f.symm▸qf))
        . rw[_dn qG,_dn qI] at f
          by_cases k3 : a.val=l - 1<;>by_cases k6 : b.val=l - 1
          . exact _fx (by omega)
          . rw[_dp k3,_dn k6] at f;exact _fe (_dl q7 qj (f▸qf))
          . rw[_dn k3,_dp k6] at f;exact _fe (_dl q7 qj (f.symm▸qf))
          . exact _fx (by omega)
    . intro r;dsimp only[xf];split_ifs<;>first|exact hc.2.2.2.1 _|exact hu|exact ql.1
    . intro r;dsimp only[yf];split_ifs
      . exact kL
      . exact qu (_me (q3 (eZ _).2)).2
      . exact qu qj
      . exact qN qf
    . intro r;dsimp only[xf,yf]
      by_cases kS : r.val=0
      . rw[_dp kS,_dp (by omega:r.val<l - 1)];exact (q0 _ (_mgo x (_mv _)) _ (_mis _ _)).symm
      . rw[_dn kS]
        by_cases k0 : r.val<l - 1
        . rw[_dp k0,_dp k0];exact (q0 _ (_mgo x (_mv _)) _ (_mio (_me (q3 (eZ _).2)).2)).symm
        . rw[_dn k0,_dn k0]
          by_cases qL : r.val=l - 1
          . rw[_dp qL,_dp qL];exact kh.symm
          . rw[_dn qL,_dn qL];exact (q6 yb (_mio qf)).symm
    . intro r;dsimp only[xf,yf]
      by_cases k0 : r.val<l - 1
      . rw[_dp k0];have qb:(r.val+1)%(l+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[qb];omega)]
        by_cases hlt' : r.val+1<l - 1
        . rw[_dp (by rw[qb];omega)];exact q0 _ (_mgo x (_mv _)) _ (_mio (_me (q3 (eZ _).2)).2)
        . rw[_dn (by rw[qb];omega),_dp (by rw[qb];omega)];exact q0 _ (_mgo x (_mv _)) _ (_mio qj)
      . rw[_dn k0]
        by_cases qL : r.val=l - 1
        . rw[_dp qL];have qb:(r.val+1)%(l+1)=l:=(by rw[show r.val+1=l by omega,_nm (by omega)]);rw[_dn (by rw[qb];omega),_dn (by rw[qb];omega),_dn (by rw[qb];omega)];exact k4
        . rw[_dn qL];have qb:(r.val+1)%(l+1)=0:=(by rw[show r.val+1=l+1 by omega,_ms0]);rw[_dp qb];exact q6 q (_mis _ _)
   exact hmax ⟨xf,yf,kN⟩
  let X1:=X.filter (fun u=>∀ w∈Y2,¬ G.Adj u w);let X2:=X \ X1;refine ⟨X1,X2,Y1,Y2,q,kL,Finset.union_sdiff_of_subset (_fs _ _),Finset.disjoint_sdiff,?_,?_,qr,q7,qk,qs,fun u hu=>(_mf hu).2,fun u hu=>?_⟩
  . exact ⟨x ⟨0,by omega⟩,_mfr ⟨hc.2.2.2.1 _,g _ (_mgo x (_mv _))⟩⟩
  . refine ⟨xs,_msr ⟨ql.1,fun h=>?_⟩⟩;obtain ⟨w,hw⟩:=_cp (by omega:0<Y2.card);exact (_mf h).2 w hw (q6 w (_mio hw))
  . rw[_ms2,_mf0] at hu;exact (qC u hu.1).resolve_left fun h=>hu.2 ⟨hu.1,h⟩
 obtain ⟨qv,qz,qZ⟩:=_X hc hmax q4 ql.1 o;let T:=univ.filter (fun i:Fin l=>G.Adj xs (y i))
 by_cases z6 : T.card=0
 .
  have qd:∀ i:Fin l,¬ G.Adj xs (y i):=fun i qS=>by
   have:0<T.card:=Finset.card_pos.mpr ⟨i,_mfr ⟨_mv i,qS⟩⟩;omega
  have qa:∀ i:Fin l,1<=(_2 G Y xs∩_2 G Y (x i)).card:=by
   intro i;have h1:=q4 xs ql.1;have h2:=q4 (x i) (hc.2.2.2.1 i);have za:=_cui (_2 G Y xs) (_2 G Y (x i))
   have kj:(_2 G Y xs∪_2 G Y (x i)).card<=Y.card :=
    _clc (_us _4 _4)
   unfold _0 at h1 h2;omega
  obtain ⟨q,d⟩:=_cp (qa ⟨0,by omega⟩);rw[_mn1,_1,_1] at d
  have qq:∀ i:Fin l,∀ w∈_2 G Y xs∩_2 G Y (x i),w=q:=by
   have qy:∀ (i:Fin l),∀ w1∈_2 G Y xs∩_2 G Y (x i),
    ∀ w2∈_2 G Y xs∩_2 G Y (x ⟨(i.val+1)%l,_nl _ (by omega)⟩),
    w1=w2:=by
    intro i w1 qF w2 qW
    by_contra hne;rw[_mn1,_1,_1] at qF qW;have kF:=hc.rotate i.val;have qP:(0+i.val)%l=i.val:=(by rw[zero_add,_nm i.isLt]);have qX:(1+i.val)%l=(i.val+1)%l:=by congr 1;omega
    have ki:(⟨(0+i.val)%l,_nl _ (by omega)⟩:Fin l)=i:=_fx qP
    have ka:(⟨(1+i.val)%l,_nl _ (by omega)⟩:Fin l) =
     ⟨(i.val+1)%l,_nl _ (by omega)⟩:=_fx qX
    exact hmax (_0j kF ql.1 qF.1.1 qW.1.1 hne (fun r=>o _) (fun r q9=>qd _ (q9▸qF.1.2)) (fun r q9=>qd _ (q9▸qW.1.2)) (by dsimp only;rw[ki];exact qF.2.2) qF.1.2 qW.1.2 (by dsimp only;rw[ka];exact qW.2.2))
   have kz:∀ m (hm:m<l),∀ w∈_2 G Y xs∩_2 G Y (x ⟨m,hm⟩),w=q:=by
    intro m
    induction m with
    |zero =>
     intro _ w hw;obtain ⟨w1,qF⟩:=_cp (qa ⟨1,by omega⟩)
     have h1:(⟨(0+1)%l,_nl _ (by omega)⟩:Fin l)=⟨1,by omega⟩ :=
      _fx (by (try dsimp only);rw[_nm (by omega)])
     have kQ:=qy ⟨0,by omega⟩ w hw w1 (h1▸qF);have kA:=qy ⟨0,by omega⟩ q (_mnr ⟨_1.mpr d.1,_1.mpr d.2⟩) w1 (h1▸qF);rw[kQ,kA]
    |succ m ih =>
     intro hm w hw;obtain ⟨wp,kU⟩:=_cp (qa ⟨m,by omega⟩);have qQ:=ih (by omega) wp kU
     have h1:(⟨(m+1)%l,_nl _ (by omega)⟩:Fin l)=⟨m+1,hm⟩ :=
      _fx (_nm hm)
     have q9:=qy ⟨m,by omega⟩ wp kU w (h1▸hw);rw[<- q9,qQ]
   exact fun i w hw=>kz i.val i.isLt w hw
  let Y2:=(_2 G Y xs).erase q;let Y1:=(Y.erase q) \ Y2;have q2:Y2⊆Y.erase q:=_ese q _4
  have g:∀ u∈X_C,∀ w∈Y2,¬ G.Adj u w:=by
   intro u hu w hw k2;obtain ⟨i,_,rfl⟩:=_mg hu;rw[_me0] at hw;exact hw.1 (qq i w (_mnr ⟨hw.2,_1.mpr ⟨_4 hw.2,k2⟩⟩))
  have qt:(_2 G Y xs).card=k:=by
   have kc:Disjoint (_2 G Y (x ⟨0,by omega⟩)) Y2 :=
    _dlr fun w qF qW =>
     g (x ⟨0,by omega⟩) (_mgo x (_mv _)) w qW (_1.mp qF).2
   have kj:=_clc (_us _4 (_st (_es _ _) _4) : _2 G Y (x ⟨0,by omega⟩)∪Y2⊆Y);rw[_cud kc,_ce (_1.mpr d.1)] at kj;have h1:=q4 xs ql.1;have h2:=q4 (x ⟨0,by omega⟩) (hc.2.2.2.1 _);unfold _0 at h1 h2;omega
  have qs:Y2.card=k - 1:=by rw[_ce (_1.mpr d.1),qt]
  have qk:Y1.card=k - 1:=by
   have hs:=_csd q2;rw[_ce d.1.1,ky,qs] at hs;change Y1.card+(k - 1)=2*k - 1 - 1 at hs;omega
  exact Or.inr (Or.inr (qe q Y1 Y2 d.1.1 (Finset.sdiff_union_of_subset q2) (_dlr fun _ h1 h2=>(_ms h1).2 h2) qk qs g fun w hw km => (_ms hw).2 (_mer ⟨(_me (_ms hw).1).1,_1.mpr ⟨(_me (_ms hw).1).2,km⟩⟩)))
 . by_cases z9 : T.card=1
   .
    obtain ⟨i0,k1⟩:=_cp (by omega:0<T.card);have hc':=hc.rotate i0.val;let x':Fin l->V:=fun i=>x ⟨(i.val+i0.val)%l,_nl _ (by omega)⟩;let y':Fin l->V:=fun i=>y ⟨(i.val+i0.val)%l,_nl _ (by omega)⟩
    have hYC':univ.image y'=Y_C:=by
     ext w;simp only[_mg0,_mv,_ta,Y_C,y'];constructor
     . rintro ⟨i,rfl⟩;exact ⟨_,rfl⟩
     . rintro ⟨j,rfl⟩;refine ⟨⟨(j.val+l - i0.val)%l,_nl _ (by omega)⟩,?_⟩;congr 1;apply _fx;dsimp only;have h1':((j.val+l - i0.val)%l+i0.val)%l=(j.val+l - i0.val+i0.val)%l:=(by conv_lhs=>rw[_am0,_mm1,<- _am0]);rw[h1',show j.val+l - i0.val+i0.val=j.val+l by omega,_am,_nm j.isLt]
    have hXC':univ.image x'=X_C:=by
     ext w;simp only[_mg0,_mv,_ta,X_C,x'];constructor
     . rintro ⟨i,rfl⟩;exact ⟨_,rfl⟩
     . rintro ⟨j,rfl⟩;refine ⟨⟨(j.val+l - i0.val)%l,_nl _ (by omega)⟩,?_⟩;congr 1;apply _fx;dsimp only;have h1':((j.val+l - i0.val)%l+i0.val)%l=(j.val+l - i0.val+i0.val)%l:=(by conv_lhs=>rw[_am0,_mm1,<- _am0]);rw[h1',show j.val+l - i0.val+i0.val=j.val+l by omega,_am,_nm j.isLt]
    have k9:(⟨(0+i0.val)%l,_nl _ (by omega)⟩:Fin l)=i0 :=
     _fx (by (try dsimp only);rw[zero_add,_nm i0.isLt])
    have ks:G.Adj xs (y' ⟨0,by omega⟩):=by dsimp only[y'];rw[k9];exact (_mf k1).2
    have qi:∀ i:Fin l,G.Adj xs (y' i)->i.val=0:=by
     intro i qS
     have kM:(⟨(i.val+i0.val)%l,_nl _ (by omega)⟩:Fin l)∈T :=
      _mfr ⟨_mv _,qS⟩
     have q9:(⟨(i.val+i0.val)%l,_nl _ (by omega)⟩:Fin l)=i0:=by
      by_contra hne
      have:2<=T.card:=Finset.one_lt_card.mpr ⟨_,kM,i0,k1,hne⟩;omega
     have k7:(i.val+i0.val)%l=i0.val:=_cv q9
     by_cases hlt' : i.val+i0.val<l
     . rw[_nm hlt'] at k7;omega
     . have kD:(i.val+i0.val)%l=i.val+i0.val - l:=by
        have hsp':i.val+i0.val=(i.val+i0.val - l)+l:=by omega
        conv_lhs=>rw[hsp']
        rw[_am,_nm (by omega)]
       rw[kD] at k7;omega
    have hxs_not':∀ i,x' i≠xs:=fun i=>o _;obtain ⟨h22',_,_⟩:=_X hc' hmax q4 ql.1 hxs_not'
    have h0_in_T':(⟨0,by omega⟩:Fin l)∈univ.filter (fun i:Fin l=>G.Adj xs (y' i)) :=
     _mfr ⟨_mv _,ks⟩
    have qE:Disjoint (_2 G (Y \ Y_C) xs) (_2 G (Y \ Y_C) (x' ⟨0,by omega⟩)):=by rw[<- hYC'];exact h22' ⟨0,by omega⟩ h0_in_T'
    have qU:k - 1<=(_2 G (Y \ Y_C) xs).card:=by
     have qc:_2 G Y xs⊆insert (y' ⟨0,by omega⟩) (_2 G (Y \ Y_C) xs):=by
      intro w hw;rw[_1] at hw
      by_cases qx : w∈Y_C
      . rw[<- hYC'] at qx;obtain ⟨i,_,rfl⟩:=_mg qx;have hi0':i=⟨0,by omega⟩:=_fx (qi i hw.2);rw[hi0'];exact _mis _ _
      . exact _mio (_1.mpr ⟨_msr ⟨hw.1,qx⟩,hw.2⟩)
     have h1:=_lt0 (_clc qc) (_cil _ _);have h2:=q4 xs ql.1;unfold _0 at h2;omega
    have qO:k - l<=(_2 G (Y \ Y_C) (x' ⟨0,by omega⟩)).card:=by
     have h1:=_q (G:=G) (S:=Y) (T:=Y_C) (u:=x' ⟨0,by omega⟩);have h2:=q4 (x' ⟨0,by omega⟩) (hc'.2.2.2.1 _);unfold _0 at h1 h2;omega
    have kR:Y_C.card+(_2 G (Y \ Y_C) xs).card+(_2 G (Y \ Y_C) (x' ⟨0,by omega⟩)).card<=Y.card:=by
     have z4:Disjoint Y_C (_2 G (Y \ Y_C) xs∪_2 G (Y \ Y_C) (x' ⟨0,by omega⟩)) :=
      Finset.disjoint_union_right.mpr ⟨_dlr fun w qx hw=>(_ms (_4 hw)).2 qx,_dlr fun w qx hw=>(_ms (_4 hw)).2 qx⟩
     have qc:Y_C∪(_2 G (Y \ Y_C) xs∪_2 G (Y \ Y_C) (x' ⟨0,by omega⟩))⊆Y :=
      _us qm (_us (_st _4 _ss) (_st _4 _ss))
     have kj:=_clc qc;rw[_cud z4,_cud qE] at kj;omega
    have q8:(_2 G (Y \ Y_C) xs).card=k - 1:=(by omega);have qT:(_2 G (Y \ Y_C) (x' ⟨0,by omega⟩)).card=k - l:=by omega
    have qH:∀ i:Fin l,G.Adj (x' ⟨0,by omega⟩) (y' i):=by
     have qc:_2 G Y_C (x' ⟨0,by omega⟩)⊆Y_C:=_4;have qR:Y=Y_C∪(Y \ Y_C):=(Finset.union_sdiff_of_subset qm).symm;have ko:=_d (G:=G) (S:=Y_C) (T:=Y \ Y_C) (u:=x' ⟨0,by omega⟩) (_dlr fun _ h1 h2=>(_ms h2).2 h1);rw[<- qR] at ko;have kH:=q4 (x' ⟨0,by omega⟩) (hc'.2.2.2.1 _)
     have q9:_2 G Y_C (x' ⟨0,by omega⟩)=Y_C :=
      _eqc qc (by unfold _0 at ko kH;omega)
     intro i;have kX:y' i∈Y_C:=by rw[<- hYC'];exact _mgo y' (_mv i)
     exact (_1.mp (q9.symm▸kX)).2
    let q:=y' ⟨0,by omega⟩;have qn:q∈Y:=hc'.2.2.2.2.1 _;let Y2:=_2 G (Y \ Y_C) xs;let Y1:=(Y.erase q) \ Y2
    have q2:Y2⊆Y.erase q:=fun w hw=>by
     rw[_1,_ms2] at hw;refine _mer ⟨?_,hw.1.1⟩;intro rfl;exact hw.1.2 (by rw[<- hYC'];exact _mgo y' (_mv _))
    have g:∀ u∈X_C,∀ w∈Y2,¬ G.Adj u w:=by
     intro u hu w hw k2;rw[<- hXC'] at hu;obtain ⟨j,_,rfl⟩:=_mg hu;rw[_1,_ms2] at hw
     have qB:∀ r,y' r≠w:=fun r q9 =>
      hw.1.2 (by rw[<- hYC'];exact Finset.mem_image.mpr ⟨r,_mv r,q9⟩)
     by_cases ku : j.val=0
     . have hj0':j=⟨0,by omega⟩:=_fx ku;rw[hj0'] at k2;exact _dl qE (_1.mpr ⟨_msr hw.1,hw.2⟩) (_1.mpr ⟨_msr hw.1,k2⟩)
     . by_cases kW : j.val=l - 1
       . have kE:=hc'.rev
         exact hmax (_R kE ql.1 hw.1.1 (fun r=>hxs_not' _) (fun r=>qB _)
          (by
           convert ks using 2
           exact _fx (by dsimp only;rw[_sz,_ms0]))
          hw.2
          (by
           convert k2 using 2
           exact _fx (by dsimp only;congr 1;omega)))
       . exact hmax (_0b hc' qH (by omega:1<=j.val) (by have:=j.isLt;omega) ql.1 hw.1.1 hxs_not' qB ks hw.2 k2)
    have qk:Y1.card=k - 1:=by
     have hs:=_csd q2;rw[_ce qn,ky] at hs;change Y1.card+Y2.card=2*k - 1 - 1 at hs;change Y2.card=k - 1 at q8;omega
    have q1:∀ w∈Y1,¬ G.Adj xs w:=by
     intro w hw km;rw[_ms2,_me0] at hw
     by_cases qx : w∈Y_C
     . rw[<- hYC'] at qx;obtain ⟨i,_,rfl⟩:=_mg qx;have hi0':i=⟨0,by omega⟩:=_fx (qi i km);exact hw.1.1 (by rw[hi0'])
     . exact hw.2 (_1.mpr ⟨_msr ⟨hw.1.2,qx⟩,km⟩)
    exact Or.inr (Or.inr (qe q Y1 Y2 qn (Finset.sdiff_union_of_subset q2) (_dlr fun _ h1 h2=>(_ms h1).2 h2) qk q8 g q1))
   . exact Or.inr (Or.inl (_0x hc hk kn ky q4 (by omega) hmax (_msr ql) o qv qz qZ (by change 2<=T.card;omega)))
lemma _0i {G:_G V} {A1 A2 B1 B2:_F V} {a b:ℕ} (ha:1<=a) (hb:1<=b) (qj:2<=a+b) (qa:Disjoint A1 A2) (q5:Disjoint B1 B2) (qk:a<=A1.card) (qn:b<=A2.card) (qq:a<=B1.card) (ql:b<=B2.card) (e:∀ x∈A1,∀ y∈B1,G.Adj x y) (q0:∀ x∈A2,∀ y∈B2,G.Adj x y) {x1 y1 x2 y2:V} (qf:x1∈A1) (qi:y1∈B1) (qg:x2∈A2) (qh:y2∈B2) (qm:G.Adj x1 y2) (qo:G.Adj x2 y1) : _9 G (A1∪A2) (B1∪B2) (a+b):=by
 obtain ⟨S1,l,q3⟩:=_esc (by rw[_ce qf];omega:a - 1<=(A1.erase x1).card);obtain ⟨S2,w,q4⟩:=_esc (by rw[_ce qg];omega:b - 1<=(A2.erase x2).card);obtain ⟨T1,o,q2⟩:=_esc (by rw[_ce qi];omega:a - 1<=(B1.erase y1).card);obtain ⟨T2,z,q1⟩:=_esc (by rw[_ce qh];omega:b - 1<=(B2.erase y2).card);let q8:Fin (a - 1) ≃ S1:=_fi q3;let q7:Fin (b - 1) ≃ S2:=_fi q4;let q9:Fin (a - 1) ≃ T1:=_fi q2;let q6:Fin (b - 1) ≃ T2:=_fi q1
 let xf:Fin (a+b)->V:=fun r =>
  if h1:r.val<a - 1 then (q8 ⟨r.val,h1⟩).1
  else if h2:r.val=a - 1 then x1
  else if h3:r.val<a+b - 1 then (q7 ⟨r.val - a,by omega⟩).1
  else x2
 let yf:Fin (a+b)->V:=fun r =>
  if h0:r.val=0 then y1
  else if h1:r.val<a then (q9 ⟨r.val - 1,by omega⟩).1
  else if h2:r.val=a then y2
  else (q6 ⟨r.val - a - 1,by omega⟩).1
 have g:∀ r:Fin (a+b),r.val<a->xf r∈A1:=fun r hr=>by
  dsimp only[xf];split_ifs with h1 h2
  . exact (_me (l (q8 _).2)).2
  . exact qf
  . omega
  . omega
 have d:∀ r:Fin (a+b),a<=r.val->xf r∈A2:=fun r hr=>by
  dsimp only[xf];split_ifs with h1 h2 h3
  . omega
  . omega
  . exact (_me (w (q7 _).2)).2
  . exact qg
 have f:∀ r:Fin (a+b),r.val<a->yf r∈B1:=fun r hr=>by
  dsimp only[yf];split_ifs
  . exact qi
  . exact (_me (o (q9 _).2)).2
 have h:∀ r:Fin (a+b),a<=r.val->yf r∈B2:=fun r hr=>by
  dsimp only[yf];split_ifs with h0 h1 h2
  . omega
  . omega
  . exact qh
  . exact (_me (z (q6 _).2)).2
 refine ⟨xf,yf,qj,?_,?_,?_,?_,?_,?_⟩
 . intro u v huv
   by_cases hu : u.val<a<;>by_cases hv : v.val<a
   . dsimp only[xf] at huv
     by_cases qb : u.val<a - 1<;>by_cases qd : v.val<a - 1
     . rw[_dp qb,_dp qd] at huv;exact _fx (by simpa using _cv (q8.injective (_sx huv)))
     . rw[_dp qb,_dn qd,_dp (by omega)] at huv;exact _fe ((_me (l (q8 _).2)).1 huv)
     . rw[_dn qb,_dp (by omega),_dp qd] at huv;exact _fe ((_me (l (q8 _).2)).1 huv.symm)
     . exact _fx (by omega)
   . exact _fe (_dl qa (g u hu) (huv▸d v (by omega)))
   . exact _fe (_dl qa (g v hv) (huv.symm▸d u (by omega)))
   . dsimp only[xf] at huv
     split_ifs at huv<;>first |omega|exact _fx (by omega)|exact _fe ((_me (w (q7 _).2)).1 huv)|exact _fe ((_me (w (q7 _).2)).1 huv.symm)|(have:=_cv (q7.injective (_sx huv));simp at this;exact _fx (by omega))
 . intro u v huv
   by_cases hu : u.val<a<;>by_cases hv : v.val<a
   . dsimp only[yf] at huv
     by_cases qe : u.val=0<;>by_cases qc : v.val=0
     . exact _fx (by omega)
     . rw[_dp qe,_dn qc,_dp hv] at huv;exact _fe ((_me (o (q9 _).2)).1 huv.symm)
     . rw[_dn qe,_dp hu,_dp qc] at huv;exact _fe ((_me (o (q9 _).2)).1 huv)
     . rw[_dn qe,_dp hu,_dn qc,_dp hv] at huv
       have:=_cv (q9.injective (_sx huv));simp at this;exact _fx (by omega)
   . exact _fe (_dl q5 (f u hu) (huv▸h v (by omega)))
   . exact _fe (_dl q5 (f v hv) (huv.symm▸h u (by omega)))
   . dsimp only[yf] at huv
     split_ifs at huv<;>first |omega|exact _fx (by omega)|exact _fe ((_me (z (q6 _).2)).1 huv.symm)|exact _fe ((_me (z (q6 _).2)).1 huv)|(have:=_cv (q6.injective (_sx huv));simp at this;exact _fx (by omega))
 . intro r;by_cases hr : r.val<a
   . exact _mul _ (g r hr)
   . exact _mur _ (d r (by omega))
 . intro r;by_cases hr : r.val<a
   . exact _mul _ (f r hr)
   . exact _mur _ (h r (by omega))
 . intro r;by_cases hr : r.val<a
   . exact (e _ (g r hr) _ (f r hr)).symm
   . exact (q0 _ (d r (by omega)) _ (h r (by omega))).symm
 . intro r
   by_cases qp : r.val=a - 1
   . have h1:xf r=x1:=by dsimp only[xf];rw[_dn (by omega),_dp qp]
     have q:(r.val+1)%(a+b)=a:=(by rw[show r.val+1=a by omega,_nm (by omega)]);have h2:yf ⟨(r.val+1)%(a+b),_nl _ (by omega)⟩=y2:=by dsimp only[yf];rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q]
     rw[h1,h2];exact qm
   . by_cases qr : r.val=a+b - 1
     . have h1:xf r=x2:=by
        dsimp only[xf];rw[_dn (by omega),_dn (by omega),_dn (by omega)]
       have q:(r.val+1)%(a+b)=0:=(by rw[show r.val+1=a+b by omega,_ms0]);have h2:yf ⟨(r.val+1)%(a+b),_nl _ (by omega)⟩=y1:=by dsimp only[yf];rw[_dp q]
       rw[h1,h2];exact qo
     . by_cases hr : r.val<a
       . have q:(r.val+1)%(a+b)=r.val+1:=_nm (by omega);exact e _ (g r hr) _ (f _ (by simp[q];omega))
       . have q:(r.val+1)%(a+b)=r.val+1:=_nm (by omega);exact q0 _ (d r (by omega)) _ (h _ (by simp[q];omega))
lemma _K {G:_G V} {M Y0:_F V} {k:ℕ} {w:V} (hk:3<=k) (hM:k<=M.card) (q7:Y0.card=k - 1) (l:w∉Y0) (h:∀ x∈M,∀ y∈Y0,G.Adj x y) (h2:2<=_0 G M w) : _9 G M (insert w Y0) k:=by
 obtain ⟨u1,q2,u2,q3,d⟩:=_3 h2;rw[_1] at q2 q3;have hM':k - 2<=((M.erase u1).erase u2).card:=by rw[_ce (_mer ⟨d.symm,q3.1⟩),_ce q2.1];omega
 obtain ⟨M',z,o⟩:=_esc hM';let eM:Fin (k - 2) ≃ M':=_fi o;let eY:Fin (k - 1) ≃ Y0:=_fi q7
 let xf:Fin k->V:=fun r =>
  if h0:r.val=0 then u1
  else if hl:r.val=k - 1 then u2
  else (eM ⟨r.val - 1,by omega⟩).1
 let yf:Fin k->V:=fun r =>
  if h0:r.val=0 then w
  else (eY ⟨r.val - 1,by omega⟩).1
 have q0:∀ r,xf r∈M:=fun r=>by
  dsimp only[xf];split_ifs
  . exact q2.1
  . exact q3.1
  . exact (_me (_me (z (eM _).2)).2).2
 refine ⟨xf,yf,by omega,?_,?_,q0,?_,?_,?_⟩
 . intro a b q;dsimp only[xf] at q
   by_cases f : a.val=0<;>by_cases g : b.val=0
   . exact _fx (by omega)
   . rw[_dp f,_dn g] at q
     split_ifs at q
     . exact _fe (d q)
     . exact _fe ((_me (_me (z (eM _).2)).2).1 q.symm)
   . rw[_dn f,_dp g] at q
     split_ifs at q
     . exact _fe (d q.symm)
     . exact _fe ((_me (_me (z (eM _).2)).2).1 q)
   . rw[_dn f,_dn g] at q
     by_cases q4 : a.val=k - 1<;>by_cases q5 : b.val=k - 1
     . exact _fx (by omega)
     . rw[_dp q4,_dn q5] at q;exact _fe ((_me (z (eM _).2)).1 q.symm)
     . rw[_dn q4,_dp q5] at q;exact _fe ((_me (z (eM _).2)).1 q)
     . rw[_dn q4,_dn q5] at q
       have:=_cv (eM.injective (_sx q));simp at this;exact _fx (by omega)
 . intro a b q;dsimp only[yf] at q
   by_cases f : a.val=0<;>by_cases g : b.val=0
   . exact _fx (by omega)
   . rw[_dp f,_dn g] at q;exact _fe (l (q▸(eY _).2))
   . rw[_dn f,_dp g] at q;exact _fe (l (q.symm▸(eY _).2))
   . rw[_dn f,_dn g] at q
     have:=_cv (eY.injective (_sx q));simp at this;exact _fx (by omega)
 . intro r;dsimp only[yf];split_ifs
   . exact _mis _ _
   . exact _mio (eY _).2
 . intro r;dsimp only[xf,yf]
   by_cases q1 : r.val=0
   . rw[_dp q1,_dp q1];exact q2.2
   . rw[_dn q1,_dn q1];exact (h _ (by have:=q0 r;dsimp only[xf] at this;rw[_dn q1] at this;exact this) _ (eY _).2).symm
 . intro r
   by_cases q6 : r.val=k - 1
   . have h1:xf r=u2:=by dsimp only[xf];rw[_dn (by omega),_dp q6]
     have e:(r.val+1)%k=0:=(by rw[show r.val+1=k by omega,_ms0]);have h2':yf ⟨(r.val+1)%k,_nl _ (by omega)⟩=w:=by dsimp only[yf];rw[_dp e]
     rw[h1,h2'];exact q3.2.symm
   . have e:(r.val+1)%k=r.val+1:=_nm (by omega);have h2':yf ⟨(r.val+1)%k,_nl _ (by omega)⟩∈Y0:=by dsimp only[yf];rw[_dn (by rw[e];omega)];exact (eY _).2
     exact h (xf r) (q0 r) _ h2'
theorem _0e (G:_G V) {A B:_F V} {k:ℕ} (hk:3<=k) (hAB:Disjoint A B) (hA:A.card=2*k) (hB:B.card=2*k) : _9 G A B k\/_9 Gᶜ A B k:=by
 obtain ⟨qj,q7⟩:=_cp (by omega:0<B.card);let B':=B.erase qj;have qY:B'.card=2*k - 1:=(by rw[_ce q7,hB]);let AR:=A.filter (fun a=>k<=_0 G B' a);let AB_set:=A \ AR
 have qP:∀ a∈AB_set,k<=_0 Gᶜ B' a:=by
  intro a ha;rw[_ms2,_mf0] at ha;have ka:=_5 (G:=G) (S:=B') (fun h=>_dl hAB ha.1 (_me h).2);have z6:¬ k<=_0 G B' a:=fun h=>ha.2 ⟨ha.1,h⟩;omega
 suffices k1:∀ H:_G V,
  (∃ X⊆A,X.card=k/\∀ x∈X,k<=_0 H B' x) ->
  _9 H A B k\/_9 Hᶜ A B k by
  by_cases hR : k<=AR.card
  . obtain ⟨X,qw,q8⟩:=_esc hR;exact k1 G ⟨X,_st qw (_fs _ _),q8,fun x hx=>(_mf (qw hx)).2⟩
  . have kg:k<=AB_set.card:=by
     have hs:=_csd (_fs (fun a=>k<=_0 G B' a) A);change AB_set.card+AR.card=A.card at hs;omega
    obtain ⟨X,qw,q8⟩:=_esc kg;have kI:=k1 Gᶜ ⟨X,_st qw _ss,q8,fun x hx=>qP x (qw hx)⟩;rcases kI with h1|h2
    . exact Or.inr h1
    . rw[compl_compl] at h2;exact Or.inl h2
 intro H ⟨X,hXA,q8,hXdeg⟩;have qE:B'⊆B:=_es _ _;rcases _0y H hk q8 qY hXdeg with qz|kX|kW
 . exact Or.inl (qz.mono hXA qE)
 .
  rcases kX with ⟨Y0,ke,kA,kh,kl⟩;have qB:(B' \ Y0).card=k:=by have hs:=_csd ke;omega
  have kn:Disjoint X (B' \ Y0) :=
   hAB.mono hXA (_st _ss qE)
  exact Or.inr ((_U hk kn q8 qB kh kl).mono hXA (_st _ss qE))
 .
  rcases kW with ⟨X1,X2,Y1,Y2,l,hysB',qp,qe,km,k3,hY12,hdisjY,hY1c,hY2c,hX1noY2,hX2noY1⟩
  by_contra kQ;push Not at kQ;rcases kQ with ⟨qS,qW⟩;have qn:Y1⊆B:=fun w hw=>qE (_me (hY12▸_mul Y2 hw)).2;have qo:Y2⊆B:=fun w hw=>qE (_me (hY12▸_mur Y1 hw)).2;have qL:l∈B:=qE hysB';have q4:l∉Y1:=fun h=>(_me (hY12▸_mul Y2 h)).1 rfl;have q5:l∉Y2:=fun h=>(_me (hY12▸_mur Y1 h)).1 rfl;have kc:X1⊆A:=_st (qp▸Finset.subset_union_left) hXA;have kb:X2⊆A:=_st (qp▸Finset.subset_union_right) hXA;have kV:1<=X1.card:=Finset.card_pos.mpr km;have kS:1<=X2.card:=Finset.card_pos.mpr k3;have kz:X1.card+X2.card=k:=(by rw[<- _cud qe,qp,q8]);have qx:B'=insert l (Y1∪Y2):=by rw[hY12,_ie hysB']
  have q3:∀ x∈X1,∀ y∈insert l Y1,H.Adj x y:=by
   intro x hx y hy
   have kd:_2 H B' x⊆insert l Y1:=fun z hz=>by
    rw[_1,qx] at hz;rcases _mi hz.1 with rfl|k6
    . exact _mis _ _
    . exact (_mu k6).elim _mio (fun h2=>_fe (hX1noY2 x hx z h2 hz.2))
   have qN:(insert l Y1).card=k:=by rw[_cin q4,hY1c];omega
   have kN:=hXdeg x (qp▸_mul X2 hx);have ks:=_eqc kd (by unfold _0 at kN;omega);exact (_1.mp (ks.symm▸hy)).2
  have q2:∀ x∈X2,∀ y∈insert l Y2,H.Adj x y:=by
   intro x hx y hy
   have kd:_2 H B' x⊆insert l Y2:=fun z hz=>by
    rw[_1,qx] at hz;rcases _mi hz.1 with rfl|k6
    . exact _mis _ _
    . exact (_mu k6).elim (fun h1=>_fe (hX2noY1 x hx z h1 hz.2)) _mio
   have qN:(insert l Y2).card=k:=by rw[_cin q5,hY2c];omega
   have kN:=hXdeg x (qp▸_mur X1 hx);have ks:=_eqc kd (by unfold _0 at kN;omega);exact (_1.mp (ks.symm▸hy)).2
  let A':=A \ X
  have qD:∀ u∈A',(∀ y∈Y2,¬ H.Adj u y)\/(∀ y∈Y1,¬ H.Adj u y):=by
   intro u hu
   by_contra qv;push Not at qv;rcases qv with ⟨⟨y2,qQ,ko⟩,⟨y1,qK,kt⟩⟩;have huA:u∈A:=(_ms hu).1;have qc:u∉X1:=fun h=>(_ms hu).2 (qp▸_mul X2 h);have q9:u∉X2:=fun h=>(_ms hu).2 (qp▸_mur X1 h)
   by_cases z4 : 2<=X1.card
   .
    obtain ⟨X1',f,kq⟩:=_esc (by omega:X1.card - 1<=X1.card);obtain ⟨x1,ku⟩:=_cp (by omega:0<X1'.card);obtain ⟨x2,ky⟩:=k3;have qq:X1.card - 2<=(Y1.erase y1).card:=by rw[_ce qK,hY1c];omega
    have qr:X2.card - 1<=(Y2.erase y2).card:=by rw[_ce qQ,hY2c];omega
    obtain ⟨T1,q1,kf⟩:=_esc qq;obtain ⟨T2,g,k9⟩:=_esc qr;let qm:Fin (X1.card - 1) ≃ X1':=_fi kq;let ql:Fin X2.card ≃ X2:=(Fintype.equivFinOfCardEq (by simp)).symm;let qA:Fin (X1.card - 2) ≃ T1:=_fi kf;let qs:Fin (X2.card - 1) ≃ T2:=_fi k9;let b:=X2.card
    let xf:Fin k->V:=fun r =>
     if h0:r.val=0 then u
     else if hb:r.val<=b then (ql ⟨r.val - 1,by omega⟩).1
     else (qm ⟨r.val - b - 1,by omega⟩).1
    let yf:Fin k->V:=fun r =>
     if h0:r.val=0 then y1
     else if h1:r.val=1 then y2
     else if hb:r.val<=b then (qs ⟨r.val - 2,by omega⟩).1
     else if hbp:r.val=b+1 then l
     else (qA ⟨r.val - b - 2,by omega⟩).1
    have qz:_l H A B k xf yf:=by
     refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
     . intro r s q;dsimp only[xf] at q
       by_cases qa : r.val=0<;>by_cases qJ : s.val=0
       . exact _fx (by omega)
       . rw[_dp qa,_dn qJ] at q;split_ifs at q
         . exact _fe (q9 (q▸(ql _).2))
         . exact _fe (qc (q▸f (qm _).2))
       . rw[_dn qa,_dp qJ] at q;split_ifs at q
         . exact _fe (q9 (q.symm▸(ql _).2))
         . exact _fe (qc (q.symm▸f (qm _).2))
       . rw[_dn qa,_dn qJ] at q
         by_cases qH : r.val<=b<;>by_cases kw : s.val<=b
         . rw[_dp qH,_dp kw] at q
           have:=_cv (ql.injective (_sx q));simp at this;exact _fx (by omega)
         . rw[_dp qH,_dn kw] at q;exact _fe (_dl qe (f (qm _).2) (q▸(ql _).2))
         . rw[_dn qH,_dp kw] at q;exact _fe (_dl qe (f (qm _).2) (q.symm▸(ql _).2))
         . rw[_dn qH,_dn kw] at q
           have:=_cv (qm.injective (_sx q));simp at this;exact _fx (by omega)
     . intro r s q
       have d:∀ t:Fin k,t.val=0\/b+1<t.val->yf t∈Y1:=fun t ht=>by
        dsimp only[yf];rcases ht with h0|kB
        . rw[_dp h0];exact qK
        . rw[_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega)];exact (_me (q1 (qA _).2)).2
       have e:∀ t:Fin k,1<=t.val/\t.val<=b->yf t∈Y2:=fun t ht=>by
        dsimp only[yf];rw[_dn (by omega)]
        by_cases h1 : t.val=1
        . rw[_dp h1];exact qQ
        . rw[_dn h1,_dp (by omega)];exact (_me (g (qs _).2)).2
       by_cases qX : r.val=b+1<;>by_cases kP : s.val=b+1
       . exact _fx (by omega)
       . have qM:yf r=l:=by dsimp only[yf];rw[_dn (by omega),_dn (by omega),_dn (by omega),_dp qX]
         rw[qM] at q
         by_cases kx : s.val=0\/b+1<s.val
         . exact _fe (q4 (q▸d s kx))
         . exact _fe (q5 (q▸e s (by omega)))
       . have k5:yf s=l:=by dsimp only[yf];rw[_dn (by omega),_dn (by omega),_dn (by omega),_dp kP]
         rw[k5] at q
         by_cases qT : r.val=0\/b+1<r.val
         . exact _fe (q4 (q.symm▸d r qT))
         . exact _fe (q5 (q.symm▸e r (by omega)))
       . by_cases qT : r.val=0\/b+1<r.val<;>by_cases kx : s.val=0\/b+1<s.val
         . dsimp only[yf] at q;rcases qT with qa|kO<;>rcases kx with qJ|kH
           . exact _fx (by omega)
           . rw[_dp qa,_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega)] at q;exact _fe ((_me (q1 (qA _).2)).1 q.symm)
           . rw[_dp qJ,_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega)] at q;exact _fe ((_me (q1 (qA _).2)).1 q)
           . rw[_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega)] at q
             have:=_cv (qA.injective (_sx q));simp at this;exact _fx (by omega)
         . exact _fe (_dl hdisjY (d r qT) (q▸e s (by omega)))
         . exact _fe (_dl hdisjY (d s kx) (q.symm▸e r (by omega)))
         . dsimp only[yf] at q
           split_ifs at q<;>first |omega|exact _fx (by omega)|exact _fe ((_me (g (qs _).2)).1 q.symm)|exact _fe ((_me (g (qs _).2)).1 q)|(have:=_cv (qs.injective (_sx q));simp at this;exact _fx (by omega))
     . intro r;dsimp only[xf];split_ifs
       . exact huA
       . exact kb (ql _).2
       . exact kc (f (qm _).2)
     . intro r;dsimp only[yf];split_ifs
       . exact qn qK
       . exact qo qQ
       . exact qo (_me (g (qs _).2)).2
       . exact qL
       . exact qn (_me (q1 (qA _).2)).2
     . intro r;dsimp only[xf,yf]
       by_cases qa : r.val=0
       . rw[_dp qa,_dp qa];exact kt.symm
       . rw[_dn qa,_dn qa]
         by_cases qH : r.val<=b
         . rw[_dp qH]
           by_cases qT : r.val=1
           . rw[_dp qT];exact (q2 _ (ql _).2 y2 (_mio qQ)).symm
           . rw[_dn qT,_dp qH];exact (q2 _ (ql _).2 _ (_mio (_me (g (qs _).2)).2)).symm
         . rw[_dn qH,_dn (by omega:r.val≠1),_dn qH]
           by_cases qX : r.val=b+1
           . rw[_dp qX];exact (q3 _ (f (qm _).2) l (_mis _ _)).symm
           . rw[_dn qX];exact (q3 _ (f (qm _).2) _ (_mio (_me (q1 (qA _).2)).2)).symm
     . intro r;dsimp only[xf,yf]
       by_cases qa : r.val=0
       . have o:(r.val+1)%k=1:=(by rw[qa,_nm (by omega)]);rw[_dp qa,_dn (by rw[o];omega),_dp o];exact ko
       . rw[_dn qa]
         by_cases qH : r.val<=b
         . rw[_dp qH];have o:(r.val+1)%k=r.val+1:=_nm (by omega);rw[_dn (by rw[o];omega),_dn (by rw[o];omega)]
           by_cases qM : r.val=b
           . rw[_dn (by rw[o];omega),_dp (by rw[o];omega)];exact q2 _ (ql _).2 l (_mis _ _)
           . rw[_dp (by rw[o];omega)];exact q2 _ (ql _).2 _ (_mio (_me (g (qs _).2)).2)
         . rw[_dn qH]
           by_cases kY : r.val=k - 1
           . have o:(r.val+1)%k=0:=(by rw[show r.val+1=k by omega,_ms0]);rw[_dp o];exact q3 _ (f (qm _).2) y1 (_mio qK)
           . have o:(r.val+1)%k=r.val+1:=_nm (by omega);rw[_dn (by rw[o];omega),_dn (by rw[o];omega),_dn (by rw[o];omega),_dn (by rw[o];omega)];exact q3 _ (f (qm _).2) _ (_mio (_me (q1 (qA _).2)).2)
    exact qS ⟨xf,yf,qz⟩
   .
    have z5:2<=X2.card:=(by omega);obtain ⟨X2',q0,kk⟩:=_esc (by omega:X2.card - 1<=X2.card);have qr:X2.card - 2<=(Y2.erase y2).card:=by rw[_ce qQ,hY2c];omega
    have qq:X1.card - 1<=(Y1.erase y1).card:=by rw[_ce qK,hY1c];omega
    obtain ⟨T2,g,k9⟩:=_esc qr;obtain ⟨T1,q1,kf⟩:=_esc qq;let ql:Fin (X2.card - 1) ≃ X2':=_fi kk;let qm:Fin X1.card ≃ X1:=(Fintype.equivFinOfCardEq (by simp)).symm;let qs:Fin (X2.card - 2) ≃ T2:=_fi k9;let qA:Fin (X1.card - 1) ≃ T1:=_fi kf;let a:=X1.card
    let xf:Fin k->V:=fun r =>
     if h0:r.val=0 then u
     else if ha:r.val<=a then (qm ⟨r.val - 1,by omega⟩).1
     else (ql ⟨r.val - a - 1,by omega⟩).1
    let yf:Fin k->V:=fun r =>
     if h0:r.val=0 then y2
     else if h1:r.val=1 then y1
     else if ha:r.val<=a then (qA ⟨r.val - 2,by omega⟩).1
     else if hap:r.val=a+1 then l
     else (qs ⟨r.val - a - 2,by omega⟩).1
    have qz:_l H A B k xf yf:=by
     refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
     . intro r s q;dsimp only[xf] at q
       by_cases qa : r.val=0<;>by_cases qJ : s.val=0
       . exact _fx (by omega)
       . rw[_dp qa,_dn qJ] at q;split_ifs at q
         . exact _fe (qc (q▸(qm _).2))
         . exact _fe (q9 (q▸q0 (ql _).2))
       . rw[_dn qa,_dp qJ] at q;split_ifs at q
         . exact _fe (qc (q.symm▸(qm _).2))
         . exact _fe (q9 (q.symm▸q0 (ql _).2))
       . rw[_dn qa,_dn qJ] at q
         by_cases qI : r.val<=a<;>by_cases kC : s.val<=a
         . rw[_dp qI,_dp kC] at q
           have:=_cv (qm.injective (_sx q));simp at this;exact _fx (by omega)
         . rw[_dp qI,_dn kC] at q;exact _fe (_dl qe (qm _).2 (q▸q0 (ql _).2))
         . rw[_dn qI,_dp kC] at q;exact _fe (_dl qe (qm _).2 (q.symm▸q0 (ql _).2))
         . rw[_dn qI,_dn kC] at q
           have:=_cv (ql.injective (_sx q));simp at this;exact _fx (by omega)
     . intro r s q
       have e:∀ t:Fin k,t.val=0\/a+1<t.val->yf t∈Y2:=fun t ht=>by
        dsimp only[yf];rcases ht with h0|kB
        . rw[_dp h0];exact qQ
        . rw[_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega)];exact (_me (g (qs _).2)).2
       have d:∀ t:Fin k,1<=t.val/\t.val<=a->yf t∈Y1:=fun t ht=>by
        dsimp only[yf];rw[_dn (by omega)]
        by_cases h1 : t.val=1
        . rw[_dp h1];exact qK
        . rw[_dn h1,_dp (by omega)];exact (_me (q1 (qA _).2)).2
       by_cases qX : r.val=a+1<;>by_cases kP : s.val=a+1
       . exact _fx (by omega)
       . have qM:yf r=l:=by dsimp only[yf];rw[_dn (by omega),_dn (by omega),_dn (by omega),_dp qX]
         rw[qM] at q
         by_cases kD : s.val=0\/a+1<s.val
         . exact _fe (q5 (q▸e s kD))
         . exact _fe (q4 (q▸d s (by omega)))
       . have k5:yf s=l:=by dsimp only[yf];rw[_dn (by omega),_dn (by omega),_dn (by omega),_dp kP]
         rw[k5] at q
         by_cases kv : r.val=0\/a+1<r.val
         . exact _fe (q5 (q.symm▸e r kv))
         . exact _fe (q4 (q.symm▸d r (by omega)))
       . by_cases kv : r.val=0\/a+1<r.val<;>by_cases kD : s.val=0\/a+1<s.val
         . dsimp only[yf] at q;rcases kv with qa|kO<;>rcases kD with qJ|kH
           . exact _fx (by omega)
           . rw[_dp qa,_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega)] at q;exact _fe ((_me (g (qs _).2)).1 q.symm)
           . rw[_dp qJ,_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega)] at q;exact _fe ((_me (g (qs _).2)).1 q)
           . rw[_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega),_dn (by omega)] at q
             have:=_cv (qs.injective (_sx q));simp at this;exact _fx (by omega)
         . exact _fe (_dl hdisjY (d s (by omega)) (q.symm▸e r kv))
         . exact _fe (_dl hdisjY (d r (by omega)) (q▸e s kD))
         . dsimp only[yf] at q
           split_ifs at q<;>omega
     . intro r;dsimp only[xf];split_ifs
       . exact huA
       . exact kc (qm _).2
       . exact kb (q0 (ql _).2)
     . intro r;dsimp only[yf];split_ifs
       . exact qo qQ
       . exact qn qK
       . exact qn (_me (q1 (qA _).2)).2
       . exact qL
       . exact qo (_me (g (qs _).2)).2
     . intro r;dsimp only[xf,yf]
       by_cases qa : r.val=0
       . rw[_dp qa,_dp qa];exact ko.symm
       . rw[_dn qa,_dn qa]
         by_cases qI : r.val<=a
         . rw[_dp qI]
           by_cases qT : r.val=1
           . rw[_dp qT];exact (q3 _ (qm _).2 y1 (_mio qK)).symm
           . rw[_dn qT,_dp qI];exact (q3 _ (qm _).2 _ (_mio (_me (q1 (qA _).2)).2)).symm
         . rw[_dn qI,_dn (by omega:r.val≠1),_dn qI]
           by_cases qX : r.val=a+1
           . rw[_dp qX];exact (q2 _ (q0 (ql _).2) l (_mis _ _)).symm
           . rw[_dn qX];exact (q2 _ (q0 (ql _).2) _ (_mio (_me (g (qs _).2)).2)).symm
     . intro r;dsimp only[xf,yf]
       by_cases qa : r.val=0
       . have o:(r.val+1)%k=1:=(by rw[qa,_nm (by omega)]);rw[_dp qa,_dn (by rw[o];omega),_dp o];exact kt
       . rw[_dn qa]
         by_cases qI : r.val<=a
         . rw[_dp qI];have o:(r.val+1)%k=r.val+1:=_nm (by omega);rw[_dn (by rw[o];omega),_dn (by rw[o];omega)]
           by_cases qM : r.val=a
           . rw[_dn (by rw[o];omega),_dp (by rw[o];omega)];exact q3 _ (qm _).2 l (_mis _ _)
           . rw[_dp (by rw[o];omega)];exact q3 _ (qm _).2 _ (_mio (_me (q1 (qA _).2)).2)
         . rw[_dn qI]
           by_cases kY : r.val=k - 1
           . have o:(r.val+1)%k=0:=(by rw[show r.val+1=k by omega,_ms0]);rw[_dp o];exact q2 _ (q0 (ql _).2) y2 (_mio qQ)
           . have o:(r.val+1)%k=r.val+1:=_nm (by omega);rw[_dn (by rw[o];omega),_dn (by rw[o];omega),_dn (by rw[o];omega),_dn (by rw[o];omega)];exact q2 _ (q0 (ql _).2) _ (_mio (_me (g (qs _).2)).2)
    exact qS ⟨xf,yf,qz⟩
  let A'1:=A'.filter (fun u=>∀ y∈Y2,¬ H.Adj u y);let A'2:=A' \ A'1;let M1:=X1∪A'1;let M2:=X2∪A'2;have qu:M1⊆A:=_us kc (_st (_fs _ _) _ss);have qt:M2⊆A:=_us kb (_st _ss _ss)
  have qk:∀ x∈M1,∀ y∈Y2,Hᶜ.Adj x y:=fun x hx y hy=>by
   refine ⟨fun h=>_dl hAB (qu hx) (h▸qo hy),?_⟩;rcases _mu hx with h1|h2
   . exact hX1noY2 x h1 y hy
   . exact (_mf h2).2 y hy
  have qg:∀ x∈M2,∀ y∈Y1,Hᶜ.Adj x y:=fun x hx y hy=>by
   refine ⟨fun h=>_dl hAB (qt hx) (h▸qn hy),?_⟩;rcases _mu hx with h1|h2
   . exact hX2noY1 x h1 y hy
   . rw[_ms2,_mf0] at h2;exact (qD x h2.1).resolve_left (fun h=>h2.2 ⟨h2.1,h⟩) y hy
  have qO:Disjoint M1 M2:=by
   refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨qe,?_⟩,Finset.disjoint_union_right.mpr ⟨?_,Finset.disjoint_sdiff⟩⟩
   . exact _dlr fun x ku ky=>(_ms (_ms ky).1).2 (qp▸_mul X2 ku)
   . exact _dlr fun x ku ky=>(_ms (_mf ku).1).2 (qp▸_mur X1 ky)
  have kr:M1.card+M2.card=2*k:=by
   rw[<- _cud qO]
   have ks:M1∪M2=A:=by
    ext x;constructor
    . intro hx;exact (_mu hx).elim (fun h=>qu h) (fun h=>qt h)
    . intro kM
      by_cases kK : x∈X
      . rw[<- qp] at kK;exact (_mu kK).elim (fun h=>_mul _ (_mul _ h)) (fun h=>_mur _ (_mul _ h))
      . have hxA':x∈A':=_msr ⟨kM,kK⟩
        by_cases h1 : x∈A'1
        . exact _mul _ (_mur _ h1)
        . exact _mur _ (_mur _ (_msr ⟨hxA',h1⟩))
   rw[ks,hA]
  have qf:∀ (M Y0:_F V),M⊆A->Y0⊆B->k+1<=M.card->Y0.card=k - 1 ->
   (∀ x∈M,∀ y∈Y0,Hᶜ.Adj x y)->False:=by
   intro M Y0 kG kj z3 kJ k7
   have qC:∀ y∈B \ Y0,_0 Hᶜ M y<=1:=fun y hy=>by
    by_contra kB;rw[_ms2] at hy;have qz:=_K hk (by omega) kJ hy.2 k7 (by omega);exact qW (qz.mono kG (_is hy.1 kj))
   have ki:k<=(B \ Y0).card:=by have hs:=_csd kj;omega
   obtain ⟨Ystar,qi,qy⟩:=_esc ki;obtain ⟨Mstar,q6,k2⟩:=_esc z3
   have qR:∀ y∈Ystar,k<=_0 H Mstar y:=by
    intro y hy;have kU:y∈B \ Y0:=qi hy;have kL:_0 Hᶜ Mstar y<=1:=_lt0 (_Y q6) (qC y kU);have ka:=_5 (G:=H) (S:=Mstar) (fun h=>_dl hAB (kG (q6 h)) (_ms kU).1);omega
   have k0:=_Q H (X:=Ystar) (Y:=Mstar) (k:=k)
    (by omega) (by omega) (by omega) qR
   rw[qy] at k0;exact qS (k0.symm.mono (_st q6 kG) (_st qi _ss))
  by_cases k4 : k+1<=M1.card
  . exact qf M1 Y2 qu qo k4 hY2c qk
  by_cases k8 : k+1<=M2.card
  . exact qf M2 Y1 qt qn k8 hY1c qg
  have kZ:M1.card=k:=(by omega);have z1:M2.card=k:=by omega
  have qF:(∀ x∈M1,∀ y∈Y1,H.Adj x y)\/(∀ x∈M2,∀ y∈Y2,H.Adj x y):=by
   by_contra qv;push Not at qv;rcases qv with ⟨⟨u1,kT,y1,qK,kF⟩,⟨u2,kR,y2,qQ,kE⟩⟩;have z2:Hᶜ.Adj u1 y1:=⟨fun h=>_dl hAB (qu kT) (h▸qn qK),kF⟩;have z0:Hᶜ.Adj u2 y2:=⟨fun h=>_dl hAB (qt kR) (h▸qo qQ),kE⟩
   have qZ:=_0i (G:=Hᶜ) (A1:=M1) (A2:=M2) (B1:=Y2) (B2:=Y1)
    (a:=1) (b:=k - 1) le_rfl (by omega) (by omega) qO hdisjY.symm
    (by omega) (by omega) (by omega) (by omega) qk qg kT qQ kR qK z2 z0
   have kp:1+(k - 1)=k:=(by omega);rw[kp] at qZ;exact qW (qZ.mono (_us qu qt) (_us qo qn))
  have qd:qj∉Y1:=fun h =>
   (_me (_me (hY12▸_mul Y2 h)).2).1 rfl
  have qb:qj∉Y2:=fun h =>
   (_me (_me (hY12▸_mur Y1 h)).2).1 rfl
  rcases qF with qV|qU
  .
   have qG:_0 Hᶜ M1 qj<=1:=by
    by_contra kB;exact qW ((_K hk (by omega) hY2c qb qk (by omega)).mono qu (_is q7 qo))
   have qh:2<=_0 H M1 qj:=by
    have ka:=_5 (G:=H) (S:=M1) (fun h=>_dl hAB (qu h) q7);omega
   exact qS ((_K hk (by omega) hY1c qd qV qh).mono qu (_is q7 qn))
  .
   have qG:_0 Hᶜ M2 qj<=1:=by
    by_contra kB;exact qW ((_K hk (by omega) hY1c qd qg (by omega)).mono qt (_is q7 qn))
   have qh:2<=_0 H M2 qj:=by
    have ka:=_5 (G:=H) (S:=M2) (fun h=>_dl hAB (qt h) q7);omega
   exact qS ((_K hk (by omega) hY2c qb qU qh).mono qt (_is q7 qo))
end Cycles
section RostaCycleRamsey
variable {V:Type*}
lemma _J.mono {G:_G V} {S S':_F V} {L:ℕ} {c:Fin L->V} (h:_J G S L c) (hS:S⊆S'):_J G S' L c :=
 ⟨h.1,h.2.1,fun i=>hS (h.2.2.1 i),h.2.2.2⟩
lemma _n.mono {G:_G V} {S S':_F V} {L:ℕ} (h:_n G S L) (hS:S⊆S'):_n G S' L :=
 let ⟨c,hc⟩:=h;⟨c,hc.mono hS⟩
lemma _J.rotate {G:_G V} {S:_F V} {L:ℕ} {c:Fin L->V} (h:_J G S L c) (s:ℕ) : _J G S L (fun i=>c ⟨(i.val+s)%L,_nl _ (by have:=h.1;omega)⟩):=by
 rcases h with ⟨e,r,z,o⟩;refine ⟨e,?_,fun i=>z _,?_⟩
 . intro i j g;have h1:(i.val+s)%L=(j.val+s)%L:=_cv (r g);have d:((i.val+s)%L+(L - s%L))%L=((j.val+s)%L+(L - s%L))%L:=by rw[h1]
   have h3:∀ m<L,((m+s)%L+(L - s%L))%L=m:=by
    intro m hm;rw[_mm];have hs:s=L*(s/L)+s%L:=(Nat.div_add_mod s L).symm;have f:s%L<L:=_nl s (by omega);have q:m+s+(L - s%L)=m+L*(s/L+1):=by rw[Nat.mul_add,Nat.mul_one];omega
    rw[q,Nat.add_mul_mod_self_left,_nm hm]
   exact _fx (by rw[<- h3 i.val i.isLt,<- h3 j.val j.isLt];exact d)
 . intro i;dsimp only
   have w:((i.val+1)%L+s)%L=((i.val+s)%L+1)%L:=by
    conv_lhs=>rw[_mm]
    conv_rhs=>rw[_mm]
    congr 1;omega
   have l:(⟨((i.val+1)%L+s)%L,_nl _ (by omega)⟩:Fin L) =
    ⟨((i.val+s)%L+1)%L,_nl _ (by omega)⟩:=_fx (by (try dsimp only);exact w)
   rw[l];exact o ⟨(i.val+s)%L,_nl _ (by omega)⟩
lemma _J.rev_fix0 {G:_G V} {S:_F V} {L:ℕ} {c:Fin L->V} (h:_J G S L c) : _J G S L (fun i=>if h0:i.val=0 then c ⟨0,by have:=h.1;omega⟩
 else c ⟨L - i.val,by have:=h.1;omega⟩):=by
 rcases h with ⟨hL,o,f,l⟩;refine ⟨hL,?_,?_,?_⟩
 . intro i j r;dsimp only at r
   by_cases hi : i.val=0<;>by_cases hj : j.val=0
   . exact _fx (by omega)
   . rw[_dp hi,_dn hj] at r
     have:=_cv (o r);dsimp only at this;omega
   . rw[_dn hi,_dp hj] at r
     have:=_cv (o r);dsimp only at this;omega
   . rw[_dn hi,_dn hj] at r
     have:=_cv (o r);dsimp only at this;exact _fx (by omega)
 . intro i;dsimp only;split_ifs<;>exact f _
 . intro i;dsimp only
   by_cases e : i.val=0
   . have q:(i.val+1)%L=1:=(by rw[e,_nm (by omega)]);rw[_dp e,_dn (by rw[q];omega)]
     have d:(⟨L - (i.val+1)%L,by omega⟩:Fin L)=⟨L - 1,by omega⟩ :=
      _fx (by (try dsimp only);rw[q])
     rw[d];have ha:=l ⟨L - 1,by omega⟩
     have g:(⟨(L - 1+1)%L,_nl _ (by omega)⟩:Fin L)=⟨0,by omega⟩ :=
      _fx (by (try dsimp only);rw[show L - 1+1=L by omega,_ms0])
     rw[g] at ha;exact ha.symm
   . rw[_dn e]
     by_cases q0 : i.val+1<L
     . have q:(i.val+1)%L=i.val+1:=_nm q0;rw[_dn (by rw[q];omega)];have ha:=l ⟨L - (i.val+1),by omega⟩
       have z:(⟨L - (i.val+1)%L,by omega⟩:Fin L)=⟨L - (i.val+1),by omega⟩ :=
        _fx (by (try dsimp only);rw[q])
       have w:(⟨(L - (i.val+1)+1)%L,_nl _ (by omega)⟩:Fin L) =
        ⟨L - i.val,by omega⟩ :=
        _fx (by (try dsimp only);rw[show L - (i.val+1)+1=L - i.val by omega,_nm (by omega)])
       rw[z];rw[w] at ha;exact ha.symm
     . have q:(i.val+1)%L=0:=(by rw[show i.val+1=L by omega,_ms0]);rw[_dp (by exact q)]
       have z:(⟨L - i.val,by omega⟩:Fin L)=⟨1,by omega⟩ :=
        _fx (by (try dsimp only);omega)
       rw[z];have ha:=l ⟨0,by omega⟩
       have w:(⟨(0+1)%L,_nl _ (by omega)⟩:Fin L)=⟨1,by omega⟩ :=
        _fx (by (try dsimp only);rw[_nm (by omega)])
       rw[w] at ha;exact ha.symm
lemma _05 {G:_G V} {S:_F V} {L:ℕ} (d:List V) (hL:3<=L) (e:d.length=L) (f:d.Nodup) (o:∀ x∈d,x∈S) (q:∀ i:ℕ,(hi:i+1<d.length)->G.Adj (d[i]'(by omega)) (d[i+1]'hi)) (z:G.Adj (d[d.length - 1]'(by omega)) (d[0]'(by omega))) : _n G S L:=by
 refine ⟨fun i=>d[i.val]'(by omega),hL,?_,?_,?_⟩
 . intro i j g;exact _fx ((List.Nodup.getElem_inj_iff f).mp g)
 . intro i;exact o _ (_lg _)
 . intro i;dsimp only
   by_cases hi : i.val+1<L
   . have l:(i.val+1)%L=i.val+1:=_nm hi;have h:d[(i.val+1)%L]'(by omega)=d[i.val+1]'(by omega):=(by congr 1);rw[h];exact q i.val (by omega)
   . have l:(i.val+1)%L=0:=(by rw[show i.val+1=L by omega,_ms0]);have w:d[i.val]'(by omega)=d[d.length - 1]'(by omega):=by congr 1;omega
     have r:d[(i.val+1)%L]'(by omega)=d[0]'(by omega):=(by congr 1);rw[w,r];exact z
lemma _04 {G:_G V} {S:_F V} {L:ℕ} {c:Fin L->V} (hc:_J G S L c) {u:V} (q6:u∈S) (f:∀ j:Fin L,c j≠u) {i:Fin L} (h1:G.Adj (c i) u) (h2:G.Adj u (c ⟨(i.val+1)%L,_nl _ (by have:=hc.1;omega)⟩)) :
 _n G S (L+1):=by
 have q3:=hc.rotate i.val;set d:Fin L->V:=fun j=>c ⟨(j.val+i.val)%L,_nl _ (by have:=hc.1;omega)⟩;have q5:d ⟨0,by have:=hc.1;omega⟩=c i:=by dsimp only[d];congr 1;exact _fx (by (try dsimp only);rw[_za,_nm i.isLt])
 have q7:d ⟨1,by have:=hc.1;omega⟩=c ⟨(i.val+1)%L,_nl _ (by have:=hc.1;omega)⟩:=by dsimp only[d];congr 1;exact _fx (by (try dsimp only);rw[Nat.add_comm])
 have w:∀ j:Fin L,d j≠u:=fun j=>f _;rcases q3 with ⟨hL,q0,z,o⟩
 let c':Fin (L+1)->V:=fun r =>
  if q2:r.val=0 then d ⟨0,by omega⟩
  else if q1:r.val=1 then u
  else d ⟨r.val - 1,by omega⟩
 refine ⟨c',by omega,?_,?_,?_⟩
 . intro a b g;dsimp only[c'] at g
   split_ifs at g<;>first |exact _fx (by omega)|exact _fe (w _ g.symm)|exact _fe (w _ g)|(have:=_cv (q0 g);dsimp only at this;exact _fx (by omega))
 . intro r;dsimp only[c'];split_ifs
   . exact z _
   . exact q6
   . exact z _
 . intro r;dsimp only[c']
   by_cases q2 : r.val=0
   . have q:(r.val+1)%(L+1)=1:=(by rw[q2,_nm (by omega)]);rw[_dp q2,_dn (by rw[q];omega),_dp (by exact q)];rw[q5];exact h1
   . rw[_dn q2]
     by_cases q1 : r.val=1
     . have q:(r.val+1)%(L+1)=2:=(by rw[q1,_nm (by omega)]);rw[_dp q1,_dn (by rw[q];omega),_dn (by rw[q];omega)]
       have l:(⟨(r.val+1)%(L+1) - 1,by omega⟩:Fin L)=⟨1,by omega⟩ :=
        _fx (by (try dsimp only);rw[q])
       rw[l,q7];exact h2
     . rw[_dn q1]
       by_cases q4 : r.val=L
       . have q:(r.val+1)%(L+1)=0:=(by rw[q4,_ms0]);rw[_dp (by exact q)];have ha:=o ⟨L - 1,by omega⟩;have h:(⟨r.val - 1,by omega⟩:Fin L)=⟨L - 1,by omega⟩:=_fx (by (try dsimp only);omega)
         have e:(⟨(L - 1+1)%L,_nl _ (by omega)⟩:Fin L)=⟨0,by omega⟩ :=
          _fx (by (try dsimp only);rw[show L - 1+1=L by omega,_ms0])
         rw[h];rw[e] at ha;exact ha
       . have q:(r.val+1)%(L+1)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega)];have ha:=o ⟨r.val - 1,by omega⟩
         have l:(⟨(r.val+1)%(L+1) - 1,by omega⟩:Fin L) =
          ⟨(r.val - 1+1)%L,_nl _ (by omega)⟩ :=
          _fx (by (try dsimp only);rw[q,show r.val - 1+1=r.val by omega,_nm (by omega)];omega)
         rw[l];exact ha
lemma _0g (G:_G V) {S:_F V} (hS:8<=S.card) : _n G S 4\/_n Gᶜ S 4:=by
 obtain ⟨S',z,q⟩:=_esc hS
 by_contra d;push Not at d
 have l:∀ H:_G V,¬ _n H S 4 ->
  ∑ v∈S',_0 H S' v*(_0 H S' v - 1)<=56:=by
  intro H q2
  have r:∀ u∈S',∀ w∈S'.erase u,(_2 H S' u∩_2 H S' w).card<=1:=by
   intro u hu w hw;rw[_me0] at hw
   by_contra q8;obtain ⟨v1,g,v2,f,e⟩:=_3 (by omega:2<=(_2 H S' u∩_2 H S' w).card);rw[_mn1,_1,_1] at g f
   have q4:([u,v1,w,v2]:List V).Nodup:=by
    simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];exact ⟨⟨H.ne_of_adj g.1.2,hw.1.symm,H.ne_of_adj f.1.2⟩,⟨H.ne_of_adj g.2.2.symm,e⟩,H.ne_of_adj f.2.2⟩
   have q0:_n H S 4:=_05 [u,v1,w,v2] (by omega) rfl q4
    (by
     intro x hx;simp only[_mc,_mn0,_of] at hx
     rcases hx with rfl|rfl|rfl|rfl
     . exact z hu
     . exact z g.1.1
     . exact z hw.2
     . exact z f.1.1)
    (by
     intro i hi;simp only[_l1,_l0] at hi
     have q7:i<3:=by omega
     interval_cases i
     . exact g.1.2
     . exact g.2.2.symm
     . exact f.2.2)
    (by exact f.1.2.symm)
   exact q2 q0
  have h:∑ v∈S',_0 H S' v*(_0 H S' v - 1) =
   ∑ u∈S',∑ w∈S'.erase u,(_2 H S' u∩_2 H S' w).card:=by
   have hL:∀ v∈S',_0 H S' v*(_0 H S' v - 1) =
    ∑ u∈S',∑ w∈S'.erase u,if H.Adj v u/\H.Adj v w then 1 else 0:=by
    intro v _
    have h1:∀ u∈S',(∑ w∈S'.erase u,if H.Adj v u/\H.Adj v w then 1 else 0) =
     if H.Adj v u then _0 H S' v - 1 else 0:=by
     intro u hu
     by_cases q1 : H.Adj v u
     . simp only[q1,_ta,↓reduceIte];have o:(_2 H S' v).erase u=(S'.erase u).filter (fun w=>H.Adj v w):=by ext w;simp only[_me0,_1,_mf0];tauto
       rw[<- _cfl,<- o,_ce (_1.mpr ⟨hu,q1⟩)];rfl
     . simp[q1]
    rw[_sc2 rfl h1,<- Finset.sum_filter,_sc,_sm];rfl
   rw[_sc2 rfl hL,sum_comm];refine _sc2 rfl fun u _=>?_;rw[sum_comm];refine _sc2 rfl fun w _=>?_;have o:_2 H S' u∩_2 H S' w=S'.filter (fun v=>H.Adj v u/\H.Adj v w):=by ext v;simp only[_mn1,_1,_mf0,adj_comm];tauto
   rw[o,_cfl]
  rw[h]
  calc ∑ u∈S',∑ w∈S'.erase u,(_2 H S' u∩_2 H S' w).card
     <=∑ u∈S',∑ _w∈S'.erase u,1:=_sls fun u hu =>
          _sls fun w hw=>r u hu w hw
    _ =∑ u∈S',(S'.erase u).card:=by simp
    _ =∑ _u∈S',7:=_sc2 rfl fun u hu=>by rw[_ce hu,q]
    _ =56:=by rw[_sc,_sm,q]
 have hR:=l G d.1;have hB:=l Gᶜ d.2
 have q5:144<=∑ v∈S',(_0 G S' v*(_0 G S' v - 1)+_0 Gᶜ S' v*(_0 Gᶜ S' v - 1)):=by
  calc 144=∑ _v∈S',18:=by rw[_sc,_sm,q]
    _ <=∑ v∈S',(_0 G S' v*(_0 G S' v - 1)+_0 Gᶜ S' v*(_0 Gᶜ S' v - 1)):=by
      refine _sls fun v hv=>?_;have q3:_0 G S' v+_0 Gᶜ S' v=7:=by have:=_C (G:=G) hv;omega
      set a:=_0 G S' v;set b:=_0 Gᶜ S' v;have hb:b=7 - a:=(by omega);have q6:a<=7:=(by omega);rw[hb];interval_cases a<;>decide
 rw[_sad] at q5;omega
lemma _0p {G:_G V} {Q U:_F V} (qD:Disjoint Q U) (kp:3<=Q.card) (qW:∀ x∈Q,∀ y∈Q,x≠y->G.Adj x y) (qf:∀ u∈U,∀ x∈Q,∀ y∈Q,x≠y->G.Adj u x\/G.Adj u y) (qR:U.card<=Q.card - 2) : _n G (Q∪U) (Q.card+U.card):=by
 set L:=Q.card;let q:Fin L ≃ Q:=(Fintype.equivFinOfCardEq (by simp[L])).symm
 have qi:∃ f:V->Fin L,Set.InjOn f U /\
  ∀ u∈U,G.Adj u (q (f u)).1/\G.Adj u (q ⟨((f u).val+1)%L,_nl _ (by omega)⟩).1:=by
  induction U using Finset.induction_on with
  |empty=>exact ⟨fun _=>⟨0,by omega⟩,by simp,by simp⟩
  |@insert u U' hu ih =>
   have hQU':Disjoint Q U':=qD.mono_right (Finset.subset_insert u U')
   have qA:∀ w∈U',∀ x∈Q,∀ y∈Q,x≠y->G.Adj w x\/G.Adj w y :=
    fun w hw=>qf w (_mio hw)
   have qO:U'.card<=L - 2:=by rw[_cin hu] at qR;omega
   obtain ⟨f,d,o⟩:=ih hQU' qA qO;let q1:_F (Fin L):=U'.image f
   have qT:q1.card<=L - 3:=by
    have h1:q1.card<=U'.card:=_cil2;rw[_cin hu] at qR;omega
   let qu:_F (Fin L):=univ.filter (fun i:Fin L => ¬ (G.Adj u (q i).1/\G.Adj u (q ⟨(i.val+1)%L,_nl _ (by omega)⟩).1))
   have qG:qu.card<=2:=by
    by_cases q3 : ∃ j0:Fin L,¬ G.Adj u (q j0).1
    . rcases q3 with ⟨j0,qX⟩;let qo:Fin L:=⟨(j0.val+L - 1)%L,_nl _ (by omega)⟩
      have ka:qu⊆{j0,qo}:=by
       intro i hi;rw[_mf0] at hi;simp only[_mi0,_ms3]
       by_cases kc : i=j0
       . exact Or.inl kc
       . right
         have qs:G.Adj u (q i).1:=by
          rcases qf u (_mis u U') (q i).1 (q i).2 (q j0).1 (q j0).2
           (fun qa=>kc (q.injective (_sx qa))) with h1|h2
          . exact h1
          . exact _fe (qX h2)
         have q8:¬ G.Adj u (q ⟨(i.val+1)%L,_nl _ (by omega)⟩).1 :=
          fun h2=>hi.2 ⟨qs,h2⟩
         have qb:(⟨(i.val+1)%L,_nl _ (by omega)⟩:Fin L)=j0:=by
          by_contra hne
          rcases qf u (_mis u U')
           (q ⟨(i.val+1)%L,_nl _ (by omega)⟩).1 (q _).2 (q j0).1 (q j0).2
           (fun qa=>hne (q.injective (_sx qa))) with h1|h2
          . exact q8 h1
          . exact qX h2
         have q0:(i.val+1)%L=j0.val:=_cv qb
         exact _fx (by
          dsimp only[qo]
          by_cases h0 : j0.val=0
          . have kj:i.val=L - 1:=by
             by_cases qB : i.val+1<L
             . rw[_nm qB] at q0;omega
             . omega
            rw[h0,_za,_nm (by omega)];exact kj
          . have qB:i.val+1<L:=by
             by_contra kq;rw[show i.val+1=L by omega,_ms0] at q0;omega
            rw[_nm qB] at q0;have qS:j0.val+L - 1=(j0.val - 1)+L:=by omega
            rw[qS,_am,_nm (by omega)];omega)
      exact _lt0 (_clc ka) (Finset.card_le_two)
    . push Not at q3;have qp:qu=∅:=Finset.filter_eq_empty_iff.mpr fun i _=>not_not.mpr ⟨q3 i,q3 _⟩;rw[qp];simp
   have kn:(univ \ (q1∪qu)).Nonempty:=by
    apply _cp;have hs:=_csd (_su (q1∪qu));have hu':(q1∪qu).card<=q1.card+qu.card:=Finset.card_union_le _ _;simp only[_ccu,_fcf] at hs;omega
   obtain ⟨i0,k6⟩:=kn;rw[_ms2,_mu0] at k6;have r:i0∉q1:=fun h=>k6.2 (Or.inl h)
   have qd:G.Adj u (q i0).1/\G.Adj u (q ⟨(i0.val+1)%L,_nl _ (by omega)⟩).1:=by
    by_contra k5;exact k6.2 (Or.inr (_mfr ⟨_mv i0,k5⟩))
   refine ⟨Function.update f u i0,?_,?_⟩
   . intro a ha b hb qE;rw[Finset.mem_coe,_mi0] at ha hb;rcases ha with kg|ha'<;>rcases hb with ke|hb'
     . rw[kg,ke]
     . have hne:b≠u:=fun h=>hu (h▸hb');rw[kg,Function.update_self,Function.update_of_ne hne] at qE;exact _fe (r (Finset.mem_image.mpr ⟨b,hb',qE.symm⟩))
     . have hne:a≠u:=fun h=>hu (h▸ha');rw[ke,Function.update_self,Function.update_of_ne hne] at qE;exact _fe (r (Finset.mem_image.mpr ⟨a,ha',qE⟩))
     . have k2:a≠u:=fun h=>hu (h▸ha');have k4:b≠u:=fun h=>hu (h▸hb');rw[Function.update_of_ne k2,Function.update_of_ne k4] at qE;exact d ha' hb' qE
   . intro w hw;rcases _mi hw with k9|hw'
     . rw[k9,Function.update_self];exact qd
     . have hne:w≠u:=fun h=>hu (h▸hw');rw[Function.update_of_ne hne];exact o w hw'
 obtain ⟨f,d,o⟩:=qi
 let z (i:Fin L):List V :=
  if h:∃ u∈U,f u=i then [(q i).1,h.choose] else [(q i).1]
 have g:∀ i:Fin L,
  (z i).Nodup /\
  (∀ x∈z i,x∈Q∪U) /\
  (∀ x∈z i,x=(q i).1\/(x∈U/\f x=i)) /\
  (z i).length=1+(U.filter (fun u=>f u=i)).card /\
  (∃ qe:0<(z i).length,(z i)[0]'qe=(q i).1 /\ (∀ j:ℕ,(hj:j+1<(z i).length)->G.Adj ((z i)[j]'(by omega)) ((z i)[j+1]'hj)) /\
   G.Adj ((z i)[(z i).length - 1]'(by omega)) (q ⟨(i.val+1)%L,_nl _ (by omega)⟩).1):=by
  intro i;dsimp only[z]
  split_ifs with h
  . have q6:h.choose∈U/\f h.choose=i:=h.choose_spec;have q5:h.choose∈U:=q6.1;have qI:f h.choose=i:=q6.2;have hne:(q i).1≠h.choose:=fun qa=>_dl qD (q i).2 (qa▸q5)
    have qg:U.filter (fun w=>f w=i)={h.choose}:=by
     ext w;simp only[_mf0,_ms3];exact ⟨fun ⟨hwU,k3⟩=>d hwU q5 (k3.trans qI.symm),fun k9=>k9▸⟨q5,qI⟩⟩
    refine ⟨by simp[hne],?_,?_,by rw[qg,Finset.card_singleton];rfl,⟨by simp,rfl,?_,?_⟩⟩
    . intro x hx;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl
      . exact _mul _ (q i).2
      . exact _mur _ q5
    . intro x hx;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl
      . exact Or.inl rfl
      . exact Or.inr ⟨q5,qI⟩
    . intro j hj;simp only[_l1,_l0] at hj;have qX:j=0:=(by omega);subst qX;exact (qI▸(o h.choose q5).1).symm
    . simp only[_l1,_l0,Nat.reduceAdd,_gs,_gz]
      have qh:(⟨(i.val+1)%L,_nl _ (by omega)⟩:Fin L) =
       ⟨((f h.choose).val+1)%L,_nl _ (by omega)⟩ :=
       _fx (by dsimp only;rw[qI])
      rw[qh];exact (o h.choose q5).2
  . have qg:U.filter (fun w=>f w=i)=∅ :=
     Finset.filter_eq_empty_iff.mpr fun w hw k3=>h ⟨w,hw,k3⟩
    refine ⟨by simp,?_,?_,by rw[qg];simp,⟨by simp,rfl,by intro j hj;simp at hj,?_⟩⟩
    . intro x hx;simp only[_mc,_mn0,_of] at hx;exact hx▸_mul _ (q i).2
    . intro x hx;simp only[_mc,_mn0,_of] at hx;exact Or.inl hx
    . apply qW _ (q i).2 _ (q _).2;intro qa;have q0:=_cv (q.injective (_sx qa));dsimp only at q0
      by_cases hi : i.val+1<L
      . rw[_nm hi] at q0;omega
      . rw[show i.val+1=L by omega,_ms0] at q0;omega
 have qt:∀ k ≤ L,∃ cs:List V,
  cs.Nodup /\
  (∀ x∈cs,x∈Q∪U) /\
  (∀ x∈cs,(∃ j:Fin L,j.val<k/\x=(q j).1)\/(x∈U/\(f x).val<k)) /\
  cs.length=k+(U.filter (fun u=>(f u).val<k)).card /\
  (∀ i:ℕ,(hi:i+1<cs.length)->G.Adj (cs[i]'(by omega)) (cs[i+1]'hi)) /\
  (1<=k->∃ qe:0<cs.length,cs[0]'qe=(q ⟨0,by omega⟩).1 /\
   G.Adj (cs[cs.length - 1]'(by omega)) (q ⟨k%L,_nl _ (by omega)⟩).1):=by
  intro k hk
  induction k with
  |zero =>
   exact ⟨[],_nd0,by simp,by simp,by simp,by intro i hi;simp at hi,by intro h;omega⟩
  |succ k ih =>
   obtain ⟨cs,qZ,qy,qU,q2,k8,qj⟩:=ih (by omega);let i:Fin L:=⟨k,by omega⟩;obtain ⟨qJ,qv,e,qq,qC,q4,qM,qm⟩:=g i;refine ⟨cs++z i,?_,?_,?_,?_,?_,?_⟩
   . rw[List.nodup_append];refine ⟨qZ,qJ,fun x k7 y kf kl=>?_⟩;subst kl;rcases qU x k7 with ⟨j,km,rfl⟩|⟨qL,kb⟩
     . rcases e (q j).1 kf with qa|⟨ki,_⟩
       . have:=_cv (q.injective (_sx qa));dsimp only[i] at this;omega
       . exact _dl qD (q j).2 ki
     . rcases e x kf with rfl|⟨_,qx⟩
       . exact _dl qD (q i).2 qL
       . have:=_cv qx;dsimp only[i] at this;omega
   . intro x hx;rcases _la hx with h1|h2
     . exact qy x h1
     . exact qv x h2
   . intro x hx;rcases _la hx with h1|h2
     . rcases qU x h1 with ⟨j,km,kk⟩|⟨qL,kb⟩
       . exact Or.inl ⟨j,by omega,kk⟩
       . exact Or.inr ⟨qL,by omega⟩
     . rcases e x h2 with ko|⟨qL,qx⟩
       . exact Or.inl ⟨i,by dsimp only[i];omega,ko⟩
       . exact Or.inr ⟨qL,by rw[qx];dsimp only[i];omega⟩
   . rw[_la0,q2,qq]
     have qr:U.filter (fun u=>(f u).val<k+1) =
      U.filter (fun u=>(f u).val<k)∪U.filter (fun u=>f u=i):=by
      ext u;simp only[_mf0,_mu0];constructor
      . rintro ⟨q5,qB⟩
        by_cases hlt' : (f u).val<k
        . exact Or.inl ⟨q5,hlt'⟩
        . exact Or.inr ⟨q5,_fx (by dsimp only[i];omega)⟩
      . rintro (⟨q5,qB⟩|⟨q5,qa⟩)
        . exact ⟨q5,by omega⟩
        . exact ⟨q5,by rw[qa];dsimp only[i];omega⟩
     have qQ:Disjoint (U.filter (fun u=>(f u).val<k)) (U.filter (fun u=>f u=i)) :=
      _dlr fun u h1 h2=>by
       rw[_mf0] at h1 h2;rw[h2.2] at h1;dsimp only[i] at h1;omega
     rw[qr,_cud qQ];omega
   . intro q9 k1;rw[_la0] at k1
     by_cases h1 : q9+1<cs.length
     . rw[List.getElem_append_left (by omega),List.getElem_append_left h1];exact k8 q9 h1
     . by_cases h2 : q9<cs.length
       . have qY:q9=cs.length - 1:=by omega
         have qN:1<=k:=by
          by_contra kd;have hk':k=0:=(by omega);subst hk'
          have qz:U.filter (fun u=>(f u).val<0)=∅ :=
           Finset.filter_eq_empty_iff.mpr fun _ _ h=>Nat.not_lt_zero _ h
          rw[qz] at q2;simp only[Finset.card_empty,add_zero] at q2;omega
         obtain ⟨_,_,l⟩:=qj qN;rw[List.getElem_append_left h2,List.getElem_append_right (by omega)];have kh:q9+1 - cs.length=0:=(by omega);have qV:cs[q9]'(by omega)=cs[cs.length - 1]'(by omega):=(by congr 1);have qF:(z i)[q9+1 - cs.length]'(by omega)=(z i)[0]'qC:=(by congr 1);rw[qV,qF,q4];have k0:k%L=k:=_nm (by omega);have qh:(⟨k%L,_nl _ (by omega)⟩:Fin L)=i:=_fx (by dsimp only[i];exact k0);rw[qh] at l;exact l
       . rw[List.getElem_append_right (by omega),List.getElem_append_right (by omega)];have qa:q9+1 - cs.length=(q9 - cs.length)+1:=(by omega);have qw:(z i)[q9+1 - cs.length]'(by omega)=(z i)[(q9 - cs.length)+1]'(by omega):=(by congr 1);rw[qw];exact qM (q9 - cs.length) (by omega)
   . intro _;refine ⟨by rw[_la0];omega,?_,?_⟩
     . by_cases kd : k=0
       . subst kd;have ql:cs=[]:=List.eq_nil_of_length_eq_zero (by simpa using q2);subst ql;simpa using q4
       . obtain ⟨qk,qc,_⟩:=qj (by omega);rw[List.getElem_append_left qk];exact qc
     . have qK:(cs++z i).length=cs.length+(z i).length:=_la0;rw[List.getElem_append_right (by omega)]
       have qw:(z i)[(cs++z i).length - 1 - cs.length]'(by omega) =
        (z i)[(z i).length - 1]'(by omega):=by congr 1;omega
       rw[qw];exact qm
 obtain ⟨cs,qZ,qy,_,q2,k8,qj⟩:=qt L le_rfl
 have q7:U.filter (fun u=>(f u).val<L)=U :=
  Finset.filter_true_of_mem fun u _=>(f u).isLt
 rw[q7] at q2;obtain ⟨qe,qP,qn⟩:=qj (by omega)
 have qH:G.Adj (cs[cs.length - 1]'(by omega)) (cs[0]'qe):=by
  rw[qP]
  have qh:(⟨L%L,_nl _ (by omega)⟩:Fin L)=⟨0,by omega⟩ :=
   _fx (by (try dsimp only);exact _ms0 L)
  rw[qh] at qn;exact qn
 exact _05 cs (by omega) q2 qZ qy k8 qH
lemma _0t {k:ℕ} (hk:2<=k) {T:_F (Fin (2*k - 1))} (r:∀ i∈T,(⟨(i.val+1)%(2*k - 1),_nl _ (by omega)⟩:Fin (2*k - 1))∉T) : T.card<=k - 1:=by
 let z:Fin (2*k - 1)->Fin (2*k - 1) :=
  fun i=>⟨(i.val+1)%(2*k - 1),_nl _ (by omega)⟩
 have q:Injective z:=by
  intro a b o;have d:(a.val+1)%(2*k - 1)=(b.val+1)%(2*k - 1):=_cv o
  by_cases ha : a.val+1<2*k - 1<;>by_cases f : b.val+1<2*k - 1
  . rw[_nm ha,_nm f] at d;exact _fx (by omega)
  . rw[_nm ha,show b.val+1=2*k - 1 by omega,_ms0] at d;omega
  . rw[_nm f,show a.val+1=2*k - 1 by omega,_ms0] at d;omega
  . exact _fx (by omega)
 have w:Disjoint T (T.image z) :=
  Finset.disjoint_right.mpr fun x g h=>by
   rw[_mg0] at g;rcases g with ⟨i,e,rfl⟩;exact r i e h
 have l:(T∪T.image z).card<=2*k - 1:=by
  calc (T∪T.image z).card<=(univ:_F (Fin (2*k - 1))).card :=
        _clc (_su _)
    _ =2*k - 1:=by simp
 rw[_cud w,_cii _ q] at l;omega
lemma _0o {m:ℕ} (hm:2<=m) {T:_F (Fin (2*m))} (l:∀ i∈T,(⟨(i.val+1)%(2*m),_nl _ (by omega)⟩:Fin (2*m))∉T) (q4:m<=T.card) : (∀ i:Fin (2*m),i∈T↔i.val%2=0)\/(∀ i:Fin (2*m),i∈T↔i.val%2=1):=by
 let z:Fin (2*m)->Fin (2*m) :=
  fun i=>⟨(i.val+1)%(2*m),_nl _ (by omega)⟩
 have q:Injective z:=by
  intro a b q5;have h1:(a.val+1)%(2*m)=(b.val+1)%(2*m):=_cv q5
  by_cases ha : a.val+1<2*m<;>by_cases hb : b.val+1<2*m
  . rw[_nm ha,_nm hb] at h1;exact _fx (by omega)
  . rw[_nm ha,show b.val+1=2*m by omega,_ms0] at h1;omega
  . rw[_nm hb,show a.val+1=2*m by omega,_ms0] at h1;omega
  . exact _fx (by omega)
 have f:Disjoint T (T.image z) :=
  Finset.disjoint_right.mpr fun x hx q6=>by
   rw[_mg0] at hx;rcases hx with ⟨i,hi,rfl⟩;exact l i hi q6
 have e:T∪T.image z=univ:=by
  apply _eqc (_su _);rw[_cud f,_cii _ q];simp only[_ccu,_fcf];omega
 have q3:∀ i:Fin (2*m),(z i∈T)↔(i∉T):=by
  intro i;constructor
  . intro g hi;exact l i hi g
  . intro q2;have q1:z i∈T∪T.image z:=by rw[e];exact _mv _
    rcases _mu q1 with h1|h2
    . exact h1
    . rw[_mg0] at h2;rcases h2 with ⟨j,hj,q0⟩;exact _fe (q2 (q q0▸hj))
 have r:∀ j:ℕ,(hj:j<2*m) ->
  ((⟨j,hj⟩:Fin (2*m))∈T ↔
   (if j%2=0 then (⟨0,by omega⟩:Fin (2*m))∈T else (⟨0,by omega⟩:Fin (2*m))∉T)):=by
  intro j
  induction j with
  |zero=>intro _;simp
  |succ j ih =>
   intro hj;have o:=ih (by omega)
   have w:z ⟨j,by omega⟩=⟨j+1,hj⟩ :=
    _fx (by dsimp only[z];exact _nm hj)
   have d:=q3 ⟨j,by omega⟩;rw[w] at d;rw[d,o]
   by_cases he : j%2=0
   . have h1:(j+1)%2≠0:=(by omega);simp[he,h1]
   . have h1:(j+1)%2=0:=(by omega);simp[he,h1]
 by_cases h0 : (⟨0,by omega⟩:Fin (2*m))∈T
 . left;intro i;have h1:=r i.val i.isLt;simp only[Fin.eta,h0,not_true_eq_false] at h1;rw[h1];split_ifs with h<;>simp[h]
 . right;intro i;have h1:=r i.val i.isLt;simp only[Fin.eta,h0,_nf] at h1;rw[h1];split_ifs with h
   . exact ⟨_fe,fun h2=>by omega⟩
   . exact ⟨fun _=>by omega,fun _=>trivial⟩
lemma _01 {G:_G V} {A1 A2 B1 B2:_F V} {a b:ℕ} (ha:1<=a) (hb:1<=b) (qF:2<=a+b) (qp:Disjoint A1 A2) (qs:Disjoint A1 B1) (qr:Disjoint A1 B2) (qt:Disjoint A2 B1) (qq:Disjoint A2 B2) (qm:Disjoint B1 B2) (qu:a<=A1.card) (qB:a<=B1.card) (qD:b<=A2.card) (qA:b<=B2.card) (qo:∀ x∈A1,∀ y∈B1,G.Adj x y) (qn:∀ x∈A2,∀ y∈B2,G.Adj x y) {u1 v1 u2 v2:V} (qv:u1∈A1) (qx:v1∈B1) (qy:u2∈A2) (qz:v2∈B2) (ql:G.Adj u1 u2) (qk:G.Adj v1 v2) : _n G (A1∪A2∪B1∪B2) (2*(a+b)):=by
 have q8:∀ {S:_F V} {m:ℕ} {z:V},(hm:1<=m)->m<=S.card->z∈S ->
  ∃ f:Fin m->V,Injective f/\(∀ i,f i∈S)/\f ⟨0,by omega⟩=z:=by
  intro S m z hm hS hz;obtain ⟨T,q1,qf⟩:=_esc (by rw[_ce hz];omega:m - 1<=(S.erase z).card);let e:Fin (m - 1) ≃ T:=_fi qf;refine ⟨fun i=>if h0:i.val=0 then z else (e ⟨i.val - 1,by omega⟩).1,?_,?_,by simp⟩
  . intro i j g;dsimp only at g
    by_cases hi : i.val=0<;>by_cases hj : j.val=0
    . exact _fx (by omega)
    . rw[_dp hi,_dn hj] at g;exact _fe ((_me (q1 (e _).2)).1 g.symm)
    . rw[_dn hi,_dp hj] at g;exact _fe ((_me (q1 (e _).2)).1 g)
    . rw[_dn hi,_dn hj] at g
      have:=_cv (e.injective (_sx g));dsimp only at this;exact _fx (by omega)
  . intro i;dsimp only;split_ifs
    . exact hz
    . exact (_me (q1 (e _).2)).2
 obtain ⟨x1,qh,q,qi⟩:=q8 ha qu qv;obtain ⟨qE,q9,q6,qd⟩:=q8 ha qB qx;let y1:Fin a->V:=fun i=>qE ⟨a - 1 - i.val,by omega⟩
 have qc:Injective y1:=fun i j g=>by
  have:=_cv (q9 g);dsimp only at this;exact _fx (by omega)
 have l:∀ i,y1 i∈B1:=fun i=>q6 _;have d:y1 ⟨a - 1,by omega⟩=v1:=by dsimp only[y1];convert qd using 2;exact _fx (by (try dsimp only);omega)
 obtain ⟨y2,qg,w,qj⟩:=q8 hb qA qz;obtain ⟨qC,q5,q7,qb⟩:=q8 hb qD qy;let x2:Fin b->V:=fun i=>qC ⟨b - 1 - i.val,by omega⟩
 have qa:Injective x2:=fun i j g=>by
  have:=_cv (q5 g);dsimp only at this;exact _fx (by omega)
 have o:∀ i,x2 i∈A2:=fun i=>q7 _;have q3:x2 ⟨b - 1,by omega⟩=u2:=by dsimp only[x2];convert qb using 2;exact _fx (by (try dsimp only);omega)
 let c:Fin (2*(a+b))->V:=fun r =>
  if h1:r.val<2*a then
   if r.val%2=0 then x1 ⟨r.val/2,by omega⟩ else y1 ⟨r.val/2,by omega⟩
  else
   if (r.val - 2*a)%2=0 then y2 ⟨(r.val - 2*a)/2,by omega⟩
   else x2 ⟨(r.val - 2*a)/2,by omega⟩
 refine ⟨c,by omega,?_,?_,?_⟩
 . intro i j g;dsimp only[c] at g
   split_ifs at g
   . have:=_cv (qh g);dsimp only at this;exact _fx (by omega)
   . exact _fe (_dl qs (q _) (g▸l _))
   . exact _fe (_dl qr (q _) (g▸w _))
   . exact _fe (_dl qp (q _) (g▸o _))
   . exact _fe (_dl qs (q _) (g.symm▸l _))
   . have:=_cv (qc g);dsimp only at this;exact _fx (by omega)
   . exact _fe (_dl qm (l _) (g▸w _))
   . exact _fe (_dl qt (o _) (g.symm▸l _))
   . exact _fe (_dl qr (q _) (g.symm▸w _))
   . exact _fe (_dl qm (l _) (g.symm▸w _))
   . have:=_cv (qg g);dsimp only at this;exact _fx (by omega)
   . exact _fe (_dl qq (o _) (g.symm▸w _))
   . exact _fe (_dl qp (q _) (g.symm▸o _))
   . exact _fe (_dl qt (o _) (g▸l _))
   . exact _fe (_dl qq (o _) (g▸w _))
   . have:=_cv (qa g);dsimp only at this;exact _fx (by omega)
 . intro r;dsimp only[c];split_ifs
   . exact _mul _ (_mul _ (_mul _ (q _)))
   . exact _mul _ (_mur _ (l _))
   . exact _mur _ (w _)
   . exact _mul _ (_mul _ (_mur _ (o _)))
 . intro r;dsimp only[c]
   by_cases qw : r.val+1<2*a
   . have h:(r.val+1)%(2*(a+b))=r.val+1:=_nm (by omega);rw[_dp (by omega),_dp (by rw[h];exact qw)]
     by_cases he : r.val%2=0
     . rw[_ip he,_in (by rw[h];omega)];exact qo _ (q _) _ (l _)
     . rw[_in he,_ip (by rw[h];omega)];exact (qo _ (q _) _ (l _)).symm
   . by_cases qe : r.val+1=2*a
     . have h:(r.val+1)%(2*(a+b))=2*a:=(by rw[qe,_nm (by omega)]);rw[_dp (by omega),_dn (by rw[h];omega),_in (by omega),_ip (by rw[h];simp)];have q0:(⟨r.val/2,by omega⟩:Fin a)=⟨a - 1,by omega⟩:=_fx (by (try dsimp only);omega)
       have q2:(⟨((r.val+1)%(2*(a+b)) - 2*a)/2,by omega⟩:Fin b)=⟨0,by omega⟩ :=
        _fx (by (try dsimp only);rw[h];simp)
       rw[q0,q2,d,qj];exact qk
     . by_cases q4 : r.val+1<2*(a+b)
       . have h:(r.val+1)%(2*(a+b))=r.val+1:=_nm q4;rw[_dn (by omega),_dn (by rw[h];omega)]
         by_cases he : (r.val - 2*a)%2=0
         . rw[_ip he,_in (by rw[h];omega)];exact (qn _ (o _) _ (w _)).symm
         . rw[_in he,_ip (by rw[h];omega)];exact qn _ (o _) _ (w _)
       . have h:(r.val+1)%(2*(a+b))=0:=by
          rw[show r.val+1=2*(a+b) by omega,_ms0]
         rw[_dn (by omega),_dp (by rw[h];omega),_in (by omega),_ip (by rw[h])]
         have q0:(⟨(r.val - 2*a)/2,by omega⟩:Fin b)=⟨b - 1,by omega⟩ :=
          _fx (by (try dsimp only);omega)
         have q2:(⟨(r.val+1)%(2*(a+b))/2,by omega⟩:Fin a)=⟨0,by omega⟩ :=
          _fx (by (try dsimp only);rw[h])
         rw[q0,q2,q3,qi];exact ql.symm
lemma _0h {H:_G V} {S:_F V} {k:ℕ} (hk:3<=k) {c:Fin (2*k - 2)->V} (hc:_J H S (2*k - 2) c) {w1:V} (q6:w1∈S) (z:∀ r:Fin (2*k - 2),c r≠w1) (g:∀ r:Fin (2*k - 2),r.val%2=0->H.Adj w1 (c r)) {j:ℕ} (q9:1<=j) (q3:2*j+1<2*k - 2) : ∃ ps:List V,ps.length=2*k - 1/\ps.Nodup/\(∀ x∈ps,x∈S) /\ (∀ x∈ps,x=w1\/∃ r:Fin (2*k - 2),x=c r) /\ (∀ r:ℕ,(hr:r+1<ps.length)->H.Adj (ps[r]'(by omega)) (ps[r+1]'hr)) /\ (∃ hpos:0<ps.length,ps[0]'hpos=c ⟨1,by omega⟩ /\ ps[ps.length - 1]'(by omega)=c ⟨2*j+1,q3⟩):=by
 let o:List V:=(List.finRange (2*j)).map (fun r=>c ⟨r.val+1,by omega⟩);let q2:List V:=(List.finRange (2*k - 2 - 2*j)).map (fun r=>c ⟨(2*k - 2 - r.val)%(2*k - 2),_nl _ (by omega)⟩);let ps:=o++[w1]++q2;have q7:ps.length=2*k - 1:=by simp[ps,o,q2];omega
 have q:∀ r:ℕ,(hr:r<2*k - 1) ->
  ps[r]'(by omega) =
   if h1:r<2*j then c ⟨r+1,by omega⟩
   else if h2:r=2*j then w1
   else c ⟨(2*k - 2 - (r - 2*j - 1))%(2*k - 2),_nl _ (by omega)⟩:=by
  intro r hr;dsimp only[ps]
  by_cases h1 : r<2*j
  . rw[_dp h1,List.getElem_append_left (by simp[o];omega),List.getElem_append_left (by simp[o];omega)];simp[o]
  . rw[_dn h1]
    by_cases h2 : r=2*j
    . rw[_dp h2,List.getElem_append_left (by simp[o];omega),List.getElem_append_right (by simp[o];omega)];simp[o,h2]
    . rw[_dn h2,List.getElem_append_right (by simp[o];omega)];simp only[o,q2,_la0,List.length_map,List.length_finRange,_l1,_l0,_gm,List.getElem_finRange];congr 1
 refine ⟨ps,q7,?_,?_,?_,?_,⟨by omega,?_,?_⟩⟩
 . rw[List.nodup_iff_injective_getElem];intro a b q8;have ha':=q a.val (by omega);have hb':=q b.val (by omega);have e:ps[a.val]'(by omega)=ps[b.val]'(by omega):=q8;rw[ha',hb'] at e;have q0:a.val<2*k - 1:=by have:=a.isLt;omega
   have q1:b.val<2*k - 1:=by have:=b.isLt;omega
   have d:∀ x:ℕ,2*j<x->x<2*k - 1 ->
    (2*k - 2 - (x - 2*j - 1))%(2*k - 2) =
    if x=2*j+1 then 0 else 2*k - 2 - (x - 2*j - 1):=by
    intro x h1 h2;split_ifs with hx
    . rw[show x - 2*j - 1=0 by omega,_sz,_ms0]
    . exact _nm (by omega)
   split_ifs at e
   . exact _fx (by have:=_cv (hc.2.1 e);dsimp only at this;omega)
   . exact _fe (z _ e)
   . have w:=_cv (hc.2.1 e);dsimp only at w;rw[d b.val (by omega) q1] at w;split_ifs at w;exact _fx (by omega)
   . exact _fe (z _ e.symm)
   . exact _fx (by omega)
   . exact _fe (z _ e.symm)
   . have w:=_cv (hc.2.1 e);dsimp only at w;rw[d a.val (by omega) q0] at w;split_ifs at w;exact _fx (by omega)
   . exact _fe (z _ e)
   . have w:=_cv (hc.2.1 e);dsimp only at w;rw[d a.val (by omega) q0,d b.val (by omega) q1] at w
     split_ifs at w<;>exact _fx (by omega)
 . intro x hx;rw[List.mem_iff_getElem] at hx;rcases hx with ⟨r,hr,rfl⟩;rw[q r (by omega)];split_ifs
   . exact hc.2.2.1 _
   . exact q6
   . exact hc.2.2.1 _
 . intro x hx;rw[List.mem_iff_getElem] at hx;rcases hx with ⟨r,hr,rfl⟩;rw[q r (by omega)];split_ifs
   . exact Or.inr ⟨_,rfl⟩
   . exact Or.inl rfl
   . exact Or.inr ⟨_,rfl⟩
 . intro r hr;rw[q r (by omega),q (r+1) (by omega)]
   by_cases h1 : r+1<2*j
   . rw[_dp (by omega),_dp h1];have ha:=hc.2.2.2 ⟨r+1,by omega⟩
     have f:(⟨(r+1+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
      ⟨r+1+1,by omega⟩:=_fx (by (try dsimp only);exact _nm (by omega))
     rw[f] at ha;exact ha
   . by_cases h2 : r+1=2*j
     . rw[_dp (by omega),_dn (by omega),_dp h2];have f:(⟨r+1,by omega⟩:Fin (2*k - 2))=⟨2*j,by omega⟩:=_fx (by (try dsimp only);omega);rw[f];exact (g ⟨2*j,by omega⟩ (by dsimp only;omega)).symm
     . by_cases h3 : r=2*j
       . rw[_dn (by omega),_dp h3,_dn (by omega),_dn (by omega)]
         have f:(⟨(2*k - 2 - (r+1 - 2*j - 1))%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
          ⟨0,by omega⟩:=_fx (by (try dsimp only);rw[show r+1 - 2*j - 1=0 by omega,_sz,_ms0])
         rw[f];exact g ⟨0,by omega⟩ (by simp)
       . rw[_dn (by omega),_dn h3,_dn (by omega),_dn (by omega)]
         by_cases h4 : r=2*j+1
         . have l:(⟨(2*k - 2 - (r - 2*j - 1))%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
            ⟨0,by omega⟩:=_fx (by (try dsimp only);rw[show r - 2*j - 1=0 by omega,_sz,_ms0])
           have h:(⟨(2*k - 2 - (r+1 - 2*j - 1))%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
            ⟨2*k - 3,by omega⟩ :=
            _fx (by (try dsimp only);rw[show r+1 - 2*j - 1=1 by omega,show 2*k - 2 - 1=2*k - 3 by omega,_nm (by omega)])
           rw[l,h];have ha:=hc.2.2.2 ⟨2*k - 3,by omega⟩
           have q5:(⟨(2*k - 3+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2))=⟨0,by omega⟩ :=
            _fx (by (try dsimp only);rw[show 2*k - 3+1=2*k - 2 by omega,_ms0])
           rw[q5] at ha;exact ha.symm
         . set t:=r - 2*j - 1
           have l:(⟨(2*k - 2 - t)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
            ⟨2*k - 2 - t,by omega⟩:=_fx (by (try dsimp only);exact _nm (by omega))
           have h:(⟨(2*k - 2 - (r+1 - 2*j - 1))%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
            ⟨2*k - 2 - (t+1),by omega⟩ :=
            _fx (by (try dsimp only);rw[show r+1 - 2*j - 1=t+1 by omega,_nm (by omega)])
           rw[l,h];have ha:=hc.2.2.2 ⟨2*k - 2 - (t+1),by omega⟩
           have q4:(⟨(2*k - 2 - (t+1)+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
            ⟨2*k - 2 - t,by omega⟩ :=
            _fx (by (try dsimp only);rw[show 2*k - 2 - (t+1)+1=2*k - 2 - t by omega,_nm (by omega)])
           rw[q4] at ha;exact ha.symm
 . rw[q 0 (by omega),_dp (by omega)]
 . rw[q (ps.length - 1) (by omega),_dn (by omega),_dn (by omega)];congr 1;apply _fx;dsimp only
   rw[show ps.length - 1 - 2*j - 1=2*k - 3 - 2*j by omega,
    show 2*k - 2 - (2*k - 3 - 2*j)=2*j+1 by omega,
    _nm q3]
lemma _0G {H:_G V} {S W_red VC:_F V} {k:ℕ} (hk:3<=k) {c0:Fin (2*k - 2)->V} (q2:_J H S (2*k - 2) c0) (e:univ.image c0=VC) (z:W_red⊆S \ VC) (qg:¬ _n H S (2*k)) (h:∀ w∈W_red, (∀ i:Fin (2*k - 2),H.Adj w (c0 i)↔i.val%2=0) \/ (∀ i:Fin (2*k - 2),H.Adj w (c0 i)↔i.val%2=1)) : (∀ w∈W_red,∀ i:Fin (2*k - 2),H.Adj w (c0 i)↔i.val%2=0) \/ (∀ w∈W_red,∀ i:Fin (2*k - 2),H.Adj w (c0 i)↔i.val%2=1):=by
 by_cases hA : ∀ w∈W_red,∀ i:Fin (2*k - 2),H.Adj w (c0 i)↔i.val%2=0
 . exact Or.inl hA
 by_cases hB : ∀ w∈W_red,∀ i:Fin (2*k - 2),H.Adj w (c0 i)↔i.val%2=1
 . exact Or.inr hB
 exfalso
 have q3:∃ w2∈W_red,∀ i:Fin (2*k - 2),H.Adj w2 (c0 i)↔i.val%2=1:=by
  by_contra d;apply hA;intro w hw;rcases h w hw with qe|qf
  . exact qe
  . exact _fe (d ⟨w,hw,qf⟩)
 have q4:∃ w1∈W_red,∀ i:Fin (2*k - 2),H.Adj w1 (c0 i)↔i.val%2=0:=by
  by_contra d;apply hB;intro w hw;rcases h w hw with qe|qf
  . exact _fe (d ⟨w,hw,qe⟩)
  . exact qf
 rcases q4 with ⟨w1,qi,o⟩;rcases q3 with ⟨w2,qh,l⟩
 have q8:w1≠w2:=fun q7=>by
  have:=(o ⟨0,by omega⟩).mpr (by simp)
  have:=(l ⟨0,by omega⟩).mp (q7▸this);simp at this
 have f:∀ j,c0 j≠w1:=fun j q7 =>
  (_ms (z qi)).2 (e▸Finset.mem_image.mpr ⟨j,_mv j,q7⟩)
 have g:∀ j,c0 j≠w2:=fun j q7 =>
  (_ms (z qh)).2 (e▸Finset.mem_image.mpr ⟨j,_mv j,q7⟩)
 let c':Fin (2*k)->V:=fun r =>
  if qd:r.val=0 then c0 ⟨0,by omega⟩
  else if qa:r.val=1 then w1
  else if qb:r.val=2 then c0 ⟨2,by omega⟩
  else if qc:r.val=3 then c0 ⟨1,by omega⟩
  else if q9:r.val=4 then w2
  else c0 ⟨r.val - 2,by omega⟩
 apply qg;refine ⟨c',by omega,?_,?_,?_⟩
 . intro a b q1;dsimp only[c'] at q1
   split_ifs at q1<;>first |exact _fx (by omega)|exact _fe (q8 q1)|exact _fe (q8 q1.symm)|exact _fe (f _ q1)|exact _fe (f _ q1.symm)|exact _fe (g _ q1)|exact _fe (g _ q1.symm)|(have:=_cv (q2.2.1 q1);dsimp only at this;exact _fx (by omega))
 . intro r;dsimp only[c'];split_ifs
   . exact q2.2.2.1 _
   . exact (_ms (z qi)).1
   . exact q2.2.2.1 _
   . exact q2.2.2.1 _
   . exact (_ms (z qh)).1
   . exact q2.2.2.1 _
 . intro r;dsimp only[c']
   by_cases qd : r.val=0
   . have q:(r.val+1)%(2*k)=1:=(by rw[qd,_nm (by omega)]);rw[_dp qd,_dn (by rw[q];omega),_dp q];exact ((o ⟨0,by omega⟩).mpr (by simp)).symm
   . rw[_dn qd]
     by_cases qa : r.val=1
     . have q:(r.val+1)%(2*k)=2:=(by rw[qa,_nm (by omega)]);rw[_dp qa,_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];exact (o ⟨2,by omega⟩).mpr (by simp)
     . rw[_dn qa]
       by_cases qb : r.val=2
       . have q:(r.val+1)%(2*k)=3:=(by rw[qb,_nm (by omega)]);rw[_dp qb,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];have ha:=q2.2.2.2 ⟨1,by omega⟩
         have q0:(⟨(1+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2))=⟨2,by omega⟩ :=
          _fx (by dsimp only;exact _nm (by omega))
         rw[q0] at ha;exact ha.symm
       . rw[_dn qb]
         by_cases qc : r.val=3
         . have q:(r.val+1)%(2*k)=4:=(by rw[qc,_nm (by omega)]);rw[_dp qc,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];exact ((l ⟨1,by omega⟩).mpr (by simp)).symm
         . rw[_dn qc]
           by_cases q9 : r.val=4
           . have q:(r.val+1)%(2*k)=5:=(by rw[q9,_nm (by omega)]);rw[_dp q9,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)]
             have q0:(⟨(r.val+1)%(2*k) - 2,by omega⟩:Fin (2*k - 2))=⟨3,by omega⟩ :=
              _fx (by dsimp only;rw[q])
             rw[q0];exact (l ⟨3,by omega⟩).mpr (by simp)
           . rw[_dn q9]
             by_cases qj : r.val=2*k - 1
             . have q:(r.val+1)%(2*k)=0:=by
                rw[show r.val+1=2*k by omega,_ms0]
               rw[_dp q];have ha:=q2.2.2.2 ⟨2*k - 3,by omega⟩
               have q5:(⟨r.val - 2,by omega⟩:Fin (2*k - 2))=⟨2*k - 3,by omega⟩ :=
                _fx (by dsimp only;omega)
               have q6:(⟨(2*k - 3+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
                ⟨0,by omega⟩ :=
                _fx (by dsimp only;rw[show 2*k - 3+1=2*k - 2 by omega,_ms0])
               rw[q5];rw[q6] at ha;exact ha
             . have q:(r.val+1)%(2*k)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)];have ha:=q2.2.2.2 ⟨r.val - 2,by omega⟩
               have q0:(⟨(r.val+1)%(2*k) - 2,by omega⟩:Fin (2*k - 2)) =
                ⟨(r.val - 2+1)%(2*k - 2),_nl _ (by omega)⟩ :=
                _fx (by dsimp only;rw[q,show r.val - 2+1=r.val - 1 by omega,
                 _nm (by omega)];omega)
               rw[q0];exact ha
lemma _0K {H:_G V} {S W W_red:_F V} {k:ℕ} (hk:3<=k) {c:Fin (2*k - 2)->V} (hc:_J H S (2*k - 2) c) (l:W_red⊆W) (g:W⊆S) (q4:0<W_red.card) (z:∀ w∈W,∀ j:Fin (2*k - 2),c j≠w) (o:∀ w∈W_red,∀ i:Fin (2*k - 2),H.Adj w (c i)↔i.val%2=0) (q1:¬ _n H S (2*k - 1)) : let C_odd:=(univ.filter (fun i:Fin (2*k - 2)=>i.val%2=1)).image c
 ∀ x∈W_red∪C_odd,∀ y∈W_red∪C_odd,x≠y->Hᶜ.Adj x y:=by
 intro C_odd
 have q0:∀ w1∈W_red,∀ w2∈W_red,w1≠w2->Hᶜ.Adj w1 w2:=by
  intro w1 qc w2 qq hne;refine ⟨hne,fun f=>?_⟩;have e:=l qc;have q6:=l qq
  let c':Fin (2*k - 1)->V:=fun r =>
   if qg:r.val=0 then c ⟨0,by omega⟩
   else if qe:r.val=1 then w1
   else if qf:r.val=2 then w2
   else c ⟨r.val - 1,by omega⟩
  apply q1;refine ⟨c',by omega,?_,?_,?_⟩
  . intro a b q3;dsimp only[c'] at q3
    split_ifs at q3<;>first |exact _fx (by omega)|exact _fe (hne q3)|exact _fe (hne q3.symm)|exact _fe (z w1 e _ q3)|exact _fe (z w1 e _ q3.symm)|exact _fe (z w2 q6 _ q3)|exact _fe (z w2 q6 _ q3.symm)|(have:=_cv (hc.2.1 q3);dsimp only at this;exact _fx (by omega))
  . intro r;dsimp only[c'];split_ifs
    . exact hc.2.2.1 _
    . exact g e
    . exact g q6
    . exact hc.2.2.1 _
  . intro r;dsimp only[c']
    by_cases qg : r.val=0
    . have q:(r.val+1)%(2*k - 1)=1:=(by rw[qg,_nm (by omega)]);rw[_dp qg,_dn (by rw[q];omega),_dp q];exact ((o w1 qc ⟨0,by omega⟩).mpr (by simp)).symm
    . rw[_dn qg]
      by_cases qe : r.val=1
      . have q:(r.val+1)%(2*k - 1)=2:=(by rw[qe,_nm (by omega)]);rw[_dp qe,_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];exact f
      . rw[_dn qe]
        by_cases qf : r.val=2
        . have q:(r.val+1)%(2*k - 1)=3:=(by rw[qf,_nm (by omega)]);rw[_dp qf,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)]
          have q2:(⟨(r.val+1)%(2*k - 1) - 1,by omega⟩:Fin (2*k - 2))=⟨2,by omega⟩ :=
           _fx (by dsimp only;rw[q])
          rw[q2];exact (o w2 qq ⟨2,by omega⟩).mpr (by simp)
        . rw[_dn qf]
          by_cases qv : r.val=2*k - 2
          . have q:(r.val+1)%(2*k - 1)=0:=by
             rw[show r.val+1=2*k - 1 by omega,_ms0]
            rw[_dp q];have ha:=hc.2.2.2 ⟨2*k - 3,by omega⟩
            have q7:(⟨r.val - 1,by omega⟩:Fin (2*k - 2))=⟨2*k - 3,by omega⟩ :=
             _fx (by dsimp only;omega)
            have qb:(⟨(2*k - 3+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
             ⟨0,by omega⟩ :=
             _fx (by dsimp only;rw[show 2*k - 3+1=2*k - 2 by omega,_ms0])
            rw[q7];rw[qb] at ha;exact ha
          . have q:(r.val+1)%(2*k - 1)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)];have ha:=hc.2.2.2 ⟨r.val - 1,by omega⟩
            have q2:(⟨(r.val+1)%(2*k - 1) - 1,by omega⟩:Fin (2*k - 2)) =
             ⟨(r.val - 1+1)%(2*k - 2),_nl _ (by omega)⟩ :=
             _fx (by dsimp only;rw[q,show r.val - 1+1=r.val by omega,
              _nm (by omega)];omega)
            rw[q2];exact ha
 have h:∀ x∈C_odd,∀ y∈C_odd,x≠y->Hᶜ.Adj x y:=by
  intro x hx y hy hne;refine ⟨hne,fun f=>?_⟩;rw[_mg0] at hx hy;rcases hx with ⟨ix,qh,rfl⟩;rcases hy with ⟨iy,qo,rfl⟩;rw[_mf0] at qh qo;obtain ⟨w1,qc⟩:=_cp q4;have e:=l qc;let s:=ix.val - 1;let c':Fin (2*k - 2)->V:=fun r=>c ⟨(r.val+s)%(2*k - 2),_nl _ (by omega)⟩;have hc':_J H S (2*k - 2) c':=hc.rotate s
  have hWr_ev':∀ r:Fin (2*k - 2),r.val%2=0->H.Adj w1 (c' r):=fun r hr=>by
   dsimp only[c'];apply (o w1 qc _).mpr;dsimp only;have h2:2 ∣ (2*k - 2):=⟨k - 1,by omega⟩
   have:=Nat.mod_mod_of_dvd (r.val+s) h2;omega
  have q9:c' ⟨1,by omega⟩=c ix:=by dsimp only[c'];congr 1;exact _fx (by dsimp only;rw[show 1+s=ix.val by omega,_nm ix.isLt])
  let d:=(iy.val+(2*k - 2) - s)%(2*k - 2);have q5:d<2*k - 2:=_nl _ (by omega)
  have qj:d%2=1:=by
   have h2:2 ∣ (2*k - 2):=⟨k - 1,by omega⟩
   have:=Nat.mod_mod_of_dvd (iy.val+(2*k - 2) - s) h2;omega
  have qa:c' ⟨d,q5⟩=c iy:=by
   dsimp only[c'];congr 1;apply _fx;dsimp only
   rw[_mm,show iy.val+(2*k - 2) - s+s=iy.val+(2*k - 2) by omega,
    _am,_nm iy.isLt]
  have qk:d≠1:=fun h1=>hne (by rw[<- q9,<- qa];congr 1;exact _fx h1.symm)
  obtain ⟨ps,qp,qu,qi,_,qt,qm,h0,q8⟩:=_0h hk hc'
   (g e) (fun r=>z w1 e _) hWr_ev'
   (j:=d/2) (by omega) (by omega)
  have qd:H.Adj (ps[ps.length - 1]'(by omega)) (ps[0]'qm):=by
   rw[h0,q8,q9];have q2:(⟨2*(d/2)+1,by omega⟩:Fin (2*k - 2))=⟨d,q5⟩:=_fx (by dsimp only;omega);rw[q2,qa];exact f.symm
  exact q1 (_05 ps (by omega) qp qu qi qt qd)
 intro x hx y hy hne;rcases _mu hx with qr|qn<;>rcases _mu hy with qs|ql
 . exact q0 x qr y qs hne
 . rw[_mg0] at ql;rcases ql with ⟨iy,qo,rfl⟩;rw[_mf0] at qo;exact ⟨hne,fun f=>by have:=(o x qr iy).mp f;omega⟩
 . rw[_mg0] at qn;rcases qn with ⟨ix,qh,rfl⟩;rw[_mf0] at qh;exact ⟨hne,fun f=>by have:=(o y qs ix).mp f.symm;omega⟩
 . exact h x qn y ql hne
lemma _0J {H:_G V} {S W W_red W_blue:_F V} {k:ℕ} (hk:3<=k) {c:Fin (2*k - 2)->V} (hc:_J H S (2*k - 2) c) (f:W_red⊆W) (qf:W_blue⊆W) (e:W⊆S) (qh:0<W_red.card) (q0:Disjoint (W_red∪(univ.filter (fun i:Fin (2*k - 2)=>i.val%2=1)).image c) W_blue) (o:∀ w∈W,∀ j:Fin (2*k - 2),c j≠w) (l:∀ w∈W_red,∀ i:Fin (2*k - 2),H.Adj w (c i)↔i.val%2=0) (qo:¬ _n H S (2*k)) : let Q:=W_red∪(univ.filter (fun i:Fin (2*k - 2)=>i.val%2=1)).image c
 ∀ u∈W_blue,∀ x∈Q,∀ y∈Q,x≠y->Hᶜ.Adj u x\/Hᶜ.Adj u y:=by
 intro Q u hu x hx y hy hne
 by_contra q5;push Not at q5;have qp:u∈W:=qf hu;have qD:u∈S:=e qp;have qx:H.Adj u x:=by by_contra qA;exact q5.1 ⟨fun h=>_dl q0 hx (h▸hu),qA⟩
 have qq:H.Adj u y:=by by_contra qA;exact q5.2 ⟨fun h=>_dl q0 hy (h▸hu),qA⟩
 have q4:∀ w∈W_red,∀ z∈(univ.filter (fun i:Fin (2*k - 2)=>i.val%2=1)).image c,
  H.Adj u w->H.Adj u z->False:=by
  intro w hw z hz qN qQ;have qC:=f hw;have q8:u≠w:=H.ne_of_adj qN;rw[_mg0] at hz;rcases hz with ⟨iz,qP,rfl⟩;rw[_mf0] at qP;let s:=iz.val - 1;let c':Fin (2*k - 2)->V:=fun r=>c ⟨(r.val+s)%(2*k - 2),_nl _ (by omega)⟩;have hc':_J H S (2*k - 2) c':=hc.rotate s;have qd:c' ⟨1,by omega⟩=c iz:=by dsimp only[c'];congr 1;exact _fx (by dsimp only;rw[show 1+s=iz.val by omega,_nm iz.isLt])
  have qs:H.Adj w (c' ⟨0,by omega⟩):=by
   dsimp only[c'];apply (l w hw _).mpr;dsimp only;have h2:2 ∣ (2*k - 2):=⟨k - 1,by omega⟩
   have:=Nat.mod_mod_of_dvd (0+s) h2;omega
  let qi:Fin (2*k)->V:=fun r =>
   if qg:r.val=0 then c' ⟨0,by omega⟩
   else if qj:r.val=1 then w
   else if qe:r.val=2 then u
   else c' ⟨r.val - 2,by omega⟩
  exact qo ⟨qi,by omega,
   by
    intro a b g;dsimp only[qi] at g
    split_ifs at g<;>first |exact _fx (by omega)|exact _fe (q8 g)|exact _fe (q8 g.symm)|exact _fe (o w qC _ g)|exact _fe (o w qC _ g.symm)|exact _fe (o u qp _ g)|exact _fe (o u qp _ g.symm)|(have:=_cv (hc'.2.1 g);dsimp only at this;exact _fx (by omega)),
   by
    intro r;dsimp only[qi];split_ifs
    . exact hc'.2.2.1 _
    . exact e qC
    . exact qD
    . exact hc'.2.2.1 _,
   by
    intro r;dsimp only[qi]
    by_cases qg : r.val=0
    . have q:(r.val+1)%(2*k)=1:=(by rw[qg,_nm (by omega)]);rw[_dp qg,_dn (by rw[q];omega),_dp q];exact qs.symm
    . rw[_dn qg]
      by_cases qj : r.val=1
      . have q:(r.val+1)%(2*k)=2:=(by rw[qj,_nm (by omega)]);rw[_dp qj,_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];exact qN.symm
      . rw[_dn qj]
        by_cases qe : r.val=2
        . have q:(r.val+1)%(2*k)=3:=(by rw[qe,_nm (by omega)]);rw[_dp qe,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)]
          have q1:(⟨(r.val+1)%(2*k) - 2,by omega⟩:Fin (2*k - 2))=⟨1,by omega⟩ :=
           _fx (by dsimp only;rw[q])
          rw[q1,qd];exact qQ
        . rw[_dn qe]
          by_cases qO : r.val=2*k - 1
          . have q:(r.val+1)%(2*k)=0:=(by rw[show r.val+1=2*k by omega,_ms0]);rw[_dp q];have ha:=hc'.2.2.2 ⟨2*k - 3,by omega⟩
            have q6:(⟨r.val - 2,by omega⟩:Fin (2*k - 2))=⟨2*k - 3,by omega⟩ :=
             _fx (by dsimp only;omega)
            have qa:(⟨(2*k - 3+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
             ⟨0,by omega⟩:=_fx (by dsimp only;rw[show 2*k - 3+1=2*k - 2 by omega,_ms0])
            rw[q6];rw[qa] at ha;exact ha
          . have q:(r.val+1)%(2*k)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)];have ha:=hc'.2.2.2 ⟨r.val - 2,by omega⟩
            have q1:(⟨(r.val+1)%(2*k) - 2,by omega⟩:Fin (2*k - 2)) =
             ⟨(r.val - 2+1)%(2*k - 2),_nl _ (by omega)⟩ :=
             _fx (by dsimp only;rw[q,show r.val - 2+1=r.val - 1 by omega,
              _nm (by omega)];omega)
            rw[q1];exact ha⟩
 rcases _mu hx with ql|qI<;>rcases _mu hy with qn|qK
 . have hxW':=f ql;have hyW':=f qn;have q3:u≠x:=H.ne_of_adj qx;have qb:u≠y:=H.ne_of_adj qq
   let qi:Fin (2*k)->V:=fun r =>
    if qg:r.val=0 then c ⟨0,by omega⟩
    else if qj:r.val=1 then x
    else if qe:r.val=2 then u
    else if qz:r.val=3 then y
    else c ⟨r.val - 2,by omega⟩
   exact qo ⟨qi,by omega,
    by
     intro a b g;dsimp only[qi] at g
     split_ifs at g<;>first |exact _fx (by omega)|exact _fe (hne g)|exact _fe (hne g.symm)|exact _fe (q3 g)|exact _fe (q3 g.symm)|exact _fe (qb g)|exact _fe (qb g.symm)|exact _fe (o x hxW' _ g)|exact _fe (o x hxW' _ g.symm)|exact _fe (o y hyW' _ g)|exact _fe (o y hyW' _ g.symm)|exact _fe (o u qp _ g)|exact _fe (o u qp _ g.symm)|(have:=_cv (hc.2.1 g);dsimp only at this;exact _fx (by omega)),
    by
     intro r;dsimp only[qi];split_ifs
     . exact hc.2.2.1 _
     . exact e hxW'
     . exact qD
     . exact e hyW'
     . exact hc.2.2.1 _,
    by
     intro r;dsimp only[qi]
     by_cases qg : r.val=0
     . have q:(r.val+1)%(2*k)=1:=(by rw[qg,_nm (by omega)]);rw[_dp qg,_dn (by rw[q];omega),_dp q];exact ((l x ql ⟨0,by omega⟩).mpr (by simp)).symm
     . rw[_dn qg]
       by_cases qj : r.val=1
       . have q:(r.val+1)%(2*k)=2:=(by rw[qj,_nm (by omega)]);rw[_dp qj,_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];exact qx.symm
       . rw[_dn qj]
         by_cases qe : r.val=2
         . have q:(r.val+1)%(2*k)=3:=(by rw[qe,_nm (by omega)]);rw[_dp qe,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];exact qq
         . rw[_dn qe]
           by_cases qz : r.val=3
           . have q:(r.val+1)%(2*k)=4:=(by rw[qz,_nm (by omega)]);rw[_dp qz,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)]
             have q1:(⟨(r.val+1)%(2*k) - 2,by omega⟩:Fin (2*k - 2))=⟨2,by omega⟩ :=
              _fx (by dsimp only;rw[q])
             rw[q1];exact (l y qn ⟨2,by omega⟩).mpr (by simp)
           . rw[_dn qz]
             by_cases qO : r.val=2*k - 1
             . have q:(r.val+1)%(2*k)=0:=(by rw[show r.val+1=2*k by omega,_ms0]);rw[_dp q];have ha:=hc.2.2.2 ⟨2*k - 3,by omega⟩
               have q6:(⟨r.val - 2,by omega⟩:Fin (2*k - 2))=⟨2*k - 3,by omega⟩ :=
                _fx (by dsimp only;omega)
               have qa:(⟨(2*k - 3+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2)) =
                ⟨0,by omega⟩:=_fx (by dsimp only;rw[show 2*k - 3+1=2*k - 2 by omega,_ms0])
               rw[q6];rw[qa] at ha;exact ha
             . have q:(r.val+1)%(2*k)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)];have ha:=hc.2.2.2 ⟨r.val - 2,by omega⟩
               have q1:(⟨(r.val+1)%(2*k) - 2,by omega⟩:Fin (2*k - 2)) =
                ⟨(r.val - 2+1)%(2*k - 2),_nl _ (by omega)⟩ :=
                _fx (by dsimp only;rw[q,show r.val - 2+1=r.val - 1 by omega,
                 _nm (by omega)];omega)
               rw[q1];exact ha⟩
 . exact q4 x ql y qK qx qq
 . exact q4 y qn x qI qq qx
 . rw[_mg0] at qI qK;rcases qI with ⟨ix,qT,rfl⟩;rcases qK with ⟨iy,qS,rfl⟩;rw[_mf0] at qT qS;obtain ⟨w1,qB⟩:=_cp qh;have qt:=f qB;have qE:u≠w1:=fun qU=>_dl q0 (_mul _ qB) (qU▸hu);let s:=ix.val - 1;let c':Fin (2*k - 2)->V:=fun r=>c ⟨(r.val+s)%(2*k - 2),_nl _ (by omega)⟩;have hc':_J H S (2*k - 2) c':=hc.rotate s
   have hWr_ev':∀ r:Fin (2*k - 2),r.val%2=0->H.Adj w1 (c' r):=fun r hr=>by
    dsimp only[c'];apply (l w1 qB _).mpr;dsimp only;have h2:2 ∣ (2*k - 2):=⟨k - 1,by omega⟩
    have:=Nat.mod_mod_of_dvd (r.val+s) h2;omega
   have qd:c' ⟨1,by omega⟩=c ix:=by dsimp only[c'];congr 1;exact _fx (by dsimp only;rw[show 1+s=ix.val by omega,_nm ix.isLt])
   let d:=(iy.val+(2*k - 2) - s)%(2*k - 2);have qk:d<2*k - 2:=_nl _ (by omega)
   have qF:d%2=1:=by
    have h2:2 ∣ (2*k - 2):=⟨k - 1,by omega⟩
    have:=Nat.mod_mod_of_dvd (iy.val+(2*k - 2) - s) h2;omega
   have qy:c' ⟨d,qk⟩=c iy:=by
    dsimp only[c'];congr 1;apply _fx;dsimp only
    rw[_mm,show iy.val+(2*k - 2) - s+s=iy.val+(2*k - 2) by omega,
     _am,_nm iy.isLt]
   have qG:d≠1:=fun h1=>hne (by rw[<- qd,<- qy];congr 1;exact _fx h1.symm)
   obtain ⟨qc,q9,qJ,qr,qv,qL,qw,h0,qu⟩:=_0h hk hc'
    (e qt) (fun r=>o w1 qt _) hWr_ev'
    (j:=d/2) (by omega) (by omega)
   have q2:u∉qc:=fun qR=>by
    rcases qv u qR with rfl|⟨r,hr⟩
    . exact qE rfl
    . exact o u qp _ hr.symm
   have q7:qc[qc.length - 1]'(by omega)=c iy:=by
    rw[qu];have q1:(⟨2*(d/2)+1,by omega⟩:Fin (2*k - 2))=⟨d,qk⟩:=_fx (by dsimp only;omega);rw[q1,qy]
   let ps:=qc++[u];have qM:ps.length=2*k:=by simp[ps,q9];omega
   exact qo (_05 ps (by omega) qM
    (List.nodup_append.mpr ⟨qJ,List.nodup_singleton u,fun a ha b hb g=>by
     simp only[_ms1] at hb;subst hb;subst g;exact q2 ha⟩)
    (fun v hv=>by
     rcases _la hv with h1|h2
     . exact qr v h1
     . simp only[_ms1] at h2;exact h2▸qD)
    (fun r hr=>by
     dsimp only[ps]
     by_cases h1 : r+1<qc.length
     . rw[List.getElem_append_left (by omega),List.getElem_append_left h1];exact qL r h1
     . rw[List.getElem_append_left (by omega),List.getElem_append_right (by omega)];have qm:qc[r]'(by omega)=qc[qc.length - 1]'(by omega):=by congr 1;omega
       have qH:([u]:List V)[r+1 - qc.length]'(by simp;omega)=u:=by simp
       rw[qm,qH,q7];exact qq.symm)
    (by
     dsimp only[ps]
     rw[List.getElem_append_right (by simp[q9]),List.getElem_append_left qw];have qm:([u]:List V)[(qc++[u]).length - 1 - qc.length]'(by simp[q9])=u:=by simp
     rw[qm,h0,qd];exact qx))
lemma _0k {H:_G V} {S:_F V} {k:ℕ} (hk:3<=k) (qB:S.card=3*k - 1) (qj:_n H S (2*k - 2)) (q8:¬ _n H S (2*k - 1)) : _n H S (2*k)\/_n Hᶜ S (2*k):=by
 by_contra qF;push Not at qF;rcases qF with ⟨qq,qn⟩;rcases qj with ⟨c0,qi⟩;let VC:_F V:=univ.image c0;have l:VC⊆S:=_isi fun i _=>qi.2.2.1 i;have qm:VC.card=2*k - 2:=(by rw[_cii _ qi.2.1,_cfn]);let W:=S \ VC
 have qr:W.card=k+1:=by
  have hs:=_csd l;change W.card+VC.card=S.card at hs;omega
 have q:Disjoint W VC:=_dlr fun _ hw qM=>(_ms hw).2 qM;let W_red:=W.filter (fun w=>k - 1<=_0 H VC w);let W_blue:=W \ W_red
 have qy:W_blue.card<=k - 1:=by
  by_contra qO;obtain ⟨X,q6,qk⟩:=_esc (by omega:k<=W_blue.card)
  have ql:∀ x∈X,k<=_0 Hᶜ VC x:=fun x hx=>by
   have qe:=_ms (q6 hx);have qG:_0 H VC x<k - 1:=by by_contra qP;exact qe.2 (_mfr ⟨qe.1,by omega⟩)
   have qK:=_5 (G:=H) (S:=VC) (_dl q qe.1);omega
  have g:=_Q Hᶜ (X:=X) (Y:=VC) (k:=k)
   (by omega) (by omega) (by omega) ql
  rw[qk] at g;exact qn ((g.to_isCycle (q.mono (_st q6 _ss) le_rfl)).mono (_us (_st (_st q6 _ss) _ss) l))
 have q1:2<=W_red.card:=by
  have hs:=_csd (_fs (fun w=>k - 1<=_0 H VC w) W);change W_blue.card+W_red.card=W.card at hs;omega
 have q0:∀ w∈W,∀ i:Fin (2*k - 2),
  ¬ (H.Adj w (c0 i)/\H.Adj w (c0 ⟨(i.val+1)%(2*k - 2),_nl _ (by omega)⟩)):=by
  intro w hw i ⟨h1,h2⟩
  have qh:∀ j,c0 j≠w:=fun j qE =>
   (_ms hw).2 (Finset.mem_image.mpr ⟨j,_mv j,qE⟩)
  have qo:=_04 qi (_ms hw).1 qh h1.symm h2;rw[show 2*k - 2+1=2*k - 1 by omega] at qo;exact q8 qo
 have qb:∀ w∈W_red,
  (∀ i:Fin (2*k - 2),H.Adj w (c0 i)↔i.val%2=0) \/
  (∀ i:Fin (2*k - 2),H.Adj w (c0 i)↔i.val%2=1):=by
  intro w hw;have qI:w∈W:=(_mf hw).1;have qN:k - 1<=_0 H VC w:=(_mf hw).2;let Tw:_F (Fin (2*k - 2)):=univ.filter (fun i=>H.Adj w (c0 i))
  have q9:Tw.card=_0 H VC w:=by
   have qC:Tw.image c0=_2 H VC w:=by
    ext v;simp only[Tw,_mg0,_mf0,_mv,_ta,_1,VC];constructor
    . rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,rfl⟩,hi⟩
    . rintro ⟨⟨i,rfl⟩,hi⟩;exact ⟨i,hi,rfl⟩
   rw[<- _cii _ qi.2.1,qC];rfl
  have qu:∀ i∈Tw,(⟨(i.val+1)%(2*k - 2),_nl _ (by omega)⟩:Fin (2*k - 2))∉Tw:=by
   intro i hi e;rw[_mf0] at hi e;exact q0 w qI i ⟨hi.2,e.2⟩
  let qd:Fin (2*k - 2) ↪ Fin (2*(k - 1)) :=
   ⟨fun i=>⟨i.val,by omega⟩,fun a b h=>_fx (by have:=_cv h;exact this)⟩
  have qt:=_0o (m:=k - 1) (by omega) (T:=Tw.map qd)
   (by
    intro i hi e
    rw[Finset.mem_map] at hi e;rcases hi with ⟨a,ha,qz⟩;rcases e with ⟨b,hb,qx⟩;have h1:a.val=i.val:=_cv qz;have h2:b.val=(i.val+1)%(2*(k - 1)):=_cv qx
    have qL:b=⟨(a.val+1)%(2*k - 2),_nl _ (by omega)⟩ :=
     _fx (by dsimp only;rw[h2,<- h1,show 2*(k - 1)=2*k - 2 by omega])
    exact qu a ha (qL▸hb))
   (by rw[Finset.card_map,q9];omega)
  rcases qt with qA|qD
  . left;intro i
    have:=qA (qd i);simp only[Finset.mem_map,qd,Tw,_mf0,_mv,_ta] at this;constructor
    . intro qf;exact this.mp ⟨i,qf,rfl⟩
    . intro h0;rcases this.mpr h0 with ⟨j,hj,qv⟩
      have:j=i:=qd.injective qv;exact this▸hj
  . right;intro i
    have:=qD (qd i);simp only[Finset.mem_map,qd,Tw,_mf0,_mv,_ta] at this;constructor
    . intro qf;exact this.mp ⟨i,qf,rfl⟩
    . intro h1;rcases this.mpr h1 with ⟨j,hj,qv⟩
      have:j=i:=qd.injective qv;exact this▸hj
 have q3:=_0G hk qi rfl (_fs _ _) qq qb
 have qg:∃ c:Fin (2*k - 2)->V,_J H S (2*k - 2) c /\
  univ.image c=VC /\
  (∀ w∈W_red,∀ i:Fin (2*k - 2),H.Adj w (c i)↔i.val%2=0):=by
  rcases q3 with qA|qD
  . exact ⟨c0,qi,rfl,qA⟩
  . refine ⟨fun i=>c0 ⟨(i.val+1)%(2*k - 2),_nl _ (by omega)⟩,qi.rotate 1,?_,?_⟩
    . ext v;simp only[_mg0,_mv,_ta,VC];constructor
      . rintro ⟨i,rfl⟩;exact ⟨_,rfl⟩
      . rintro ⟨j,rfl⟩;refine ⟨⟨(j.val+(2*k - 3))%(2*k - 2),_nl _ (by omega)⟩,?_⟩;congr 1;apply _fx;dsimp only
        rw[_mm,show j.val+(2*k - 3)+1=j.val+(2*k - 2) by omega,
         _am,_nm j.isLt]
    . intro w hw i;rw[qD w hw];dsimp only
      by_cases hi : i.val+1<2*k - 2
      . rw[_nm hi];omega
      . rw[show i.val+1=2*k - 2 by omega,_ms0];omega
 obtain ⟨c,hc,q7,q5⟩:=qg
 have f:∀ w∈W,∀ j:Fin (2*k - 2),c j≠w:=fun w hw j qE =>
  (_ms hw).2 (q7▸Finset.mem_image.mpr ⟨j,_mv j,qE⟩)
 let C_odd:_F V:=(univ.filter (fun i:Fin (2*k - 2)=>i.val%2=1)).image c
 have d:C_odd.card=k - 1:=by
  rw[_cii _ hc.2.1]
  have qw:(univ.filter (fun i:Fin (2*k - 2)=>i.val%2=1)) =
   (univ:_F (Fin (k - 1))).image (fun j=>⟨2*j.val+1,by omega⟩):=by
   ext i;simp only[_mf0,_mv,_ta,_mg0];constructor
   . intro h1;exact ⟨⟨i.val/2,by omega⟩,_fx (by dsimp only;omega)⟩
   . rintro ⟨j,rfl⟩;dsimp only;omega
  rw[qw,_cii _ (fun a b h=>_fx (by have:=_cv h;dsimp only at this;omega)),_ccu,_fcf]
 have z:C_odd⊆VC:=by rw[<- q7];exact Finset.image_subset_image (_su _)
 have o:Disjoint W_red C_odd :=
  q.mono (_fs _ _) z
 let Q:=W_red∪C_odd;have qs:Q.card=W_red.card+(k - 1):=by rw[_cud o,d]
 have r:Disjoint Q W_blue :=
  Finset.disjoint_union_left.mpr ⟨_dlr fun _ qH qJ=>(_ms qJ).2 qH,q.symm.mono z _ss⟩
 have qc:=_0K hk hc (_fs _ _) _ss
  (lt_of_lt_of_le (by omega) q1) f q5 q8
 have qa:=_0J hk hc (_fs _ _) _ss _ss
  (lt_of_lt_of_le (by omega) q1) r f q5 qq
 have q4:Q.card+W_blue.card=2*k:=by
  have hs:=_csd (_fs (fun w=>k - 1<=_0 H VC w) W);change W_blue.card+W_red.card=W.card at hs;omega
 have q2:W_blue.card<=Q.card - 2:=(by omega);have g:=_0p (G:=Hᶜ) r (by omega) qc qa q2;rw[q4] at g
 have qp:Q∪W_blue⊆S :=
  _us (_us (_st (_fs _ _) _ss) (_st z l)) (_st _ss _ss)
 exact qn (g.mono qp)
lemma _0O {H:_G V} {S VC W1 W2 Y1 Y2:_F V} {k:ℕ} {q0:V} (hk:3<=k) (q5:VC⊆S) (qn:q0∈VC) (qd:W1⊆S \ VC) (qk:W2⊆S \ VC) (qc:Y1⊆VC) (qm:Y2⊆VC) (f:Disjoint (S \ VC) VC) (qs:Disjoint W1 W2) (qv:Disjoint Y1 Y2) (qf:q0∉Y1) (qj:q0∉Y2) (qC:2<=W1.card) (qB:1<=W2.card) (qA:W1.card+W2.card=k) (qx:Y1.card=k - 1) (qD:Y2.card=k - 1) (q1:∀ w∈W1,∀ y∈insert q0 Y1,Hᶜ.Adj w y) (qb:∀ w∈W2,∀ y∈insert q0 Y2,Hᶜ.Adj w y) (qq:∀ w1∈W1,∀ w2∈W2,Hᶜ.Adj w1 w2) (qJ:¬ _n Hᶜ S (2*k)) : ∀ u1∈Y1,∀ u2∈Y1,u1≠u2->H.Adj u1 u2:=by
 intro u1 qM u2 qL hne
 by_contra qN;have qH:Hᶜ.Adj u1 u2:=⟨hne,qN⟩;have q9:Disjoint W1 Y1:=f.mono qd qc;have qa:Disjoint W1 Y2:=f.mono qd qm;have q7:Disjoint W2 Y1:=f.mono qk qc;have q8:Disjoint W2 Y2:=f.mono qk qm;let a:=W1.card;let b:=W2.card;have qP:2<=a:=qC;have qT:1<=b:=qB;have qS:a+b=k:=qA;let qi:Fin a ≃ W1:=(Fintype.equivFinOfCardEq (by simp[a])).symm;let ql:Fin b ≃ W2:=(Fintype.equivFinOfCardEq (by simp[b])).symm
 obtain ⟨Y1r,q2,qr⟩:=_esc
  (by rw[_ce (_mer ⟨hne.symm,qL⟩),
   _ce qM,qx];omega:a - 2<=((Y1.erase u1).erase u2).card)
 let qo:Fin (a - 2) ≃ Y1r:=_fi qr;obtain ⟨Y2r,g,qp⟩:=_esc (by omega:b - 1<=Y2.card);let q4:Fin (b - 1) ≃ Y2r:=_fi qp
 let q6:Fin a->V:=fun i =>
  if h0:i.val=0 then u1
  else if h1:i.val=1 then u2
  else (qo ⟨i.val - 2,by omega⟩).1
 have l:∀ i,q6 i∈Y1:=fun i=>by
  dsimp only[q6];split_ifs
  . exact qM
  . exact qL
  . exact (_me (_me (q2 (qo _).2)).2).2
 have qz:Injective q6:=fun i j q3=>by
  dsimp only[q6] at q3
  split_ifs at q3<;>first |exact _fx (by omega)|exact _fe (hne q3)|exact _fe (hne q3.symm)|exact _fe ((_me (_me (q2 (qo _).2)).2).1 q3.symm)|exact _fe ((_me (_me (q2 (qo _).2)).2).1 q3)|exact _fe ((_me (q2 (qo _).2)).1 q3.symm)|exact _fe ((_me (q2 (qo _).2)).1 q3)|(have:=_cv (qo.injective (_sx q3));dsimp only at this;exact _fx (by omega))
 let cb:Fin (2*k)->V:=fun r =>
  if h0:r.val=0 then q0
  else if h1:r.val=1 then (qi ⟨0,by omega⟩).1
  else if h2:r.val=2 then q6 ⟨0,by omega⟩
  else if h3:r.val=3 then q6 ⟨1,by omega⟩
  else if h4:r.val<=2*a then
   if r.val%2=0 then (qi ⟨(r.val - 2)/2,by omega⟩).1
   else q6 ⟨(r.val - 1)/2,by omega⟩
  else
   if h5:(r.val - (2*a+1))%2=0 then (ql ⟨(r.val - (2*a+1))/2,by omega⟩).1
   else (q4 ⟨(r.val - (2*a+1))/2,by omega⟩).1
 have qg:q0∉W1:=fun h=>_dl f (qd h) qn;have qe:q0∉W2:=fun h=>_dl f (qk h) qn
 have qy:Injective cb:=by
  have qh:∀ r:Fin (2*k),
   (r.val=0/\cb r=q0) \/
   (∃ idx:Fin a,(idx.val=0/\r.val=1\/1<=idx.val/\r.val=2*idx.val+2)/\cb r=(qi idx).1) \/
   (∃ idx:Fin a,(idx.val=0/\r.val=2\/idx.val=1/\r.val=3\/2<=idx.val/\r.val=2*idx.val+1)/\cb r=q6 idx) \/
   (∃ idx:Fin b,r.val=2*a+1+2*idx.val/\cb r=(ql idx).1) \/
   (∃ idx:Fin (b - 1),r.val=2*a+2+2*idx.val/\cb r=(q4 idx).1):=fun r=>by
   dsimp only[cb]
   by_cases h0 : r.val=0
   . rw[_dp h0];exact Or.inl ⟨h0,rfl⟩
   rw[_dn h0]
   by_cases h1 : r.val=1
   . rw[_dp h1];exact Or.inr (Or.inl ⟨⟨0,by omega⟩,Or.inl ⟨rfl,h1⟩,rfl⟩)
   rw[_dn h1]
   by_cases h2 : r.val=2
   . rw[_dp h2];exact Or.inr (Or.inr (Or.inl ⟨⟨0,by omega⟩,Or.inl ⟨rfl,h2⟩,rfl⟩))
   rw[_dn h2]
   by_cases h3 : r.val=3
   . rw[_dp h3];exact Or.inr (Or.inr (Or.inl ⟨⟨1,by omega⟩,Or.inr (Or.inl ⟨rfl,h3⟩),rfl⟩))
   rw[_dn h3]
   by_cases h4 : r.val<=2*a
   . rw[_dp h4]
     by_cases he : r.val%2=0
     . rw[_ip he];exact Or.inr (Or.inl ⟨⟨(r.val - 2)/2,by omega⟩,Or.inr ⟨by dsimp only;omega,by dsimp only;omega⟩,rfl⟩)
     . rw[_in he];exact Or.inr (Or.inr (Or.inl ⟨⟨(r.val - 1)/2,by omega⟩,Or.inr (Or.inr ⟨by dsimp only;omega,by dsimp only;omega⟩),rfl⟩))
   . rw[_dn h4]
     by_cases h5 : (r.val - (2*a+1))%2=0
     . rw[_dp h5];exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(r.val - (2*a+1))/2,by omega⟩,by dsimp only;omega,rfl⟩)))
     . rw[_dn h5];exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨(r.val - (2*a+1))/2,by omega⟩,by dsimp only;omega,rfl⟩)))
  intro i j q3
  rcases qh i with ⟨qR,o⟩|⟨d,qt,o⟩|⟨d,qt,o⟩|⟨d,qt,o⟩|⟨d,qt,o⟩ <;>
   rcases qh j with ⟨qQ,z⟩|⟨e,qu,z⟩|⟨e,qu,z⟩|⟨e,qu,z⟩|⟨e,qu,z⟩
  . exact _fx (by omega)
  . exact _fe (qg (o▸q3▸z▸(qi e).2))
  . exact _fe (qf (o▸q3▸z▸l e))
  . exact _fe (qe (o▸q3▸z▸(ql e).2))
  . exact _fe (qj (o▸q3▸z▸g (q4 e).2))
  . exact _fe (qg (z▸q3.symm▸o▸(qi d).2))
  . have:=_cv (qi.injective (_sx (o.symm.trans (q3.trans z))));exact _fx (by rcases qt with ⟨_,_⟩|⟨_,_⟩<;>rcases qu with ⟨_,_⟩|⟨_,_⟩<;>omega)
  . exact _fe (_dl q9 (qi d).2 ((o.symm.trans (q3.trans z))▸l e))
  . exact _fe (_dl qs (qi d).2 ((o.symm.trans (q3.trans z))▸(ql e).2))
  . exact _fe (_dl qa (qi d).2 ((o.symm.trans (q3.trans z))▸g (q4 e).2))
  . exact _fe (qf (z▸q3.symm▸o▸l d))
  . exact _fe (_dl q9 (qi e).2 ((z.symm.trans (q3.symm.trans o))▸l d))
  . have:=_cv (qz (o.symm.trans (q3.trans z)));exact _fx (by rcases qt with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩<;>rcases qu with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩<;>omega)
  . exact _fe (_dl q7 (ql e).2 ((z.symm.trans (q3.symm.trans o))▸l d))
  . exact _fe (_dl qv (l d) ((o.symm.trans (q3.trans z))▸g (q4 e).2))
  . exact _fe (qe (z▸q3.symm▸o▸(ql d).2))
  . exact _fe (_dl qs (qi e).2 ((z.symm.trans (q3.symm.trans o))▸(ql d).2))
  . exact _fe (_dl q7 (ql d).2 ((o.symm.trans (q3.trans z))▸l e))
  . have:=_cv (ql.injective (_sx (o.symm.trans (q3.trans z))));exact _fx (by omega)
  . exact _fe (_dl q8 (ql d).2 ((o.symm.trans (q3.trans z))▸g (q4 e).2))
  . exact _fe (qj (z▸q3.symm▸o▸g (q4 d).2))
  . exact _fe (_dl qa (qi e).2 ((z.symm.trans (q3.symm.trans o))▸g (q4 d).2))
  . exact _fe (_dl qv (l e) ((z.symm.trans (q3.symm.trans o))▸g (q4 d).2))
  . exact _fe (_dl q8 (ql e).2 ((z.symm.trans (q3.symm.trans o))▸g (q4 d).2))
  . have:=_cv (q4.injective (_sx (o.symm.trans (q3.trans z))));exact _fx (by omega)
 exact qJ ⟨cb,by omega,qy,
  by
   intro r;dsimp only[cb];split_ifs
   . exact q5 qn
   . exact (_ms (qd (qi _).2)).1
   . exact q5 (qc (l _))
   . exact q5 (qc (l _))
   . exact (_ms (qd (qi _).2)).1
   . exact q5 (qc (l _))
   . exact (_ms (qk (ql _).2)).1
   . exact q5 (qm (g (q4 _).2)),
  by
   intro r;dsimp only[cb]
   by_cases qG : r.val=0
   . have q:(r.val+1)%(2*k)=1:=(by rw[qG,_nm (by omega)]);rw[_dp qG,_dn (by rw[q];omega),_dp q];exact (q1 _ (qi _).2 q0 (_mis _ _)).symm
   . rw[_dn qG]
     by_cases qK : r.val=1
     . have q:(r.val+1)%(2*k)=2:=(by rw[qK,_nm (by omega)]);rw[_dp qK,_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];exact q1 _ (qi _).2 _ (_mio (l _))
     . rw[_dn qK]
       by_cases qF : r.val=2
       . have q:(r.val+1)%(2*k)=3:=(by rw[qF,_nm (by omega)]);rw[_dp qF,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp q];simpa[q6] using qH
       . rw[_dn qF]
         by_cases qI : r.val=3
         . have q:(r.val+1)%(2*k)=4:=(by rw[qI,_nm (by omega)]);rw[_dp qI,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp (by rw[q];omega),_ip (by rw[q])];exact (q1 _ (qi _).2 _ (_mio (l _))).symm
         . rw[_dn qI]
           by_cases qE : r.val<2*a
           . have q:(r.val+1)%(2*k)=r.val+1:=_nm (by omega);rw[_dp (by omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp (by rw[q];omega)]
             by_cases he : r.val%2=0
             . rw[_ip he,_in (by rw[q];omega)];exact q1 _ (qi _).2 _ (_mio (l _))
             . rw[_in he,_ip (by rw[q];omega)];exact (q1 _ (qi _).2 _ (_mio (l _))).symm
           . by_cases qw : r.val=2*a
             . have q:(r.val+1)%(2*k)=2*a+1:=by rw[qw];exact _nm (by omega)
               rw[_dp (by omega),_ip (by omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp (by rw[q];simp)];exact qq _ (qi _).2 _ (ql _).2
             . by_cases qO : r.val+1<2*k
               . have q:(r.val+1)%(2*k)=r.val+1:=_nm qO;rw[_dn (by omega)]
                 by_cases he : (r.val - (2*a+1))%2=0
                 . rw[_dp he,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)];exact qb _ (ql _).2 _ (_mio (g (q4 _).2))
                 . rw[_dn he,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp (by rw[q];omega)];exact (qb _ (ql _).2 _ (_mio (g (q4 _).2))).symm
               . have q:(r.val+1)%(2*k)=0:=by
                  rw[show r.val+1=2*k by omega,_ms0]
                 rw[_dn (by omega),_dp (by omega),_dp q]
                 exact qb _ (ql _).2 q0 (_mis _ _)⟩
lemma _0n {H:_G V} {S VC W1 Y1 Y2:_F V} {k:ℕ} {c:Fin (2*k - 1)->V} {w1:V} (hk:3<=k) (hc:_J H S (2*k - 1) c) (q2:W1⊆S \ VC) (e:Disjoint (S \ VC) VC) (qe:w1∈W1) (qd:∀ i:Fin (2*k - 1),c i∈VC) (z:∀ (r:ℕ) (hr:r+1<2*k - 1), (r%2=0->c ⟨r+1,hr⟩∈Y1)/\(r%2=1->c ⟨r+1,hr⟩∈Y2)) (q7:c ⟨1,by omega⟩∈Y1) (q4:∀ u1∈Y1,∀ u2∈Y1,u1≠u2->H.Adj u1 u2) (g:∀ u1∈Y1,∀ u2∈Y2,H.Adj u1 u2) (d:∀ w∈W1,∀ y∈Y2,H.Adj w y) (qj:¬ _n H S (2*k)):False:=by
 have l:∀ i:Fin (2*k - 1),c i≠w1:=fun i qi =>
  _dl e (q2 qe) (qi▸qd i)
 let cr:Fin (2*k)->V:=fun r =>
  if h0:r.val=0 then c ⟨0,by omega⟩
  else if h1:r.val=1 then c ⟨1,by omega⟩
  else if h2:r.val=2*k - 2 then w1
  else if h3:r.val=2*k - 1 then c ⟨2*k - 2,by omega⟩
  else if r.val%2=0 then c ⟨r.val+1,by omega⟩
  else c ⟨r.val - 1,by omega⟩
 have f:∀ r:Fin (2*k),r.val=2*k - 2->cr r=w1:=fun r hr=>by
  dsimp only[cr];rw[_dn (by omega),_dn (by omega),_dp hr]
 have o:∀ (r:Fin (2*k)) (hr:r.val≠2*k - 2),
  cr r=c (if h0:r.val=0 then ⟨0,by omega⟩ else if h1:r.val=1 then ⟨1,by omega⟩ else if h3:r.val=2*k - 1 then ⟨2*k - 2,by omega⟩ else if h4:r.val%2=0 then ⟨r.val+1,by omega⟩
   else ⟨r.val - 1,by omega⟩):=fun r hr=>by
  dsimp only[cr]
  by_cases h0 : r.val=0
  . rw[_dp h0,_dp h0]
  rw[_dn h0,_dn h0]
  by_cases h1 : r.val=1
  . rw[_dp h1,_dp h1]
  rw[_dn h1,_dn h1,_dn hr]
  by_cases h3 : r.val=2*k - 1
  . rw[_dp h3,_dp h3]
  rw[_dn h3,_dn h3]
  by_cases h4 : r.val%2=0
  . rw[_ip h4,_dp h4]
  . rw[_in h4,_dn h4]
 have q5:Injective cr:=by
  intro i j q9
  by_cases hi : i.val=2*k - 2<;>by_cases hj : j.val=2*k - 2
  . exact _fx (by omega)
  . rw[f i hi,o j hj] at q9;exact _fe (l _ q9.symm)
  . rw[o i hi,f j hj] at q9;exact _fe (l _ q9)
  . rw[o i hi,o j hj] at q9;have qa:=_cv (hc.2.1 q9)
    split_ifs at qa<;>(dsimp only at qa;exact _fx (by omega))
 exact qj ⟨cr,by omega,q5,
  by
   intro r;by_cases hr : r.val=2*k - 2
   . rw[f r hr];exact (_ms (q2 qe)).1
   . rw[o r hr];exact hc.2.2.1 _,
  by
   intro r;dsimp only[cr]
   by_cases qh : r.val=0
   . have q:(r.val+1)%(2*k)=1:=(by rw[qh,_nm (by omega)]);rw[_dp qh,_dn (by rw[q];omega),_dp (by exact q)];have ha:=hc.2.2.2 ⟨0,by omega⟩
     have q8:(⟨(0+1)%(2*k - 1),_nl _ (by omega)⟩:Fin (2*k - 1))=⟨1,by omega⟩ :=
      _fx (_nm (by omega))
     rw[q8] at ha;exact ha
   . rw[_dn qh]
     by_cases qf : r.val=1
     . have q:(r.val+1)%(2*k)=2:=(by rw[qf,_nm (by omega)]);rw[_dp qf,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_ip (by rw[q])]
       have qb:c ⟨(r.val+1)%(2*k)+1,by omega⟩∈Y1:=by
        have h:=(z 2 (by omega)).1 (by simp)
        convert h using 2;exact _fx (by dsimp only;rw[q])
       exact q4 _ q7 _ qb (fun qi=>by
        have:=_cv (hc.2.1 qi);dsimp only at this;rw[q] at this;omega)
     . rw[_dn qf]
       by_cases q1 : r.val=2*k - 2
       . have q:(r.val+1)%(2*k)=2*k - 1:=by
          rw[q1,show 2*k - 2+1=2*k - 1 by omega];exact _nm (by omega)
         rw[_dp q1,_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp (by exact q)]
         have q3:c ⟨2*k - 2,by omega⟩∈Y2:=by
          have h:=(z (2*k - 3) (by omega)).2 (by omega)
          convert h using 2;exact _fx (by dsimp only;omega)
         exact d w1 qe _ q3
       . rw[_dn q1]
         by_cases q0 : r.val=2*k - 1
         . have q:(r.val+1)%(2*k)=0:=(by rw[show r.val+1=2*k by omega,_ms0]);rw[_dp q0,_dp (by exact q)];have ha:=hc.2.2.2 ⟨2*k - 2,by omega⟩
           have q8:(⟨(2*k - 2+1)%(2*k - 1),_nl _ (by omega)⟩:Fin (2*k - 1))=⟨0,by omega⟩ :=
            _fx (by dsimp only;rw[show 2*k - 2+1=2*k - 1 by omega,_ms0])
           rw[q8] at ha;exact ha
         . rw[_dn q0]
           by_cases q6 : r.val=2*k - 3
           . have q:(r.val+1)%(2*k)=2*k - 2:=by
              rw[q6,show 2*k - 3+1=2*k - 2 by omega];exact _nm (by omega)
             rw[_in (by omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dp (by exact q)]
             have qc:c ⟨r.val - 1,by omega⟩∈Y2:=by
              have h:=(z (r.val - 2) (by omega)).2 (by omega)
              convert h using 2;exact _fx (by dsimp only;omega)
             exact (d w1 qe _ qc).symm
           . have q:(r.val+1)%(2*k)=r.val+1:=_nm (by omega);rw[_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega),_dn (by rw[q];omega)]
             by_cases he : r.val%2=0
             . rw[_ip he,_in (by rw[q];omega)]
               have qg:c ⟨r.val+1,by omega⟩∈Y1:=by
                have h:=(z r.val (by omega)).1 he
                convert h using 2
               have qc:c ⟨(r.val+1)%(2*k) - 1,by omega⟩∈Y2:=by
                have h:=(z (r.val - 1) (by omega)).2 (by omega)
                convert h using 2;exact _fx (by dsimp only;rw[q];omega)
               exact g _ qg _ qc
             . rw[_in he,_ip (by rw[q];omega)]
               have qc:c ⟨r.val - 1,by omega⟩∈Y2:=by
                have h:=(z (r.val - 2) (by omega)).2 (by omega)
                convert h using 2;exact _fx (by dsimp only;omega)
               have qg:c ⟨(r.val+1)%(2*k)+1,by omega⟩∈Y1:=by
                have h:=(z (r.val+1) (by omega)).1 (by omega)
                convert h using 2;exact _fx (by dsimp only;rw[q])
               exact (g _ qg _ qc).symm⟩
lemma _0l {H:_G V} {S:_F V} {k:ℕ} (hk:3<=k) (k8:S.card=3*k - 1) (qW:_n H S (2*k - 1)) : _n H S (2*k)\/_n Hᶜ S (2*k):=by
 by_contra kg;push Not at kg;rcases kg with ⟨qt,qR⟩;rcases qW with ⟨c0,k2⟩;let VC:_F V:=univ.image c0;have o:VC⊆S:=_isi fun i _=>k2.2.2.1 i;have qA:VC.card=2*k - 1:=(by rw[_cii _ k2.2.1,_cfn]);let W:=S \ VC
 have qd:W.card=k:=by
  have hs:=_csd o;change W.card+VC.card=S.card at hs;omega
 have q:Disjoint W VC:=_dlr fun _ hw kk=>(_ms hw).2 kk
 have qp:∀ w∈W,∀ i:Fin (2*k - 1),
  ¬ (H.Adj w (c0 i)/\H.Adj w (c0 ⟨(i.val+1)%(2*k - 1),_nl _ (by omega)⟩)):=by
  intro w hw i ⟨h1,h2⟩
  have qQ:∀ j,c0 j≠w:=fun j qL =>
   (_ms hw).2 (Finset.mem_image.mpr ⟨j,_mv j,qL⟩)
  have q4:=_04 k2 (_ms hw).1 qQ h1.symm h2;rw[show 2*k - 1+1=2*k by omega] at q4;exact qt q4
 have qy:∀ w∈W,k<=_0 Hᶜ VC w:=by
  intro w hw;let Tw:_F (Fin (2*k - 1)):=univ.filter (fun i=>H.Adj w (c0 i))
  have k4:Tw.card=_0 H VC w:=by
   have kd:Tw.image c0=_2 H VC w:=by
    ext v;simp only[Tw,_mg0,_mf0,_mv,_ta,_1,VC];constructor
    . rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,rfl⟩,hi⟩
    . rintro ⟨⟨i,rfl⟩,hi⟩;exact ⟨i,hi,rfl⟩
   rw[<- _cii _ k2.2.1,kd];rfl
  have kc:Tw.card<=k - 1:=_0t (by omega) fun i hi qM=>by
   rw[_mf0] at hi qM;exact qp w hw i ⟨hi.2,qM.2⟩
  have kj:=_5 (G:=H) (S:=VC) (_dl q hw);omega
 have qw:¬ _9 Hᶜ W VC k:=fun h =>
  qR ((h.to_isCycle q).mono (_us _ss o))
 rcases _0y Hᶜ hk qd qA qy with hB |
  ⟨Y0,hY0sub,hY0card,hW_le1,hY'_le1⟩ |
  ⟨W1,W2,Y1,Y2,ystar,hystar,qq,g,hW1ne,qk,qb,f,q3,q2,hW1noY2,hW2noY1⟩
 . exact qw hB
 .
  have qH:(VC \ Y0).card=k:=by have hs:=_csd hY0sub;omega
  have qB:=_U (G:=Hᶜ) hk (q.mono le_rfl _ss)
   qd qH hW_le1 hY'_le1
  have hcycR':_9 H W (VC \ Y0) k:=by
   rcases qB with ⟨x,y,h1,h2,h3,h4,h5,e1,e2⟩
   exact ⟨x,y,h1,h2,h3,h4,h5,fun i=>by simpa[compl_compl] using e1 i,
    fun i=>by simpa[compl_compl] using e2 i⟩
  exact qt ((hcycR'.to_isCycle (q.mono le_rfl _ss)).mono (_us _ss (_st _ss o)))
 .
  have ql:∀ w∈W1,_2 Hᶜ VC w⊆insert ystar Y1:=fun w hw y hy=>by
   rw[_1] at hy
   by_cases k0 : y=ystar
   . exact k0▸_mis _ _
   . have qP:y∈Y1∪Y2:=by rw[qb];exact _mer ⟨k0,hy.1⟩
     rcases _mu qP with h1|h2
     . exact _mio h1
     . exact _fe (hW1noY2 w hw y h2 hy.2)
  have qi:∀ w∈W2,_2 Hᶜ VC w⊆insert ystar Y2:=fun w hw y hy=>by
   rw[_1] at hy
   by_cases k0 : y=ystar
   . exact k0▸_mis _ _
   . have qP:y∈Y1∪Y2:=by rw[qb];exact _mer ⟨k0,hy.1⟩
     rcases _mu qP with h1|h2
     . exact _fe (hW2noY1 w hw y h1 hy.2)
     . exact _mio h2
  suffices kf:∀ (W1 W2 Y1 Y2:_F V),
   VC.erase ystar=Y1∪Y2->Disjoint Y1 Y2->Y1.card=k - 1->Y2.card=k - 1 ->
   W=W1∪W2->Disjoint W1 W2->2<=W1.card->W2.Nonempty ->
   (∀ w∈W1,_2 Hᶜ VC w⊆insert ystar Y1) ->
   (∀ w∈W2,_2 Hᶜ VC w⊆insert ystar Y2)->False by
   have qg:W1.card+W2.card=k:=by rw[<- _cud g,qq,qd]
   by_cases qC : 2<=W1.card
   . exact kf W1 W2 Y1 Y2 qb.symm f q3 q2 qq.symm g qC qk ql qi
   . exact kf W2 W1 Y2 Y1 (by rw[Finset.union_comm];exact qb.symm) f.symm q2 q3
      (by rw[Finset.union_comm];exact qq.symm) g.symm (by omega) hW1ne qi ql
  intro W1 W2 Y1 Y2 qb f q3 q2 qq g qC qk ql qi;have l:W1⊆W:=by rw[qq];exact Finset.subset_union_left
  have e:W2⊆W:=by rw[qq];exact Finset.subset_union_right
  have q1:Y1⊆VC :=
   _st (show Y1⊆VC.erase ystar by rw[qb];exact Finset.subset_union_left) (_es _ _)
  have q0:Y2⊆VC :=
   _st (show Y2⊆VC.erase ystar by rw[qb];exact Finset.subset_union_right) (_es _ _)
  have q5:ystar∉Y1:=fun h=>(_me (qb▸_mul Y2 h)).1 rfl;have q6:ystar∉Y2:=fun h=>(_me (qb▸_mur Y1 h)).1 rfl
  have qm:∀ w∈W1,∀ y∈insert ystar Y1,Hᶜ.Adj w y:=fun w hw y hy=>by
   have qL:_2 Hᶜ VC w=insert ystar Y1:=_eqc (ql w hw) (by
    rw[_cin q5,q3]
    have:=qy w (l hw);unfold _0 at this;omega)
   exact (_1.mp (qL.symm▸hy)).2
  have qh:∀ w∈W2,∀ y∈insert ystar Y2,Hᶜ.Adj w y:=fun w hw y hy=>by
   have qL:_2 Hᶜ VC w=insert ystar Y2:=_eqc (qi w hw) (by
    rw[_cin q6,q2]
    have:=qy w (e hw);unfold _0 at this;omega)
   exact (_1.mp (qL.symm▸hy)).2
  have qc:∀ w∈W1,∀ y∈Y2,H.Adj w y:=fun w hw y hy=>by
   by_contra qU;have k1:y∈_2 Hᶜ VC w:=_1.mpr ⟨q0 hy,⟨fun h=>_dl q (l hw) (h▸q0 hy),qU⟩⟩;rcases _mi (ql w hw k1) with rfl|k5
   . exact q6 hy
   . exact _dl f k5 hy
  have qf:∀ w∈W2,∀ y∈Y1,H.Adj w y:=fun w hw y hy=>by
   by_contra qU;have k1:y∈_2 Hᶜ VC w:=_1.mpr ⟨q1 hy,⟨fun h=>_dl q (e hw) (h▸q1 hy),qU⟩⟩;rcases _mi (qi w hw k1) with rfl|k6
   . exact q5 hy
   . exact _dl f hy k6
  have qJ:∃ i0:Fin (2*k - 1),c0 i0=ystar:=by rcases _mg hystar with ⟨i0,_,h⟩;exact ⟨i0,h⟩
  obtain ⟨i0,kh⟩:=qJ;let c1:Fin (2*k - 1)->V:=fun i=>c0 ⟨(i.val+i0.val)%(2*k - 1),_nl _ (by omega)⟩;have qV:_J H S (2*k - 1) c1:=k2.rotate i0.val
  have qn:c1 ⟨0,by omega⟩=ystar:=by
   have qT:(⟨(0+i0.val)%(2*k - 1),_nl _ (by omega)⟩:Fin (2*k - 1))=i0 :=
    _fx (by dsimp only;rw[_za,_nm i0.isLt])
   dsimp only[c1];rw[qT];exact kh
  have z:∀ i:Fin (2*k - 1),c1 i∈VC:=fun i=>Finset.mem_image.mpr ⟨_,_mv _,rfl⟩
  have d:∀ (c':Fin (2*k - 1)->V),_J H S (2*k - 1) c' ->
   (∀ i,c' i∈VC)->c' ⟨0,by omega⟩=ystar ->
   ∀ j:ℕ,(hj:j+1<2*k - 1) ->
    ¬ (c' ⟨j,by omega⟩∈Y1/\c' ⟨j+1,hj⟩∈Y1) /\
    ¬ (c' ⟨j,by omega⟩∈Y2/\c' ⟨j+1,hj⟩∈Y2):=by
   intro c' hc' qN _ j hj;obtain ⟨w1,qu⟩:=_cp (by omega:0<W1.card);obtain ⟨w2,qF⟩:=qk;have qI:∀ r,c' r≠w1:=fun r qL=>_dl q (l qu) (qL▸qN r);have qK:∀ r,c' r≠w2:=fun r qL=>_dl q (e qF) (qL▸qN r);have qX:(j+1)%(2*k - 1)=j+1:=_nm hj;constructor
   . rintro ⟨h1,h2⟩;have q4:=_04 hc' (_ms (e qF)).1 qK (i:=⟨j,by omega⟩) (qf w2 qF _ h1).symm (by convert qf w2 qF _ h2 using 2;exact _fx (by (try dsimp only);exact qX));rw[show 2*k - 1+1=2*k by omega] at q4;exact qt q4
   . rintro ⟨h1,h2⟩;have q4:=_04 hc' (_ms (l qu)).1 qI (i:=⟨j,by omega⟩) (qc w1 qu _ h1).symm (by convert qc w1 qu _ h2 using 2;exact _fx (by (try dsimp only);exact qX));rw[show 2*k - 1+1=2*k by omega] at q4;exact qt q4
  have qs:∃ c:Fin (2*k - 1)->V,_J H S (2*k - 1) c /\
   (∀ i,c i∈VC)/\c ⟨0,by omega⟩=ystar/\c ⟨1,by omega⟩∈Y1:=by
   have k3:c1 ⟨1,by omega⟩∈Y1∪Y2:=by
    rw[<- qb];exact _mer ⟨fun h=>by
     have:=_cv (qV.2.1 (h.trans qn.symm));dsimp only at this;omega,z _⟩
   rcases _mu k3 with k7|kb
   . exact ⟨c1,qV,z,qn,k7⟩
   .
    have ke:∀ j:ℕ,(hj:j+1<2*k - 1) ->
     (j%2=0->c1 ⟨j+1,hj⟩∈Y2)/\(j%2=1->c1 ⟨j+1,hj⟩∈Y1):=by
     intro j
     induction j with
     |zero=>intro _;exact ⟨fun _=>kb,fun h=>by omega⟩
     |succ j ih =>
      intro hj;have qj:=ih (by omega)
      have qD:c1 ⟨j+2,hj⟩∈Y1∪Y2:=by
       rw[<- qb];exact _mer ⟨fun h=>by
        have:=_cv (qV.2.1 (h.trans qn.symm));dsimp only at this;omega,z _⟩
      have qZ:=d c1 qV z qn (j+1) hj;constructor
      . intro ki;have hp:c1 ⟨j+1,by omega⟩∈Y1:=qj.2 (by omega);rcases _mu qD with h1|h2
        . exact _fe (qZ.1 ⟨hp,h1⟩)
        . exact h2
      . intro kl;have hp:c1 ⟨j+1,by omega⟩∈Y2:=qj.1 (by omega);rcases _mu qD with h1|h2
        . exact h1
        . exact _fe (qZ.2 ⟨hp,h2⟩)
    have qY:c1 ⟨2*k - 2,by omega⟩∈Y1:=by
     have:=(ke (2*k - 3) (by omega)).2 (by omega)
     convert this using 2;exact _fx (by (try dsimp only);omega)
    let c:=fun i:Fin (2*k - 1) =>
     if h0:i.val=0 then c1 ⟨0,by omega⟩ else c1 ⟨2*k - 1 - i.val,by omega⟩
    refine ⟨c,qV.rev_fix0,fun i=>by dsimp only[c];split_ifs<;>exact z _,
     by dsimp only[c];rw[_dp rfl];exact qn,?_⟩
    dsimp only[c];rw[_dn (by omega)]
    convert qY using 2;exact _fx (by (try dsimp only);omega)
  obtain ⟨c,hc,qx,qE,qo⟩:=qs
  have qr:∀ j:ℕ,(hj:j+1<2*k - 1) ->
   (j%2=0->c ⟨j+1,hj⟩∈Y1)/\(j%2=1->c ⟨j+1,hj⟩∈Y2):=by
   intro j
   induction j with
   |zero=>intro _;exact ⟨fun _=>qo,fun h=>by omega⟩
   |succ j ih =>
    intro hj;have qj:=ih (by omega)
    have qD:c ⟨j+2,hj⟩∈Y1∪Y2:=by
     rw[<- qb];exact _mer ⟨fun h=>by
      have:=_cv (hc.2.1 (h.trans qE.symm));dsimp only at this;omega,qx _⟩
    have qZ:=d c hc qx qE (j+1) hj;constructor
    . intro ki;have hp:c ⟨j+1,by omega⟩∈Y2:=qj.2 (by omega);rcases _mu qD with h1|h2
      . exact h1
      . exact _fe (qZ.2 ⟨hp,h2⟩)
    . intro kl;have hp:c ⟨j+1,by omega⟩∈Y1:=qj.1 (by omega);rcases _mu qD with h1|h2
      . exact _fe (qZ.1 ⟨hp,h1⟩)
      . exact h2
  have qa:Disjoint W1 Y2:=q.mono l q0;have q7:Disjoint W2 Y1:=q.mono e q1;have q9:Disjoint W1 Y1:=q.mono l q1;have q8:Disjoint W2 Y2:=q.mono e q0;have qg:W1.card+W2.card=k:=(by rw[<- _cud g,<- qq,qd]);have qz:1<=W2.card:=Finset.card_pos.mpr qk
  have qe:∀ w1∈W1,∀ w2∈W2,Hᶜ.Adj w1 w2:=by
   intro w1 qu w2 qF;refine ⟨fun h=>_dl g qu (h▸qF),fun ka=>?_⟩;have qO:c ⟨2,by omega⟩∈Y2:=(qr 1 (by omega)).2 (by simp)
   have k9:H.Adj (c ⟨1,by omega⟩) (c ⟨2,by omega⟩):=by
    have ha:=hc.2.2.2 ⟨1,by omega⟩
    have qT:(⟨(1+1)%(2*k - 1),_nl _ (by omega)⟩:Fin (2*k - 1))=⟨2,by omega⟩ :=
     _fx (by (try dsimp only);exact _nm (by omega))
    rw[qT] at ha;exact ha
   have q4:=_01 (G:=H) (A1:=W1) (A2:=W2) (B1:=Y2) (B2:=Y1) (a:=W1.card) (b:=W2.card) (by omega) qz (by omega)
    g qa q9 q8 q7 f.symm
    le_rfl (by omega) le_rfl (by omega) qc qf qu qO qF qo ka k9.symm
   rw[qg] at q4
   have qS:W1∪W2∪Y2∪Y1⊆S :=
    _us (_us (_us (_st l _ss) (_st e _ss)) (_st q0 o)) (_st q1 o)
   exact qt (q4.mono qS)
  have qv:∀ y1∈Y1,∀ y2∈Y2,H.Adj y1 y2:=by
   intro y1 k5 y2 k6
   by_contra qU;have k1:Hᶜ.Adj y1 y2:=⟨fun h=>_dl f k5 (h▸k6),qU⟩;obtain ⟨w1,qu⟩:=_cp (by omega:0<W1.card);obtain ⟨w2,qF⟩:=qk
   have q4:=_01 (G:=Hᶜ) (A1:=W1) (A2:=W2) (B1:=Y1) (B2:=Y2) (a:=W1.card) (b:=W2.card) (by omega) qz (by omega)
    g q9 qa q7 q8 f
    le_rfl (by omega) le_rfl (by omega)
    (fun w hw y hy=>qm w hw y (_mio hy))
    (fun w hw y hy=>qh w hw y (_mio hy))
    qu k5 qF k6 (qe w1 qu w2 qF) k1
   rw[qg] at q4
   have qS:W1∪W2∪Y1∪Y2⊆S :=
    _us (_us (_us (_st l _ss) (_st e _ss)) (_st q1 o)) (_st q0 o)
   exact qR (q4.mono qS)
  have qG:=_0O hk o hystar l e q1 q0 q
   g f q5 q6 qC qz qg q3 q2 qm qh qe qR
  obtain ⟨w1,qu⟩:=_cp (by omega:0<W1.card);exact _0n hk hc l q qu qx qr qo qG qv qc qt
theorem _0A (G:_G V) {S:_F V} {k:ℕ} (e:3<=k) (hS:3*k - 1<=S.card) : _n G S (2*k)\/_n Gᶜ S (2*k):=by
 induction k generalizing S with
 |zero=>omega
 |succ k ih =>
  obtain ⟨S',q,z⟩:=_esc hS
  have r:_n G S' (2*(k+1) - 2)\/_n Gᶜ S' (2*(k+1) - 2):=by
   by_cases l : k=2
   . subst l;exact _0g G (by omega)
   . exact ih (by omega) (by omega)
  have w:∀ H:_G V,_n H S' (2*(k+1) - 2) ->
   _n H S' (2*(k+1))\/_n Hᶜ S' (2*(k+1)):=fun H hC=>by
   by_cases o : _n H S' (2*(k+1) - 1)
   . exact _0l e z o
   . exact _0k e z hC o
  rcases r with h|g
  . rcases w G h with f|d
    . exact Or.inl (f.mono q)
    . exact Or.inr (d.mono q)
  . rcases w Gᶜ g with f|d
    . exact Or.inr (f.mono q)
    . exact Or.inl ((by simpa[compl_compl] using d:_n G S' (2*(k+1))).mono q)
end RostaCycleRamsey
section PolarizedPair
variable {V:Type*}
def _k [Fintype V] (G:_G V) (n:ℕ):Prop :=
 ∃ ρr ρb:V,n+1<=(_2 G univ ρr∩_2 Gᶜ univ ρb).card
lemma _k.of_compl [Fintype V] {G:_G V} {n:ℕ} (h:_k Gᶜ n):_k G n:=by
 rcases h with ⟨ρr,ρb,q⟩;refine ⟨ρb,ρr,?_⟩
 have z:_2 G univ ρb∩_2 Gᶜ univ ρr =
  _2 Gᶜ univ ρr∩_2 Gᶜᶜ univ ρb:=by
  ext x;simp[_1,compl_compl,and_comm]
 rw[z];exact q
lemma _k.mono [Fintype V] {G:_G V} {n1 n2:ℕ} (h:_k G n2) (z:n1<=n2):_k G n1:=by rcases h with ⟨ρr,ρb,q⟩;exact ⟨ρr,ρb,by omega⟩
lemma _E.swap_nm {G:_G V} {n m p:ℕ} (h:_E G m n p) : _E G n m p:=by
 rcases h with ⟨hp,P,L0,L1,r,z,f,g,w,l,o,h0,h1⟩;let P':Fin (2*p)->V:=fun i=>P ⟨2*p - 1 - i.val,by omega⟩;refine ⟨hp,P',L1,L0,?_,?_,g,f,w.symm,fun i=>o _,fun i=>l _,?_,?_⟩
 . intro i j e
   have:=_cv (r e);dsimp only at this;exact _fx (by omega)
 . intro i hi;have ha:=z (2*p - 2 - i) (by omega)
   have h1':(⟨2*p - 1 - (i+1),by omega⟩:Fin (2*p))=⟨2*p - 2 - i,by omega⟩ :=
    _fx (by dsimp only;omega)
   have h2':(⟨2*p - 2 - i+1,by omega⟩:Fin (2*p))=⟨2*p - 1 - i,by omega⟩ :=
    _fx (by dsimp only;omega)
   dsimp only[P'];rw[h1'];rw[h2'] at ha;exact ha.symm
 . intro x d;have q:(⟨2*p - 1 - 0,by omega⟩:Fin (2*p))=⟨2*p - 1,by omega⟩:=_fx (by dsimp only;omega);dsimp only[P'];rw[q];exact h1 x d
 . intro x d;have q:(⟨2*p - 1 - (2*p - 1),by omega⟩:Fin (2*p))=⟨0,by omega⟩:=_fx (by dsimp only;omega);dsimp only[P'];rw[q];exact h0 x d
lemma _h (q:List V) (a:V) : (q++[a])[(q++[a]).length - 1]'(by simp)=a:=by simp[List.getElem_append_right]
lemma _g (p1 p2:List V) (h2:0<p2.length) : (p1++p2)[(p1++p2).length - 1]'(by rw[_la0];omega) = p2[p2.length - 1]'(by omega):=by
 rw[List.getElem_append_right (by rw[_la0];omega)];congr 1;rw[_la0];omega
lemma _t (v:V) (z:List V) (q:0<z.length) : (v::z)[(v::z).length - 1]'(by simp)=z[z.length - 1]'(by omega):=by
 have h1:(v::z).length - 1=(z.length - 1)+1:=by simp;omega
 trans (v::z)[(z.length - 1)+1]'(by simp;omega)
 . congr 1
 . exact _gs _ _ _ _
def _8 (G:_G V) (ps:List V):Prop :=
 ps.Nodup/\∀ i:ℕ,(hi:i+1<ps.length)->G.Adj (ps[i]'(by omega)) (ps[i+1]'hi)
lemma _03 {G:_G V} (v:V):_8 G [v] :=
 ⟨List.nodup_singleton v,fun _ hi=>by simp at hi⟩
lemma _j {G:_G V} {p1 p2:List V} (e:_8 G p1) (h2:_8 G p2) (w:∀ x∈p1,x∉p2) (h:0<p1.length) (q:0<p2.length) (z:G.Adj (p1[p1.length - 1]'(by omega)) (p2[0]'q)) : _8 G (p1++p2):=by
 refine ⟨List.nodup_append.mpr ⟨e.1,h2.1,fun x hx y f g=>w x hx (g▸f)⟩,?_⟩;intro i d;rw[_la0] at d
 by_cases ha : i+1<p1.length
 . rw[List.getElem_append_left (by omega),List.getElem_append_left ha];exact e.2 i ha
 . by_cases hb : i<p1.length
   . rw[List.getElem_append_left hb,List.getElem_append_right (by omega)];have r:p1[i]'hb=p1[p1.length - 1]'(by omega):=by congr 1;omega
     have o:p2[i+1 - p1.length]'(by omega)=p2[0]'q:=by congr 1;omega
     rw[r,o];exact z
   . rw[List.getElem_append_right (by omega),List.getElem_append_right (by omega)];have l:p2[i+1 - p1.length]'(by omega)=p2[(i - p1.length)+1]'(by omega):=by congr 1;omega
     rw[l];exact h2.2 (i - p1.length) (by omega)
lemma _p {G:_G V} {v:V} {ps:List V} (hp:_8 G ps) (hv:v∉ps) (hne:0<ps.length) (hlink:G.Adj v (ps[0]'hne)) : _8 G (v::ps) :=
 _j (_03 v) hp (fun x hx hmem=>by
  simp only[_ms1] at hx;exact hv (hx▸hmem)) (by simp) hne hlink
lemma _m {G:_G V} {ps:List V} {v:V} (hp:_8 G ps) (hv:v∉ps) (hne:0<ps.length) (hlink:G.Adj (ps[ps.length - 1]'(by omega)) v) : _8 G (ps++[v]) :=
 _j hp (_03 v) (fun x hx hmem=>by
  simp only[_ms1] at hmem;exact hv (hmem▸hx)) hne (by simp) hlink
lemma _e {G:_G V} {n m p:ℕ} (hp:1<=p) {e:List V} (q:_8 G e) (h:e.length=2*p) {L0 L1:_F V} (f:n<=L0.card) (g:m<=L1.card) (z:Disjoint L0 L1) (r:∀ x∈e,x∉L0) (w:∀ x∈e,x∉L1) (h0:∀ x∈L0,G.Adj (e[0]'(by omega)) x) (d:∀ x∈L1,G.Adj (e[e.length - 1]'(by omega)) x) : _E G n m p:=by
 refine ⟨hp,fun i=>e[i.val]'(by omega),L0,L1,?_,fun i hi=>q.2 i (by omega),f,g,z,fun i=>r _ (_lg _),fun i=>w _ (_lg _),h0,?_⟩
 . intro i j l;exact _fx ((List.Nodup.getElem_inj_iff q.1).mp l)
 . intro x hx;dsimp only;have o:e[2*p - 1]'(by omega)=e[e.length - 1]'(by omega):=by congr 1;omega
   rw[o];exact d x hx
lemma _0c {S:_F V} {k:ℕ} {o:V} (hk:1<=k) (hS:k<=S.card) (r:o∈S) : ∃ f:Fin k->V,Injective f/\(∀ i,f i∈S)/\f ⟨0,by omega⟩=o:=by
 obtain ⟨T,q,z⟩:=_esc (by rw[_ce r];omega:k - 1<=(S.erase o).card);let e:Fin (k - 1) ≃ T:=_fi z;refine ⟨fun i=>if h0:i.val=0 then o else (e ⟨i.val - 1,by omega⟩).1,?_,?_,by simp⟩
 . intro i j w;dsimp only at w
   by_cases l : i.val=0<;>by_cases h : j.val=0
   . exact _fx (by omega)
   . rw[_dp l,_dn h] at w;exact _fe ((_me (q (e _).2)).1 w.symm)
   . rw[_dn l,_dp h] at w;exact _fe ((_me (q (e _).2)).1 w)
   . rw[_dn l,_dn h] at w
     have:=_cv (e.injective (_sx w));dsimp only at this;exact _fx (by omega)
 . intro i;dsimp only;split_ifs
   . exact r
   . exact (_me (q (e _).2)).2
lemma _0d {S:_F V} {k:ℕ} {z0 z1:V} (hk:2<=k) (hS:k<=S.card) (r:z0∈S) (o:z1∈S) (hne:z0≠z1) : ∃ f:Fin k->V,Injective f/\(∀ i,f i∈S) /\ f ⟨0,by omega⟩=z0/\f ⟨k - 1,by omega⟩=z1:=by
 obtain ⟨T,q,w⟩:=_esc
  (by rw[_ce (_mer ⟨hne.symm,o⟩),
   _ce r];omega:k - 2<=((S.erase z0).erase z1).card)
 let e:Fin (k - 2) ≃ T:=_fi w
 refine ⟨fun i=>if h0:i.val=0 then z0 else if h1:i.val=k - 1 then z1
  else (e ⟨i.val - 1,by omega⟩).1,?_,?_,by simp,by simp[show k - 1≠0 by omega]⟩
 . intro i j z;dsimp only at z
   split_ifs at z<;>first |exact _fx (by omega)|exact _fe (hne z)|exact _fe (hne z.symm)|exact _fe ((_me (_me (q (e _).2)).2).1 z.symm)|exact _fe ((_me (_me (q (e _).2)).2).1 z)|exact _fe ((_me (q (e _).2)).1 z.symm)|exact _fe ((_me (q (e _).2)).1 z)|(have:=_cv (e.injective (_sx z));dsimp only at this;exact _fx (by omega))
 . intro i;dsimp only;split_ifs
   . exact r
   . exact o
   . exact (_me (_me (q (e _).2)).2).2
lemma _0z {G:_G V} {Q:_F V} {L:ℕ} {s t:V} (d:2<=L) (hQ:L<=Q.card) (hs:s∈Q) (e:t∈Q) (hne:s≠t) (r:∀ x∈Q,∀ y∈Q,x≠y->G.Adj x y) : ∃ ps:List V,_8 G ps/\∃ _hlen:ps.length=L,(∀ x∈ps,x∈Q) /\ ps[0]'(by omega)=s/\ps[ps.length - 1]'(by omega)=t:=by
 obtain ⟨f,z,q,o,l⟩:=_0d d hQ hs e hne;let ps:List V:=(List.finRange L).map f;have w:ps.length=L:=(by simp[ps]);refine ⟨ps,⟨(_nf0 L).map z,?_⟩,w,?_,?_,?_⟩
 . intro i hi;simp only[ps,_gm,List.getElem_finRange];exact r _ (q _) _ (q _) (fun h=>by have:=_cv (z h);simp only[_vc] at this;omega)
 . intro x g;rw[_mm0] at g;rcases g with ⟨i,_,rfl⟩;exact q i
 . simp only[ps,_gm,List.getElem_finRange];exact o
 . simp only[ps,_gm,List.getElem_finRange,w];exact l
lemma _y {G:_G V} {Q:_F V} {L:ℕ} {s:V} (g:1<=L) (hQ:L<=Q.card) (l:s∈Q) (w:∀ x∈Q,∀ y∈Q,x≠y->G.Adj x y) : ∃ e:List V,_8 G e/\∃ _hlen:e.length=L,(∀ x∈e,x∈Q) /\ e[0]'(by omega)=s:=by
 obtain ⟨f,z,q,o⟩:=_0c g hQ l;let e:List V:=(List.finRange L).map f;have r:e.length=L:=(by simp[e]);refine ⟨e,⟨(_nf0 L).map z,?_⟩,r,?_,?_⟩
 . intro i hi;simp only[e,_gm,List.getElem_finRange];exact w _ (q _) _ (q _) (fun h=>by have:=_cv (z h);simp only[_vc] at this;omega)
 . intro x d;rw[_mm0] at d;rcases d with ⟨i,_,rfl⟩;exact q i
 . simp only[e,_gm,List.getElem_finRange];exact o
lemma _B {G:_G V} {X Y:_F V} {k:ℕ} {x0 y1:V} (hk:1<=k) (q5:Disjoint X Y) (hX:k<=X.card) (hY:k<=Y.card) (q6:x0∈X) (q8:y1∈Y) (h:∀ x∈X,∀ y∈Y,G.Adj x y) : ∃ ps:List V,_8 G ps/\∃ _hlen:ps.length=2*k,(∀ z∈ps,z∈X∪Y) /\ ps[0]'(by omega)=x0/\ps[ps.length - 1]'(by omega)=y1:=by
 obtain ⟨fx,e,w,q4⟩:=_0c hk hX q6;obtain ⟨q7,o,l,q1⟩:=_0c hk hY q8;let fy:Fin k->V:=fun i=>q7 ⟨k - 1 - i.val,by omega⟩
 have d:Injective fy:=fun i j f=>by
  have:=_cv (o f);dsimp only at this;exact _fx (by omega)
 have q:∀ i,fy i∈Y:=fun i=>l _;have q3:fy ⟨k - 1,by omega⟩=y1:=by dsimp only[fy];convert q1 using 2;exact _fx (by dsimp only;omega)
 let g:Fin (2*k)->V:=fun r =>
  if r.val%2=0 then fx ⟨r.val/2,by omega⟩ else fy ⟨r.val/2,by omega⟩
 have q0:Injective g:=fun i j f=>by
  dsimp only[g] at f;split_ifs at f
  . have:=_cv (e f);dsimp only at this;exact _fx (by omega)
  . exact _fe (_dl q5 (w _) (f▸q _))
  . exact _fe (_dl q5 (w _) (f.symm▸q _))
  . have:=_cv (d f);dsimp only at this;exact _fx (by omega)
 let ps:List V:=(List.finRange (2*k)).map g;have q2:ps.length=2*k:=(by simp[ps]);refine ⟨ps,⟨(_nf0 (2*k)).map q0,?_⟩,q2,?_,?_,?_⟩
 . intro i hi;simp only[ps,_gm,List.getElem_finRange,g,_vc]
   by_cases he : i%2=0
   . rw[_ip he,_in (by omega)];exact h _ (w _) _ (q _)
   . rw[_in he,_ip (by omega)];exact (h _ (w _) _ (q _)).symm
 . intro z hz;rw[_mm0] at hz;rcases hz with ⟨r,_,rfl⟩;dsimp only[g];split_ifs
   . exact _mul _ (w _)
   . exact _mur _ (q _)
 . simp only[ps,_gm,List.getElem_finRange,g,_vc];simp[q4]
 . simp only[ps,_gm,List.getElem_finRange,q2,g,_vc];rw[_in (by omega)];convert q3 using 2;exact _fx (by dsimp only;omega)
lemma _O {G:_G V} {X Y:_F V} {k:ℕ} {x0 x1:V} (hk:2<=k) (q4:Disjoint X Y) (hX:k<=X.card) (hY:k - 1<=Y.card) (qb:x0∈X) (qa:x1∈X) (hne:x0≠x1) (e:∀ x∈X,∀ y∈Y,G.Adj x y) : ∃ ps:List V,_8 G ps/\∃ _hlen:ps.length=2*k - 1,(∀ z∈ps,z∈X∪Y) /\ (∀ z∈ps,z∈X->True)/\(ps.toFinset∩X).card=k/\(ps.toFinset∩Y).card=k - 1 /\ ps[0]'(by omega)=x0/\ps[ps.length - 1]'(by omega)=x1:=by
 obtain ⟨fx,l,w,q8,q7⟩:=_0d hk hX qb qa hne;obtain ⟨Y',q,o⟩:=_esc hY;let fy:Fin (k - 1) ≃ Y':=_fi o
 let g:Fin (2*k - 1)->V:=fun r =>
  if h:r.val%2=0 then fx ⟨r.val/2,by omega⟩ else (fy ⟨r.val/2,by omega⟩).1
 have q0:Injective g:=fun i j d=>by
  dsimp only[g] at d;split_ifs at d
  . have:=_cv (l d);dsimp only at this;exact _fx (by omega)
  . exact _fe (_dl q4 (w _) (d▸q (fy _).2))
  . exact _fe (_dl q4 (w _) (d.symm▸q (fy _).2))
  . have:=_cv (fy.injective (_sx d));dsimp only at this;exact _fx (by omega)
 let ps:List V:=(List.finRange (2*k - 1)).map g;have q3:ps.length=2*k - 1:=by simp[ps]
 have q5:∀ z∈ps,z∈X∪Y:=fun z hz=>by
  rw[_mm0] at hz;rcases hz with ⟨r,_,rfl⟩;dsimp only[g];split_ifs
  . exact _mul _ (w _)
  . exact _mur _ (q (fy _).2)
 have q2:ps.toFinset∩X=univ.image fx:=by
  ext z;simp only[_mn1,_mtf,ps,_mm0,_mfr0,_ta,_mg0,_mv];constructor
  . rintro ⟨⟨r,rfl⟩,q6⟩;dsimp only[g] at q6 ⊢
    split_ifs at q6 ⊢ with h
    . exact ⟨_,rfl⟩
    . exact _fe (_dl q4 q6 (q (fy _).2))
  . rintro ⟨i,rfl⟩;refine ⟨⟨⟨2*i.val,by omega⟩,?_⟩,w i⟩;dsimp only[g];rw[_dp (by omega)];congr 1;exact _fx (by dsimp only;omega)
 have q1:ps.toFinset∩Y=Y':=by
  ext z;simp only[_mn1,_mtf,ps,_mm0,_mfr0,_ta];constructor
  . rintro ⟨⟨r,rfl⟩,f⟩;dsimp only[g] at f ⊢
    split_ifs at f ⊢ with h
    . exact _fe (_dl q4 (w _) f)
    . exact (fy _).2
  . intro hzY';refine ⟨⟨⟨2*(fy.symm ⟨z,hzY'⟩).val+1,by omega⟩,?_⟩,q hzY'⟩;dsimp only[g];rw[_dn (by omega)]
    have q9:(⟨(2*(fy.symm ⟨z,hzY'⟩).val+1)/2,by omega⟩:Fin (k - 1))=fy.symm ⟨z,hzY'⟩ :=
     _fx (by dsimp only;omega)
    rw[q9];simp
 refine ⟨ps,⟨(_nf0 (2*k - 1)).map q0,?_⟩,q3,q5,fun _ _ _=>trivial,
  by rw[q2,_cii _ l,_cfn],
  by rw[q1,o],?_,?_⟩
 . intro i hi;simp only[ps,_gm,List.getElem_finRange,g,_vc]
   by_cases he : i%2=0
   . rw[_dp he,_dn (by omega)];exact e _ (w _) _ (q (fy _).2)
   . rw[_dn he,_dp (by omega)];exact (e _ (w _) _ (q (fy _).2)).symm
 . simp only[ps,_gm,List.getElem_finRange,g,_vc];simp[q8]
 . simp only[ps,_gm,List.getElem_finRange,q3,g,_vc];rw[_dp (by omega)];convert q7 using 2;exact _fx (by dsimp only;omega)
lemma _N {G:_G V} {X Y:_F V} {n m p:ℕ} (hp:1<=p) (h:Disjoint X Y) (hX:n+p<=X.card) (hY:m+p<=Y.card) (r:∀ x∈X,∀ y∈Y,G.Adj x y) : _E G n m p:=by
 obtain ⟨y0,q0⟩:=_cp (by omega:0<Y.card);obtain ⟨x1,e⟩:=_cp (by omega:0<X.card)
 obtain ⟨ps,o,f,l,h0,h1⟩:=_B (G:=G) (X:=Y) (Y:=X) (k:=p)
  hp h.symm (by omega) (by omega) q0 e (fun y hy x hx=>(r x hx y hy).symm)
 obtain ⟨X',w,d⟩:=_esc (by omega:p<=X.card);obtain ⟨Y',q,q1⟩:=_esc (by omega:p<=Y.card);obtain ⟨y0',hy0'⟩:=_cp (by omega:0<Y'.card);obtain ⟨x1',hx1'⟩:=_cp (by omega:0<X'.card)
 obtain ⟨ps',hpath',hlen',hmem',h0',h1'⟩:=_B (G:=G) (X:=Y') (Y:=X') (k:=p)
  hp (h.symm.mono q w) (by omega) (by omega) hy0' hx1'
  (fun y hy x hx=>(r x (w hx) y (q hy)).symm)
 refine _e hp hpath' hlen' (L0:=X \ X') (L1:=Y \ Y') (by have hs:=_csd w;omega) (by have hs:=_csd q;omega) (h.mono _ss _ss)
  (fun z hz g=>by
   rcases _mu (hmem' z hz) with hY'|hX'
   . exact _dl h (_ms g).1 (q hY')
   . exact (_ms g).2 hX')
  (fun z hz g=>by
   rcases _mu (hmem' z hz) with hY'|hX'
   . exact (_ms g).2 hY'
   . exact _dl h (w hX') (_ms g).1)
  (fun z hz=>by rw[h0'];exact (r z (_ms hz).1 y0' (q hy0')).symm)
  (fun z hz=>by rw[h1'];exact r x1' (w hx1') z (_ms hz).1)
lemma _0B {G:_G V} {Q:_F V} {n m p:ℕ} (hp:1<=p) (hQ:n+m+2*p<=Q.card) (l:∀ x∈Q,∀ y∈Q,x≠y->G.Adj x y) : _E G n m p:=by
 obtain ⟨P,q,e⟩:=_esc (by omega:2*p<=Q.card);obtain ⟨s,hs⟩:=_cp (by omega:0<P.card);obtain ⟨ps,h,q0,r,_⟩:=_y (G:=G) (Q:=P) (L:=2*p) (by omega) (by omega) hs (fun x hx y hy hne=>l x (q hx) y (q hy) hne);obtain ⟨L0,w,g⟩:=_esc (by have hs':=_csd q;omega:n<=(Q \ P).card);let L1:=(Q \ P) \ L0
 have o:m<=L1.card:=by
  have h1:=_csd w;have h2:=_csd q;change L1.card+L0.card=(Q \ P).card at h1;omega
 refine _e hp h q0 (L0:=L0) (L1:=L1) (by omega) o (_dlr fun _ h1 h2=>(_ms h2).2 h1) (fun z hz f=>(_ms (w f)).2 (r z hz)) (fun z hz f=>(_ms (_ms f).1).2 (r z hz)) (fun z hz=>l _ (q (r _ (_lg _))) z (_ms (w hz)).1 (fun d=>(_ms (w hz)).2 (d▸r _ (_lg _)))) (fun z hz=>l _ (q (r _ (_lg _))) z (_ms (_ms hz).1).1 (fun d=>(_ms (_ms hz).1).2 (d▸r _ (_lg _))))
lemma _D {G:_G V} {X Y:_F V} {a:ℕ} {x y:Fin a->V} (e:Disjoint X Y) (hc:_l G X Y a x y) (j:Fin a) : ∃ ps:List V,_8 G ps/\∃ _hlen:ps.length=2*a,(∀ z∈ps,z∈X∪Y) /\ ps[0]'(by have:=hc.1;omega)=y j /\
 ps[1]'(by have:=hc.1;omega)=x j /\
 ps[ps.length - 1]'(by have:=hc.1;omega)=x ⟨(j.val+a - 1)%a,_nl _ (by have:=hc.1;omega)⟩:=by
 have q:=hc.rotate j.val;let x':Fin a->V:=fun i=>x ⟨(i.val+j.val)%a,_nl _ (by have:=hc.1;omega)⟩;let y':Fin a->V:=fun i=>y ⟨(i.val+j.val)%a,_nl _ (by have:=hc.1;omega)⟩;have ha:2<=a:=q.1;have hx:Injective x':=q.2.1;have hy:Injective y':=q.2.2.1;have f:∀ i,x' i∈X:=q.2.2.2.1;have h:∀ i,y' i∈Y:=q.2.2.2.2.1;have e1:∀ i,G.Adj (y' i) (x' i):=q.2.2.2.2.2.1;have d:∀ i,G.Adj (x' i) (y' ⟨(i.val+1)%a,_nl _ (by omega)⟩):=q.2.2.2.2.2.2
 let g:Fin (2*a)->V:=fun r =>
  if r.val%2=0 then y' ⟨r.val/2,by omega⟩ else x' ⟨r.val/2,by omega⟩
 have o:Injective g:=fun u v huv=>by
  dsimp only[g] at huv;split_ifs at huv
  . have:=_cv (hy huv);dsimp only at this;exact _fx (by omega)
  . exact _fe (_dl e (f _) (huv.symm▸h _))
  . exact _fe (_dl e (f _) (huv▸h _))
  . have:=_cv (hx huv);dsimp only at this;exact _fx (by omega)
 let ps:List V:=(List.finRange (2*a)).map g;have l:ps.length=2*a:=(by simp[ps]);refine ⟨ps,⟨(_nf0 (2*a)).map o,?_⟩,l,?_,?_,?_,?_⟩
 . intro i hi;simp only[ps,_gm,List.getElem_finRange,g,_vc]
   by_cases he : i%2=0
   . rw[_ip he,_in (by omega)];have w:(⟨(i+1)/2,by omega⟩:Fin a)=⟨i/2,by omega⟩:=_fx (by dsimp only;omega);rw[w];exact e1 ⟨i/2,by omega⟩
   . rw[_in he,_ip (by omega)]
     have w:(⟨(i+1)/2,by omega⟩:Fin a)=⟨(i/2+1)%a,_nl _ (by omega)⟩:=by
      apply _fx;dsimp only;rw[_nm (by omega:i/2+1<a)];omega
     rw[w];exact d ⟨i/2,by omega⟩
 . intro z hz;rw[_mm0] at hz;rcases hz with ⟨r,_,rfl⟩;dsimp only[g];split_ifs
   . exact _mur _ (h _)
   . exact _mul _ (f _)
 . simp only[ps,_gm,List.getElem_finRange,g,_vc];rw[_ip (by simp)];dsimp only[y'];congr 1;exact _fx (by dsimp only;rw[Nat.zero_div,_za,_nm j.isLt])
 . simp only[ps,_gm,List.getElem_finRange,g,_vc];rw[_in (by omega)];dsimp only[x'];congr 1;exact _fx (by dsimp only;rw[show 1/2=0 by omega,_za,_nm j.isLt])
 . simp only[ps,_gm,List.getElem_finRange,l,g,_vc];rw[_in (by omega)];dsimp only[x'];congr 1;apply _fx;dsimp only;rw[show (2*a - 1)/2=a - 1 by omega];congr 1;omega
lemma _02 {G:_G V} {X Y:_F V} {a:ℕ} {x y:Fin a->V} (q1:Disjoint X Y) (hc:_l G X Y a x y) (j:Fin a) : ∃ ps:List V,_8 G ps/\∃ _hlen:ps.length=2*a - 1, (∀ z∈ps,z∈X∪Y/\z≠y j) /\ ps[0]'(by have:=hc.1;omega)=x j /\
 ps[ps.length - 1]'(by have:=hc.1;omega)=x ⟨(j.val+a - 1)%a,_nl _ (by have:=hc.1;omega)⟩:=by
 obtain ⟨e,r,g,d,h0,h1,l⟩:=_D q1 hc j;have hne:e≠[]:=fun h=>by subst h;simp at g;have:=hc.1;omega
 rcases List.exists_cons_of_ne_nil hne with ⟨hd,tl,q⟩
 have q3:hd=y j:=by
  have:e[0]'(by have:=hc.1;omega)=hd:=by simp[q]
  exact this.symm.trans h0
 have w:tl.length=2*a - 1:=by rw[q,_l1] at g;omega
 have f:tl.Nodup:=(List.nodup_cons.mp (q▸r.1)).2;have o:hd∉tl:=(List.nodup_cons.mp (q▸r.1)).1;refine ⟨tl,⟨f,?_⟩,w,?_,?_,?_⟩
 . intro i hi;have q0:=r.2 (i+1) (by rw[q,_l1];omega);simpa[q] using q0
 . intro z hz;refine ⟨d z (by rw[q];exact List.mem_cons_of_mem hd hz),fun q2=>o (q3▸q2▸hz)⟩
 . have:e[1]'(by have:=hc.1;omega)=tl[0]'(by have:=hc.1;omega):=by simp[q]
   exact this.symm.trans h1
 . have hlast':e[e.length - 1]'(by have:=hc.1;omega)=tl[tl.length - 1]'(by have:=hc.1;omega):=by
    have h1:e.length - 1=(tl.length - 1)+1:=by rw[q,_l1,w];have:=hc.1;omega
    trans e[(tl.length - 1)+1]'(by rw[q,_l1,w];have:=hc.1;omega)
    . congr 1
    . simp[q]
   exact hlast'.symm.trans l
end PolarizedPair
section PolarCore
variable {V:Type*} [Fintype V]
structure _PS (H:_G V) (n m p:ℕ) where
 ρr:V
 ρb:V
 A:_F V
 hm:2<=m
 hmn:m<=n
 hp:4<=p
 hmp:p - 2<=m
 hN1:2*n+2*p - 1<=Fintype.card V
 hN2:n+2*m+3*p - 1<=Fintype.card V
 hAcard:A.card=n+1
 hA_red:∀ a∈A,H.Adj ρr a
 hA_blue:∀ a∈A,Hᶜ.Adj ρb a
namespace _PS
variable {H:_G V} {n m p:ℕ}
lemma hne (q:_PS H n m p):q.ρr≠q.ρb:=by
 intro z;obtain ⟨a,w⟩:=_cp (by have:=q.hAcard;omega:0<q.A.card);exact (q.hA_blue a w).2 (z▸q.hA_red a w)
lemma hr_notA (ctx:_PS H n m p):ctx.ρr∉ctx.A :=
 fun h=>H.loopless.irrefl ctx.ρr (ctx.hA_red ctx.ρr h)
lemma hb_notA (ctx:_PS H n m p):ctx.ρb∉ctx.A :=
 fun h=>Hᶜ.loopless.irrefl ctx.ρb (ctx.hA_blue ctx.ρb h)
noncomputable def W (ctx:_PS H n m p):_F V :=
 univ \ insert ctx.ρr (insert ctx.ρb ctx.A)
noncomputable def WR (ctx:_PS H n m p):_F V :=
 ctx.W.filter (fun w=>∃ a∈ctx.A,H.Adj w a)
noncomputable def WB (ctx:_PS H n m p):_F V :=
 ctx.W.filter (fun w=>∃ a∈ctx.A,Hᶜ.Adj w a)
noncomputable def W' (ctx:_PS H n m p):_F V :=
 ctx.W \ ctx.WB
lemma W_card (q:_PS H n m p):q.W.card=Fintype.card V - (n+3):=by
 have z:(insert q.ρr (insert q.ρb q.A)).card=n+3:=(by rw[_cin (by simp[q.hne,q.hr_notA]),_cin q.hb_notA,q.hAcard]);have w:=_csd (_su (insert q.ρr (insert q.ρb q.A)));rw[_ccu,z] at w;change q.W.card+(n+3)=Fintype.card V at w;omega
lemma _W1 (q:_PS H n m p):n+2*p - 4<=q.W.card:=by have:=q.W_card;have:=q.hN1;have:=q.hp;omega
lemma _W2 (q:_PS H n m p):2*m+3*p - 4<=q.W.card:=by have:=q.W_card;have:=q.hN2;have:=q.hp;omega
lemma hr_notW (ctx:_PS H n m p):ctx.ρr∉ctx.W:=fun h =>
 (_ms h).2 (_mis _ _)
lemma hb_notW (ctx:_PS H n m p):ctx.ρb∉ctx.W:=fun h =>
 (_ms h).2 (_mio (_mis _ _))
lemma _dAW (ctx:_PS H n m p):Disjoint ctx.A ctx.W :=
 _dlr fun _ ha hw =>
  (_ms hw).2 (_mio (_mio ha))
lemma _wA (q:_PS H n m p) {w a:V} (r:w∈q.W') (o:a∈q.A) : H.Adj w a:=by
 rw[W',_ms2] at r
 by_contra z;exact r.2 (_mfr ⟨r.1,a,o,⟨fun h=>_dl q._dAW o (h▸r.1),z⟩⟩)
lemma _Wub (q:_PS H n m p):q.W=q.WR∪q.WB:=by
 ext w;simp only[_mu0,WR,WB,_mf0];constructor
 . intro r;obtain ⟨a,o⟩:=_cp (by have:=q.hAcard;omega:0<q.A.card)
   by_cases z : H.Adj w a
   . exact Or.inl ⟨r,a,o,z⟩
   . exact Or.inr ⟨r,a,o,⟨fun h=>_dl q._dAW o (h▸r),z⟩⟩
 . rintro (⟨r,_⟩|⟨r,_⟩)<;>exact r
def swap (ctx:_PS H n m p):_PS Hᶜ n m p where
 ρr:=ctx.ρb
 ρb:=ctx.ρr
 A:=ctx.A
 hm:=ctx.hm
 hmn:=ctx.hmn
 hp:=ctx.hp
 hmp:=ctx.hmp
 hN1:=ctx.hN1
 hN2:=ctx.hN2
 hAcard:=ctx.hAcard
 hA_red:=ctx.hA_blue
 hA_blue:=fun a ha=>by simpa[compl_compl] using ctx.hA_red a ha
lemma _sW (q:_PS H n m p):q.swap.W=q.W:=by ext v;simp[W,swap];tauto
lemma _sR (q:_PS H n m p):q.swap.WR=q.WB:=by ext v;simp only[WR,WB,_mf0,_sW];rfl
lemma _sB (q:_PS H n m p):q.swap.WB=q.WR:=by ext v;simp only[WR,WB,_mf0,_sW,compl_compl];rfl
lemma _rEW (q:_PS H n m p) {ps:List V} (q2:_8 H ps) (q9:ps.length=2*p - 2) (w:∀ z∈ps,z∈q.W) {Q:_F V} (q5:Q⊆q.W) (e:∀ z∈ps,z∉Q) (q4:m<=_0 H Q (ps[0]'(by have:=q.hp;omega)))
 (q8:ps[ps.length - 1]'(by have:=q.hp;omega)∈q.WR) :
 _E H n m p:=by
 obtain ⟨a,haA,qd⟩:=(_mf q8).2;have f:a∉ps:=fun h=>_dl q._dAW haA (w a h);have d:q.ρr∉ps:=fun h=>q.hr_notW (w q.ρr h);have qe:=_m q2 f (by have:=q.hp;omega) qd;have o:q.ρr∉ps++[a]:=by simp only[_ma,_ms1,_no];exact ⟨d,fun h=>q.hr_notA (h▸haA)⟩
 have g:H.Adj ((ps++[a])[(ps++[a]).length - 1]'(by simp)) q.ρr:=by rw[_h];exact (q.hA_red a haA).symm
 have qc:=_m qe o (by simp) g;have q1:(ps++[a]++[q.ρr]).length=2*p:=by simp[q9];have:=q.hp;omega
 have qa:(ps++[a]++[q.ρr])[0]'(by simp)=ps[0]'(by have:=q.hp;omega):=by rw[List.getElem_append_left (by simp),List.getElem_append_left (by have:=q.hp;omega)]
 have l:(ps++[a]++[q.ρr])[(ps++[a]++[q.ρr]).length - 1]'(by simp)=q.ρr :=
  _h _ _
 let L0:=_2 H Q (ps[0]'(by have:=q.hp;omega));let L1:=q.A.erase a
 have q0:Disjoint L0 L1 :=
  q._dAW.symm.mono (_st _4 q5) (_es _ _)
 have r:_E H m n p:=_e (by have:=q.hp;omega) qc q1
  (L0:=L0) (L1:=L1) q4 (by rw[_ce haA,q.hAcard];omega) q0
  (fun z hz q3=>by
   have q7:z∈Q:=_4 q3;simp only[_ma,_ms1] at hz;rcases hz with (q6|rfl)|rfl
   . exact e z q6 q7
   . exact _dl q._dAW haA (q5 q7)
   . exact q.hr_notW (q5 q7))
  (fun z hz q3=>by
   have qb:z∈q.A:=(_me q3).2;simp only[_ma,_ms1] at hz;rcases hz with (q6|rfl)|rfl
   . exact _dl q._dAW qb (w z q6)
   . exact (_me q3).1 rfl
   . exact q.hr_notA qb)
  (fun z hz=>by rw[qa];exact (_1.mp hz).2)
  (fun z hz=>by rw[l];exact q.hA_red z (_me hz).2)
 exact r.swap_nm
lemma lemma5 (q:_PS H n m p) {R S T:_F V} (qc:R⊆q.W) (ql:S⊆q.W) (qe:T⊆q.W) (qC:Disjoint R S) (qq:Disjoint R T) (qs:Disjoint S T) (ks:R.card=p - 1) (ky:S.card=p - 1) (ki:T.card=p - 1) (kS:∀ r∈R,∀ a∈q.A,H.Adj r a) (kx:∀ s∈S,∀ a∈q.A,H.Adj s a) (kV:∀ t∈T,∀ a∈q.A,Hᶜ.Adj t a) (hC:_9 H S T (p - 1)) (hC':_9 Hᶜ R T (p - 1)) : _M H n m p:=by
 by_contra kN;have k4:¬ _E H n m p:=fun h=>kN (Or.inl h);have qP:¬ _E Hᶜ n m p:=fun h=>kN (Or.inr h);have kZ:=q.hp;obtain ⟨sC,tC,d⟩:=hC;obtain ⟨rC',tC',hcC'⟩:=hC'
 have qI:univ.image sC=S :=
  _eqc (_isi fun i _=>d.2.2.2.1 i) (by rw[_cii _ d.2.1,_cfn,ky])
 have qr:univ.image tC=T :=
  _eqc (_isi fun i _=>d.2.2.2.2.1 i) (by rw[_cii _ d.2.2.1,_cfn,ki])
 have hR_img':univ.image rC'=R :=
  _eqc (_isi fun i _=>hcC'.2.2.2.1 i) (by rw[_cii _ hcC'.2.1,_cfn,ks])
 have hT_img':univ.image tC'=T :=
  _eqc (_isi fun i _=>hcC'.2.2.2.2.1 i) (by rw[_cii _ hcC'.2.2.1,_cfn,ki])
 let Q:=q.W \ (R∪S∪T);have qu:Q⊆q.W:=_ss
 have kH:2*m - 1<=Q.card:=by
  have kI:R∪S∪T⊆q.W:=_us (_us qc ql) qe;have hs:=_csd kI;have hu:(R∪S∪T).card=3*(p - 1):=by rw[_cud (Finset.disjoint_union_left.mpr ⟨qq,qs⟩),_cud qC,ks,ky,ki];omega
  have hW:=q._W2;change Q.card+(R∪S∪T).card=q.W.card at hs;omega
 have g:Disjoint Q R:=_dlr fun _ hq hr =>
  (_ms hq).2 (_mul _ (_mul _ hr))
 have q2:Disjoint Q S:=_dlr fun _ hq hs =>
  (_ms hq).2 (_mul _ (_mur _ hs))
 have l:Disjoint Q T:=_dlr fun _ hq ht =>
  (_ms hq).2 (_mur _ ht)
 obtain ⟨a0,qi⟩:=_cp (by have:=q.hAcard;omega:0<q.A.card);have k6:∀ s∈S,s∈q.WR:=fun s hs=>_mfr ⟨ql hs,a0,qi,kx s hs a0 qi⟩
 have qF:∀ t∈T,t∈q.swap.WR:=fun t ht=>by
  rw[q._sR];exact _mfr ⟨qe ht,a0,qi,kV t ht a0 qi⟩
 have qa:∀ t∈T,m<=_0 Hᶜ Q t:=by
  intro t ht;have kG:=_5 (G:=H) (S:=Q) (_dr l ht)
  by_contra kK;have ku:m<=_0 H Q t:=(by omega);rw[<- qr] at ht;obtain ⟨j,_,rfl⟩:=_mg ht;obtain ⟨ps,qt,kL,qQ,h0,_,q1⟩:=_D qs d j
  exact k4 (q._rEW qt (by omega)
   (fun z hz=>by
    rcases _mu (qQ z hz) with h1|h2
    . exact ql h1
    . exact qe h2)
   qu (fun z hz q9=>by
    rcases _mu (qQ z hz) with h1|h2
    . exact _dl q2 q9 h1
    . exact _dl l q9 h2)
   (by rw[h0];exact ku) (by rw[q1];exact k6 _ (d.2.2.2.1 _)))
 have qp:∀ r∈R,m<=_0 H Q r:=by
  intro r hr;have kG:=_5 (G:=H) (S:=Q) (_dr g hr)
  by_contra kK;have k8:m<=_0 Hᶜ Q r:=(by omega);rw[<- hR_img'] at hr;obtain ⟨j,_,rfl⟩:=_mg hr;have kA:=hcC'.symm;obtain ⟨ps,qt,kL,qQ,h0,_,q1⟩:=_D qq.symm kA ⟨p - 1 - 1 - j.val,by omega⟩;have qd:ps[0]'(by omega)=rC' j:=by rw[h0];dsimp only;congr 1;exact _fx (by (try dsimp only);omega)
  have ke:ps[ps.length - 1]'(by omega)∈T:=by rw[q1];exact hcC'.2.2.2.2.1 _
  exact qP (q.swap._rEW (Q:=Q) qt (by omega)
   (fun z hz=>by
    rw[q._sW];rcases _mu (qQ z hz) with h1|h2
    . exact qe h1
    . exact qc h2)
   (by rw[q._sW];exact qu)
   (fun z hz q9=>by
    rcases _mu (qQ z hz) with h1|h2
    . exact _dl l q9 h1
    . exact _dl g q9 h2)
   (by rw[qd];exact k8) (qF _ ke))
 have q7:∀ r∈R,∀ s∈S,Hᶜ.Adj r s:=by
  intro r hr s hs;refine ⟨fun h=>_dl qC hr (h▸hs),fun kf=>?_⟩;rw[<- qI] at hs;obtain ⟨j,_,rfl⟩:=_mg hs;obtain ⟨f,q0,q6,w,h0,q1⟩:=_02 qs d j
  have kg:r∉f:=fun h=>by
   rcases _mu (w r h).1 with h1|h2
   . exact _dl qC hr h1
   . exact _dl qq hr h2
  have qt:=_p q0 kg (by omega) (by rw[h0];exact kf)
  exact k4 (q._rEW qt (by simp[q6];omega)
   (fun z hz=>by
    rcases _lc hz with rfl|qL
    . exact qc hr
    . rcases _mu (w z qL).1 with h1|h2
      . exact ql h1
      . exact qe h2)
   qu (fun z hz q9=>by
    rcases _lc hz with rfl|qL
    . exact _dl g q9 hr
    . rcases _mu (w z qL).1 with h1|h2
      . exact _dl q2 q9 h1
      . exact _dl l q9 h2)
   (by simpa using qp r hr)
   (by rw[_t r f (by omega),q1];exact k6 _ (d.2.2.2.1 _)))
 have qE:∀ s∈S,∀ t∈T,H.Adj s t:=by
  intro s hs t ht
  by_contra k7;have kc:Hᶜ.Adj s t:=⟨fun h=>_dl qs hs (h▸ht),k7⟩;obtain ⟨t',qo⟩:=_cp (by rw[_ce ht,ki];omega:0<(T.erase t).card);rw[_me0] at qo;rw[<- hT_img'] at qo;obtain ⟨j,_,hjt'⟩:=_mg qo.2;let r:=rC' j;have qA:r∈R:=hcC'.2.2.2.1 j;have kD:Hᶜ.Adj t' r:=hjt'▸hcC'.2.2.2.2.2.1 j
  obtain ⟨f,q0,q6,w,h0,q1⟩:=_B (G:=Hᶜ) (X:=R) (Y:=S) (k:=p - 2)
   (by omega) qC (by omega) (by omega) qA hs q7
  have qZ:t'∉f:=fun h=>by
   rcases _mu (w t' h) with h1|h2
   . exact _dl qq h1 (hjt'▸hcC'.2.2.2.2.1 j)
   . exact _dl qs h2 (hjt'▸hcC'.2.2.2.2.1 j)
  have qK:=_p q0 qZ (by omega) (by rw[h0];exact kD)
  have qV:t∉t'::f:=by
   simp only[_mc,_no];refine ⟨qo.1.symm,fun h=>?_⟩;rcases _mu (w t h) with h1|h2
   . exact _dl qq h1 ht
   . exact _dl qs h2 ht
  have qh:Hᶜ.Adj ((t'::f)[(t'::f).length - 1]'(by simp)) t:=by rw[_t t' f (by omega),q1];exact kc
  have qO:=_m qK qV (by simp) qh;have qd:((t'::f)++[t])[0]'(by simp)=t':=by simp
  have e:((t'::f)++[t])[((t'::f)++[t]).length - 1]'(by simp)=t :=
   _h _ _
  exact qP (q.swap._rEW (Q:=Q) qO (by simp[q6];omega)
   (fun z hz=>by
    rw[q._sW]
    rcases _la hz with h1|h2
    . rcases _lc h1 with rfl|qL
      . exact qe (hjt'▸hcC'.2.2.2.2.1 j)
      . rcases _mu (w z qL) with ha|hb
        . exact qc ha
        . exact ql hb
    . rw[List.mem_singleton.mp h2];exact qe ht)
   (by rw[q._sW];exact qu)
   (fun z hz q9=>by
    rcases _la hz with h1|h2
    . rcases _lc h1 with rfl|qL
      . exact _dl l q9 (hjt'▸hcC'.2.2.2.2.1 j)
      . rcases _mu (w z qL) with ha|hb
        . exact _dl g q9 ha
        . exact _dl q2 q9 hb
    . rw[List.mem_singleton.mp h2] at q9;exact _dl l q9 ht)
   (by rw[qd];exact qa t' (hjt'▸hcC'.2.2.2.2.1 j))
   (by rw[e];exact qF t ht))
 have ka:∀ t1∈T,∀ t2∈T,t1≠t2->H.Adj t1 t2:=by
  intro t1 kk t2 kJ kd
  by_contra k7;have kc:Hᶜ.Adj t1 t2:=⟨kd,k7⟩
  obtain ⟨t',qo⟩:=_cp
   (by rw[_ce (_mer ⟨kd.symm,kJ⟩),
    _ce kk,ki];omega:0<((T.erase t1).erase t2).card)
  rw[_me0,_me0] at qo;have q5:t'∈T:=qo.2.2;rw[<- hT_img'] at kJ q5;obtain ⟨j2,_,kt⟩:=_mg kJ;obtain ⟨j',_,hj'⟩:=_mg q5;let r:=rC' j2;have qA:r∈R:=hcC'.2.2.2.1 j2;have kz:Hᶜ.Adj t2 r:=kt▸hcC'.2.2.2.2.2.1 j2
  have hex_r':∃ r'∈R,r'≠r/\Hᶜ.Adj r' t':=by
   let rA:=rC' j';let rB:=rC' ⟨(j'.val+(p - 1) - 1)%(p - 1),_nl _ (by omega)⟩
   have hAB:rA≠rB:=fun h=>by
    have qx:=_cv (hcC'.2.1 h);dsimp only at qx
    by_cases kW : j'.val=0
    . rw[kW,_za,_nm (by omega)] at qx;omega
    . have kE:j'.val+(p - 1) - 1=(j'.val - 1)+(p - 1):=(by omega);rw[kE,_am,_nm (by omega)] at qx;omega
   have hAt':Hᶜ.Adj rA t':=(hj'▸hcC'.2.2.2.2.2.1 j').symm
   have hBt':Hᶜ.Adj rB t':=by
    have ha:=hcC'.2.2.2.2.2.2 ⟨(j'.val+(p - 1) - 1)%(p - 1),_nl _ (by omega)⟩
    have kM:(⟨((j'.val+(p - 1) - 1)%(p - 1)+1)%(p - 1),_nl _ (by omega)⟩:Fin (p - 1))=j':=by
     apply _fx;dsimp only
     rw[_mm,show j'.val+(p - 1) - 1+1=j'.val+(p - 1) by omega,
      _am,_nm j'.isLt]
    rw[kM,hj'] at ha;exact ha
   by_cases h1 : rA≠r
   . exact ⟨rA,hcC'.2.2.2.1 _,h1,hAt'⟩
   . exact ⟨rB,hcC'.2.2.2.1 _,fun h2=>hAB (by push Not at h1;exact h1.trans h2.symm),hBt'⟩
  obtain ⟨r',qg,ko,hr't'⟩:=hex_r'
  obtain ⟨f,q0,q6,w,_,_,_,h0,q1⟩:=_O (G:=Hᶜ) (X:=R) (Y:=S)
   (k:=p - 2) (by omega) qC (by omega) (by omega) qA qg ko.symm q7
  have k3:t2∉f:=fun h=>by
   rcases _mu (w t2 h) with h1|h2
   . exact _dl qq h1 (kt▸hcC'.2.2.2.2.1 j2)
   . exact _dl qs h2 (kt▸hcC'.2.2.2.2.1 j2)
  have qK:=_p q0 k3 (by omega) (by rw[h0];exact kz)
  have qR:t1∉t2::f:=by
   simp only[_mc,_no];refine ⟨kd,fun h=>?_⟩;rcases _mu (w t1 h) with h1|h2
   . exact _dl qq h1 kk
   . exact _dl qs h2 kk
  have qO:=_p qK qR (by simp) (by simpa using kc)
  have qJ:t'∉t1::t2::f:=by
   simp only[_mc,_no];refine ⟨qo.2.1,qo.1,fun h=>?_⟩;rcases _mu (w t' h) with h1|h2
   . exact _dl qq h1 (hj'▸hcC'.2.2.2.2.1 j')
   . exact _dl qs h2 (hj'▸hcC'.2.2.2.2.1 j')
  have qh:Hᶜ.Adj ((t1::t2::f)[(t1::t2::f).length - 1]'(by simp)) t':=by rw[_t t1 (t2::f) (by simp),_t t2 f (by omega),q1];exact hr't'
  have kX:=_m qO qJ (by simp) qh;have qd:((t1::t2::f)++[t'])[0]'(by simp)=t1:=by simp
  have e:((t1::t2::f)++[t'])[((t1::t2::f)++[t']).length - 1]'(by simp)=t' :=
   _h _ _
  exact qP (q.swap._rEW (Q:=Q) kX (by simp[q6];omega)
   (fun z hz=>by
    rw[q._sW]
    rcases _la hz with h1|h2
    . rcases _lc h1 with rfl|h1'
      . exact qe kk
      . rcases _lc h1' with rfl|qL
        . exact qe (kt▸hcC'.2.2.2.2.1 j2)
        . rcases _mu (w z qL) with ha|hb
          . exact qc ha
          . exact ql hb
    . rw[List.mem_singleton.mp h2];exact qe (hj'▸hcC'.2.2.2.2.1 j'))
   (by rw[q._sW];exact qu)
   (fun z hz q9=>by
    rcases _la hz with h1|h2
    . rcases _lc h1 with rfl|h1'
      . exact _dl l q9 kk
      . rcases _lc h1' with rfl|qL
        . exact _dl l q9 (kt▸hcC'.2.2.2.2.1 j2)
        . rcases _mu (w z qL) with ha|hb
          . exact _dl g q9 ha
          . exact _dl q2 q9 hb
    . rw[List.mem_singleton.mp h2] at q9;exact _dl l q9 (hj'▸hcC'.2.2.2.2.1 j'))
   (by rw[qd];exact qa t1 kk) (by rw[e];exact qF t' (hj'▸hcC'.2.2.2.2.1 j')))
 have kb:∀ s1∈S,∀ s2∈S,s1≠s2->H.Adj s1 s2:=by
  intro s1 kw s2 qS qW
  by_contra k7;have kc:Hᶜ.Adj s1 s2:=⟨qW,k7⟩;let t:=tC' ⟨0,by omega⟩;let r:=rC' ⟨0,by omega⟩;let t':=tC' ⟨1,by omega⟩;let r':=rC' ⟨1,by omega⟩;have qv:t∈T:=hcC'.2.2.2.2.1 _;have q5:t'∈T:=hcC'.2.2.2.2.1 _;have qA:r∈R:=hcC'.2.2.2.1 _;have qg:r'∈R:=hcC'.2.2.2.1 _;have hrr':r≠r':=fun h=>by have:=_cv (hcC'.2.1 h);dsimp only at this;omega
  have htt':t≠t':=fun h=>by have:=_cv (hcC'.2.2.1 h);dsimp only at this;omega
  have kY:Hᶜ.Adj t r:=hcC'.2.2.2.2.2.1 _;have hr't':Hᶜ.Adj r' t':=(hcC'.2.2.2.2.2.1 _).symm;obtain ⟨f,q0,q6,w,h0,q1⟩:=_B (G:=Hᶜ) (X:=R.erase r') (Y:=S.erase s2) (k:=p - 3) (by omega) (qC.mono (_es _ _) (_es _ _)) (by rw[_ce qg,ks];omega) (by rw[_ce qS,ky];omega) (_mer ⟨hrr',qA⟩) (_mer ⟨qW,kw⟩) (fun x hx y hy=>q7 x (_me hx).2 y (_me hy).2)
  have o:∀ z∈f,z∈R∪S/\z≠r'/\z≠s2:=fun z hz=>by
   rcases _mu (w z hz) with h1|h2
   . rw[_me0] at h1;exact ⟨_mul _ h1.2,h1.1,fun h=>_dl qC h1.2 (h▸qS)⟩
   . rw[_me0] at h2;exact ⟨_mur _ h2.2,fun h=>_dl qC (h▸qg) h2.2,h2.1⟩
  have k9:t∉f:=fun h=>by
   rcases _mu (o t h).1 with h1|h2
   . exact _dl qq h1 qv
   . exact _dl qs h2 qv
  have qK:=_p q0 k9 (by omega) (by rw[h0];exact kY)
  have q8:([s2,r',t']:List V).Nodup:=by
   simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];exact ⟨⟨fun h=>_dl qC (h.symm▸qg) qS,fun h=>_dl qs qS (h▸q5)⟩,fun h=>_dl qq qg (h▸q5)⟩
  have q4:_8 Hᶜ [s2,r',t']:=⟨q8,fun i hi=>by
   simp only[_l1,_l0] at hi;have kU:i<2:=by omega
   interval_cases i
   . exact (q7 r' qg s2 qS).symm
   . exact hr't'⟩
  have q3:∀ x∈t::f,x∉([s2,r',t']:List V):=by
   intro x hx qy;simp only[_mc,_mn0,_of] at qy;rcases _lc hx with rfl|km
   . rcases qy with h1|h2|h3
     . exact _dl qs (h1▸qS) qv
     . exact _dl qq (h2▸qg) qv
     . exact htt' h3
   . rcases qy with rfl|rfl|rfl
     . exact (o x km).2.2 rfl
     . exact (o r' km).2.1 rfl
     . rcases _mu (o t' km).1 with h1|h2
       . exact _dl qq h1 q5
       . exact _dl qs h2 q5
  have qh:Hᶜ.Adj ((t::f)[(t::f).length - 1]'(by simp)) ([s2,r',t'][0]'(by simp)):=by rw[_t t f (by omega),q1];exact kc
  have qO:=_j qK q4 q3 (by simp) (by simp) qh;have qd:((t::f)++[s2,r',t'])[0]'(by simp)=t:=(by simp);have e:((t::f)++[s2,r',t'])[((t::f)++[s2,r',t']).length - 1]'(by simp)=t':=by rw[_g (t::f) [s2,r',t'] (by simp)];rfl
  exact qP (q.swap._rEW (Q:=Q) qO (by simp[q6];omega)
   (fun z hz=>by
    rw[q._sW];rcases _la hz with h1|h2
    . rcases _lc h1 with rfl|h1'
      . exact qe qv
      . rcases _mu (o z h1').1 with ha|hb
        . exact qc ha
        . exact ql hb
    . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl|rfl
      . exact ql qS
      . exact qc qg
      . exact qe q5)
   (by rw[q._sW];exact qu)
   (fun z hz q9=>by
    rcases _la hz with h1|h2
    . rcases _lc h1 with rfl|h1'
      . exact _dl l q9 qv
      . rcases _mu (o z h1').1 with ha|hb
        . exact _dl g q9 ha
        . exact _dl q2 q9 hb
    . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl|rfl
      . exact _dl q2 q9 qS
      . exact _dl g q9 qg
      . exact _dl l q9 q5)
   (by rw[qd];exact qa t qv) (by rw[e];exact qF t' q5))
 have qw:∀ s∈S,Hᶜ.Adj q.ρr s:=by
  intro s hs;refine ⟨fun h=>q.hr_notW (h▸ql hs),fun kf=>?_⟩;rw[<- qI] at hs;obtain ⟨j,_,rfl⟩:=_mg hs;obtain ⟨f,q0,q6,w,h0,q1⟩:=_02 qs d j;obtain ⟨r0,qn⟩:=_cp (by omega:0<R.card)
  have k2:q.ρr∉f:=fun h=>by
   rcases _mu (w q.ρr h).1 with h1|h2
   . exact q.hr_notW (ql h1)
   . exact q.hr_notW (qe h2)
  have qK:=_p q0 k2 (by omega) (by rw[h0];exact kf)
  have qN:([a0,r0]:List V).Nodup:=by
   have hne:a0≠r0:=fun h=>_dl q._dAW qi (h▸qc qn);simp[hne]
  have qz:_8 H [a0,r0]:=⟨qN,fun i hi=>by
   simp only[_l1,_l0] at hi;have kr:i=0:=by omega
   subst kr;exact (kS r0 qn a0 qi).symm⟩
  have k1:∀ x∈q.ρr::f,x∉([a0,r0]:List V):=by
   intro x hx qy;simp only[_mc,_mn0,_of] at qy;rcases _lc hx with rfl|km
   . rcases qy with rfl|rfl
     . exact q.hr_notA qi
     . exact q.hr_notW (qc qn)
   . rcases qy with rfl|rfl
     . rcases _mu (w x km).1 with h1|h2
       . exact _dl q._dAW qi (ql h1)
       . exact _dl q._dAW qi (qe h2)
     . rcases _mu (w x km).1 with h1|h2
       . exact _dl qC qn h1
       . exact _dl qq qn h2
  have qh:H.Adj ((q.ρr::f)[(q.ρr::f).length - 1]'(by simp)) ([a0,r0][0]'(by simp)):=by rw[_t q.ρr f (by omega),q1];exact kx _ (d.2.2.2.1 _) a0 qi
  have qO:=_j qK qz k1 (by simp) (by simp) qh;have qd:((q.ρr::f)++[a0,r0])[0]'(by simp)=q.ρr:=(by simp);have e:((q.ρr::f)++[a0,r0])[((q.ρr::f)++[a0,r0]).length - 1]'(by simp)=r0:=by rw[_g (q.ρr::f) [a0,r0] (by simp)];rfl
  let L0:=q.A.erase a0;let L1:=_2 H Q r0
  exact k4 (_e (by omega) qO (by simp[q6];omega) (L0:=L0) (L1:=L1) (by rw[_ce qi,q.hAcard];omega) (qp r0 qn) (q._dAW.mono (_es _ _) (_st _4 qu))
   (fun z hz qH=>by
    have qj:=(_me qH).2;rcases _la hz with h1|h2
    . rcases _lc h1 with rfl|h1'
      . exact q.hr_notA qj
      . rcases _mu (w z h1').1 with ha|hb
        . exact _dl q._dAW qj (ql ha)
        . exact _dl q._dAW qj (qe hb)
    . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl
      . exact (_me qH).1 rfl
      . exact _dl q._dAW qj (qc qn))
   (fun z hz qH=>by
    have qk:z∈Q:=_4 qH;rcases _la hz with h1|h2
    . rcases _lc h1 with rfl|h1'
      . exact q.hr_notW (qu qk)
      . rcases _mu (w z h1').1 with ha|hb
        . exact _dl q2 qk ha
        . exact _dl l qk hb
    . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl
      . exact _dl q._dAW qi (qu qk)
      . exact _dl g qk qn)
   (fun z hz=>by rw[qd];exact q.hA_red z (_me hz).2)
   (fun z hz=>by rw[e];exact (_1.mp hz).2))
 have qG:∀ r∈R,H.Adj q.ρr r:=by
  intro r hr
  by_contra k7;have kc:Hᶜ.Adj q.ρr r:=⟨fun h=>q.hr_notW (h▸qc hr),k7⟩;rw[<- hR_img'] at hr;obtain ⟨j,_,rfl⟩:=_mg hr;let t:=tC' j;let j1:Fin (p - 1):=⟨(j.val+1)%(p - 1),_nl _ (by omega)⟩;let r':=rC' j1;let t':=tC' j1
  have kn:j≠j1:=fun h=>by
   have qx:=_cv h;dsimp only[j1] at qx
   by_cases kK : j.val+1<p - 1
   . rw[_nm kK] at qx;omega
   . rw[show j.val+1=p - 1 by omega,_ms0] at qx;omega
  have hrr':rC' j≠r':=fun h=>kn (hcC'.2.1 h);have htt':t≠t':=fun h=>kn (hcC'.2.2.1 h);have qv:t∈T:=hcC'.2.2.2.2.1 j;have q5:t'∈T:=hcC'.2.2.2.2.1 j1;have qA:rC' j∈R:=hcC'.2.2.2.1 j;have qg:r'∈R:=hcC'.2.2.2.1 j1;obtain ⟨s0,kO⟩:=_cp (by omega:0<S.card)
  obtain ⟨f,q0,q6,w,h0,q1⟩:=_B (G:=Hᶜ) (X:=S) (Y:=R.erase (rC' j)) (k:=p - 3) (by omega) (qC.symm.mono le_rfl (_es _ _)) (by omega) (by rw[_ce qA,ks];omega)
   kO (_mer ⟨hrr'.symm,qg⟩)
   (fun x hx y hy=>(q7 y (_me hy).2 x hx).symm)
  have o:∀ z∈f,z∈R∪S/\z≠rC' j:=fun z hz=>by
   rcases _mu (w z hz) with h1|h2
   . exact ⟨_mur _ h1,fun h=>_dl qC (h▸qA) h1⟩
   . rw[_me0] at h2;exact ⟨_mul _ h2.2,h2.1⟩
  have qm:([t,rC' j,q.ρr]:List V).Nodup:=by
   simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];exact ⟨⟨fun h=>_dl qq qA (h.symm▸qv),fun h=>q.hr_notW (h.symm▸qe qv)⟩,fun h=>q.hr_notW (h.symm▸qc qA)⟩
  have qf:_8 Hᶜ [t,rC' j,q.ρr]:=⟨qm,fun i hi=>by
   simp only[_l1,_l0] at hi;have kU:i<2:=by omega
   interval_cases i
   . exact hcC'.2.2.2.2.2.1 j
   . exact kc.symm⟩
  have qb:∀ x∈([t,rC' j,q.ρr]:List V),x∉f:=by
   intro x hx kl;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl
   . rcases _mu (o t kl).1 with h1|h2
     . exact _dl qq h1 qv
     . exact _dl qs h2 qv
   . exact (o _ kl).2 rfl
   . rcases _mu (o q.ρr kl).1 with h1|h2
     . exact q.hr_notW (qc h1)
     . exact q.hr_notW (ql h2)
  have qK:=_j qf q0 qb (by simp) (by omega) (by rw[h0];exact qw s0 kO)
  have q8:([t',a0,q.ρb]:List V).Nodup:=by
   simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];exact ⟨⟨fun h=>_dl q._dAW qi (h▸qe q5),fun h=>q.hb_notW (h.symm▸qe q5)⟩,fun h=>q.hb_notA (h▸qi)⟩
  have q4:_8 Hᶜ [t',a0,q.ρb]:=⟨q8,fun i hi=>by
   simp only[_l1,_l0] at hi;have kU:i<2:=by omega
   interval_cases i
   . exact kV t' q5 a0 qi
   . exact (q.hA_blue a0 qi).symm⟩
  have q3:∀ x∈[t,rC' j,q.ρr]++f,x∉([t',a0,q.ρb]:List V):=by
   intro x hx qy;simp only[_mc,_mn0,_of] at qy;rcases _la hx with h1|h2
   . simp only[_mc,_mn0,_of] at h1;rcases h1 with rfl|rfl|rfl<;>rcases qy with kB|kC|kF
     . exact htt' kB
     . exact _dl q._dAW (kC▸qi) (qe qv)
     . exact q.hb_notW (kF▸qe qv)
     . exact _dl qq qA (kB▸q5)
     . exact _dl q._dAW (kC▸qi) (qc qA)
     . exact q.hb_notW (kF▸qc qA)
     . exact q.hr_notW (kB▸qe q5)
     . exact q.hr_notA (kC▸qi)
     . exact q.hne kF
   . rcases qy with rfl|rfl|rfl
     . rcases _mu (o t' h2).1 with ha|hb
       . exact _dl qq ha q5
       . exact _dl qs hb q5
     . rcases _mu (o x h2).1 with ha|hb
       . exact _dl q._dAW qi (qc ha)
       . exact _dl q._dAW qi (ql hb)
     . rcases _mu (o q.ρb h2).1 with ha|hb
       . exact q.hb_notW (qc ha)
       . exact q.hb_notW (ql hb)
  have qB:Hᶜ.Adj (([t,rC' j,q.ρr]++f)[([t,rC' j,q.ρr]++f).length - 1]'(by simp))
   ([t',a0,q.ρb][0]'(by simp)):=by
   rw[_g [t,rC' j,q.ρr] f (by omega),q1];exact (hcC'.2.2.2.2.2.1 j1).symm
  have qO:=_j qK q4 q3 (by simp) (by simp) qB;have qd:(([t,rC' j,q.ρr]++f)++[t',a0,q.ρb])[0]'(by simp)=t:=(by simp);have e:(([t,rC' j,q.ρr]++f)++[t',a0,q.ρb])[(([t,rC' j,q.ρr]++f)++[t',a0,q.ρb]).length - 1]'(by simp)=q.ρb:=by rw[_g ([t,rC' j,q.ρr]++f) [t',a0,q.ρb] (by simp)];rfl
  let L0:=_2 Hᶜ Q t;let L1:=q.A.erase a0
  have kp:_E Hᶜ m n p:=_e (by omega) qO (by simp[q6];omega) (L0:=L0) (L1:=L1) (qa t qv) (by rw[_ce qi,q.hAcard];omega) (q._dAW.symm.mono (_st _4 qu) (_es _ _))
   (fun z hz qH=>by
    have qk:z∈Q:=_4 qH;rcases _la hz with h1|h2
    . rcases _la h1 with qD|k5
      . simp only[_mc,_mn0,_of] at qD;rcases qD with rfl|rfl|rfl
        . exact _dl l qk qv
        . exact _dl g qk qA
        . exact q.hr_notW (qu qk)
      . rcases _mu (o z k5).1 with ha|hb
        . exact _dl g qk ha
        . exact _dl q2 qk hb
    . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl|rfl
      . exact _dl l qk q5
      . exact _dl q._dAW qi (qu qk)
      . exact q.hb_notW (qu qk))
   (fun z hz qH=>by
    have qj:=(_me qH).2;rcases _la hz with h1|h2
    . rcases _la h1 with qD|k5
      . simp only[_mc,_mn0,_of] at qD;rcases qD with rfl|rfl|rfl
        . exact _dl q._dAW qj (qe qv)
        . exact _dl q._dAW qj (qc qA)
        . exact q.hr_notA qj
      . rcases _mu (o z k5).1 with ha|hb
        . exact _dl q._dAW qj (qc ha)
        . exact _dl q._dAW qj (ql hb)
    . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl|rfl
      . exact _dl q._dAW qj (qe q5)
      . exact (_me qH).1 rfl
      . exact q.hb_notA qj)
   (fun z hz=>by rw[qd];exact (_1.mp hz).2)
   (fun z hz=>by rw[e];exact q.hA_blue z (_me hz).2)
  exact qP kp.swap_nm
 have qY:∀ x∈S∪T,∀ y∈S∪T,x≠y->H.Adj x y:=fun x hx y hy hne=>by
  rcases _mu hx with kP|kT<;>rcases _mu hy with kQ|kR
  . exact kb x kP y kQ hne
  . exact qE x kP y kR
  . exact (qE y kQ x kT).symm
  . exact ka x kT y kR hne
 obtain ⟨r0,qn⟩:=_cp (by omega:0<R.card);obtain ⟨s1,kw,s2,qS,qW⟩:=_3 (by omega:2<=S.card);obtain ⟨a1,k0,a2,qU,kq⟩:=_3 (by have:=q.hAcard;have:=q.hm;have:=q.hmn;omega:2<=q.A.card)
 obtain ⟨f,q0,q6,w,h0,q1⟩:=_0z (G:=H) (Q:=S∪T) (L:=2*p - 4) (by omega) (by rw[_cud qs,ky,ki];omega)
  (_mul T kw) (_mul T qS) qW qY
 have qm:([r0,a1]:List V).Nodup:=by
  have hne:r0≠a1:=fun h=>_dl q._dAW k0 (h▸qc qn);simp[hne]
 have qf:_8 H [r0,a1]:=⟨qm,fun i hi=>by
  simp only[_l1,_l0] at hi;have kr:i=0:=(by omega);subst kr
  exact kS r0 qn a1 k0⟩
 have qb:∀ x∈([r0,a1]:List V),x∉f:=fun x hx kl=>by
  simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl
  . rcases _mu (w x kl) with h1|h2
    . exact _dl qC qn h1
    . exact _dl qq qn h2
  . rcases _mu (w x kl) with h1|h2
    . exact _dl q._dAW k0 (ql h1)
    . exact _dl q._dAW k0 (qe h2)
 have qK:=_j qf q0 qb (by simp) (by omega) (by rw[h0];exact (kx s1 kw a1 k0).symm)
 have q8:([a2,q.ρr]:List V).Nodup:=by
  have hne:a2≠q.ρr:=fun h=>q.hr_notA (h▸qU);simp[hne]
 have q4:_8 H [a2,q.ρr]:=⟨q8,fun i hi=>by
  simp only[_l1,_l0] at hi;have kr:i=0:=(by omega);subst kr
  exact (q.hA_red a2 qU).symm⟩
 have q3:∀ x∈[r0,a1]++f,x∉([a2,q.ρr]:List V):=fun x hx qy=>by
  simp only[_mc,_mn0,_of] at qy;rcases _la hx with h1|h2
  . simp only[_mc,_mn0,_of] at h1;rcases h1 with rfl|rfl<;>rcases qy with rfl|rfl
    . exact _dl q._dAW qU (qc qn)
    . exact q.hr_notW (qc qn)
    . exact kq rfl
    . exact q.hr_notA k0
  . rcases qy with rfl|rfl
    . rcases _mu (w x h2) with ha|hb
      . exact _dl q._dAW qU (ql ha)
      . exact _dl q._dAW qU (qe hb)
    . rcases _mu (w q.ρr h2) with ha|hb
      . exact q.hr_notW (ql ha)
      . exact q.hr_notW (qe hb)
 have qB:H.Adj (([r0,a1]++f)[([r0,a1]++f).length - 1]'(by simp)) ([a2,q.ρr][0]'(by simp)):=by rw[_g [r0,a1] f (by omega),q1];exact kx s2 qS a2 qU
 have qO:=_j qK q4 q3 (by simp) (by simp) qB;have qd:(([r0,a1]++f)++[a2,q.ρr])[0]'(by simp)=r0:=(by simp);have e:(([r0,a1]++f)++[a2,q.ρr])[(([r0,a1]++f)++[a2,q.ρr]).length - 1]'(by simp)=q.ρr:=by rw[_g ([r0,a1]++f) [a2,q.ρr] (by simp)];rfl
 let L0:=_2 H Q r0;let L1:=((q.A.erase a1).erase a2)∪(R.erase r0)
 have qM:Disjoint ((q.A.erase a1).erase a2) (R.erase r0) :=
  q._dAW.mono (_st (_es _ _) (_es _ _)) (_st (_es _ _) qc)
 have qX:n<=L1.card:=by rw[_cud qM,_ce (_mer ⟨kq.symm,qU⟩),_ce k0,_ce qn,q.hAcard,ks];omega
 have kv:_E H m n p:=_e (by omega) qO (by simp[q6];omega)
  (L0:=L0) (L1:=L1) (qp r0 qn) qX
  (Finset.disjoint_union_right.mpr ⟨q._dAW.symm.mono (_st _4 qu) (_st (_es _ _) (_es _ _)),g.mono _4 (_es _ _)⟩)
  (fun z hz qH=>by
   have qk:z∈Q:=_4 qH;rcases _la hz with h1|h2
   . rcases _la h1 with qD|k5
     . simp only[_mc,_mn0,_of] at qD;rcases qD with rfl|rfl
       . exact _dl g qk qn
       . exact _dl q._dAW k0 (qu qk)
     . rcases _mu (w z k5) with ha|hb
       . exact _dl q2 qk ha
       . exact _dl l qk hb
   . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl
     . exact _dl q._dAW qU (qu qk)
     . exact q.hr_notW (qu qk))
  (fun z hz qH=>by
   rcases _mu qH with hzA'|hzR'
   . have qj:=(_me (_me hzA').2).2;rcases _la hz with h1|h2
     . rcases _la h1 with qD|k5
       . simp only[_mc,_mn0,_of] at qD;rcases qD with rfl|rfl
         . exact _dl q._dAW qj (qc qn)
         . exact (_me (_me hzA').2).1 rfl
       . rcases _mu (w z k5) with ha|hb
         . exact _dl q._dAW qj (ql ha)
         . exact _dl q._dAW qj (qe hb)
     . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl
       . exact (_me hzA').1 rfl
       . exact q.hr_notA qj
   . have qT:=(_me hzR').2;rcases _la hz with h1|h2
     . rcases _la h1 with qD|k5
       . simp only[_mc,_mn0,_of] at qD;rcases qD with rfl|rfl
         . exact (_me hzR').1 rfl
         . exact _dl q._dAW k0 (qc qT)
       . rcases _mu (w z k5) with ha|hb
         . exact _dl qC qT ha
         . exact _dl qq qT hb
     . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl
       . exact _dl q._dAW qU (qc qT)
       . exact q.hr_notW (qc qT))
  (fun z hz=>by rw[qd];exact (_1.mp hz).2)
  (fun z hz=>by
   rw[e];rcases _mu hz with hzA'|hzR'
   . exact q.hA_red z (_me (_me hzA').2).2
   . exact qG z (_me hzR').2)
 exact k4 kv.swap_nm
lemma _pS (r:_PS H n m p) {X Y:_F V} (qn:X⊆r.W) (qg:Y⊆r.W) (qm:Disjoint X Y) (qt:X.card=p - 1) (qd:Y.card=p - 1) (qa:X⊆r.WR) (hC:_9 H X Y (p - 1)) : _M H n m p \/ ∃ Z:_F V,Z⊆r.W \ (X∪Y)/\Z.card=p - 1 /\ _9 Hᶜ Y Z (p - 1)/\(∀ z∈Z,∀ a∈r.A,H.Adj z a):=by
 by_cases q1 : _M H n m p
 . exact Or.inl q1
 right;have qi:¬ _E H n m p:=fun h=>q1 (Or.inl h);have qj:¬ _E Hᶜ n m p:=fun h=>q1 (Or.inr h);have qw:=r.hp;obtain ⟨xC,yC,qc⟩:=hC
 have q6:univ.image yC=Y :=
  _eqc (_isi fun i _=>qc.2.2.2.2.1 i) (by rw[_cii _ qc.2.2.1,_cfn,qd])
 let U:=r.W \ (X∪Y);have q7:U⊆r.W:=_ss
 have qh:2*m+p - 2<=U.card:=by
  have ql:X∪Y⊆r.W:=_us qn qg;have hs:=_csd ql;have hu:(X∪Y).card=2*p - 2:=by rw[_cud qm,qt,qd];omega
  have hW:=r._W2;change U.card+(X∪Y).card=r.W.card at hs;omega
 have q:Disjoint Y U:=_dlr fun _ hy hu =>
  (_ms hu).2 (_mur _ hy)
 have l:∀ y∈Y,U.card - (m - 1)<=_0 Hᶜ U y:=by
  intro y hy;have qq:=_5 (G:=H) (S:=U) (_dl q hy)
  by_contra qv;have q8:m<=_0 H U y:=(by omega);rw[<- q6] at hy;obtain ⟨j,_,rfl⟩:=_mg hy;obtain ⟨ps,q2,qk,q0,h0,_,d⟩:=_D qm qc j
  exact qi (r._rEW q2 (by omega)
   (fun z hz=>by
    rcases _mu (q0 z hz) with h1|h2
    . exact qn h1
    . exact qg h2)
   q7 (fun z hz qr=>(_ms qr).2 (q0 z hz))
   (by rw[h0];exact q8) (by rw[d];exact qa (qc.2.2.2.1 _)))
 set k0:=U.card - (m - 1)
 have q5:=_Q Hᶜ (X:=Y) (Y:=U) (k:=k0)
  (by omega) (by have:=r.hm;omega) (by have:=r.hm;omega) l
 rw[qd] at q5;obtain ⟨yB,zB,g⟩:=q5;let Z:=univ.image zB;have q9:Z⊆U:=_isi fun i _=>g.2.2.2.2.1 i;have qs:Z.card=p - 1:=by rw[_cii _ g.2.2.1,_cfn]
 have hC':_9 Hᶜ Y Z (p - 1) :=
  ⟨yB,zB,g.1,g.2.1,g.2.2.1,g.2.2.2.1,fun i=>_mgo zB (_mv i),g.2.2.2.2.2.1,g.2.2.2.2.2.2⟩
 have q4:∀ z∈Z,∀ a∈r.A,H.Adj z a:=by
  intro z hz a ha
  by_contra qo;have qu:Hᶜ.Adj z a:=⟨fun h=>_dl r._dAW ha (h▸q7 (q9 hz)),qo⟩;have o:z∈r.swap.WR:=by rw[r._sR];exact _mfr ⟨q7 (q9 hz),a,ha,qu⟩
  obtain ⟨j,_,rfl⟩:=_mg hz;have f:Disjoint Y Z:=q.mono le_rfl q9
  have hcB':_l Hᶜ Y Z (p - 1) yB zB :=
   ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,fun i=>_mgo zB (_mv i),g.2.2.2.2.2.1,g.2.2.2.2.2.2⟩
  have qf:=hcB'.symm
  obtain ⟨ps,q2,qk,q0,h0,_,d⟩:=_D f.symm qf
   ⟨(p - 1 - 1 - j.val+1)%(p - 1),_nl _ (by omega)⟩
  have qp:ps[0]'(by omega)∈Y:=by rw[h0];exact g.2.2.2.1 _
  have e:ps[ps.length - 1]'(by omega)=zB j:=by
   rw[d];dsimp only;congr 1;apply _fx;dsimp only
   have qb:(p - 1 - 1 - j.val+1)%(p - 1)+(p - 1) - 1 =
    ((p - 1 - 1 - j.val+1)%(p - 1)+(p - 2)):=by omega
   have h1:(((p - 1 - 1 - j.val+1)%(p - 1)+(p - 1) - 1)%(p - 1))=p - 1 - 1 - j.val:=by
    rw[qb,_mm,
     show p - 1 - 1 - j.val+1+(p - 2)=(p - 1 - 1 - j.val)+(p - 1) by omega,
     _am,_nm (by omega)]
   rw[h1];omega
  have q3:m<=_0 Hᶜ (U \ Z) (ps[0]'(by omega)):=by
   have h1:=_q (G:=Hᶜ) (S:=U) (T:=Z) (u:=ps[0]'(by omega));have h2:=l _ qp;omega
  exact qj (r.swap._rEW q2 (by omega)
   (fun w hw=>by
    rw[r._sW];rcases _mu (q0 w hw) with h1|h2
    . exact q7 (q9 h1)
    . exact qg h2)
   (by rw[r._sW];exact _st _ss q7)
   (fun w hw qe=>by
    rw[_ms2] at qe
    rcases _mu (q0 w hw) with h1|h2
    . exact qe.2 h1
    . exact _dl q h2 qe.1)
   q3 (by rw[e];exact o))
 exact ⟨Z,q9,qs,hC',q4⟩
lemma lemma6 (q:_PS H n m p) (qE:2*p - 2<=q.WR.card) (qt:2*p - 2<=q.WB.card) : _M H n m p:=by
 have qG:=q.hp;have qF:4*p - 4<=q.W.card:=by have:=q._W2;have:=q.hmp;omega
 have e:∃ ZR ZB:_F V,ZR⊆q.WR/\ZB⊆q.WB/\Disjoint ZR ZB /\
  ZR.card=2*p - 2/\ZB.card=2*p - 2:=by
  by_cases h1 : 2*p - 2<=(q.WR \ q.WB).card
  . obtain ⟨ZR,q0,q2⟩:=_esc h1;obtain ⟨ZB,z,o⟩:=_esc qt;exact ⟨ZR,ZB,_st q0 _ss,z,_dlr fun _ qe qd=>(_ms (q0 qe)).2 (z qd),q2,o⟩
  . obtain ⟨E,q3,q6⟩:=_esc
     (by
      have q7:q.WR \ q.WB⊆q.WR:=_ss
      have hs:=_csd q7
      omega:(2*p - 2) - (q.WR \ q.WB).card<=(q.WR \ (q.WR \ q.WB)).card)
    let ZR:=(q.WR \ q.WB)∪E;have r:ZR⊆q.WR:=_us _ss (_st q3 _ss);have q1:ZR.card=2*p - 2:=by rw[_cud (_dlr fun _ h1' h2'=>(_ms (q3 h2')).2 h1'),q6];omega
    have l:q.W \ ZR⊆q.WB:=fun w hw=>by
     rw[_ms2] at hw;have hw':=q._Wub▸hw.1;rcases _mu hw' with qu|qv
     . by_contra qz;exact hw.2 (_mul _ (_msr ⟨qu,qz⟩))
     . exact qv
    have f:2*p - 2<=(q.W \ ZR).card:=by
     have q7:ZR⊆q.W:=_st r (_fs _ _);have hs:=_csd q7;omega
    obtain ⟨ZB,z,o⟩:=_esc f;exact ⟨ZR,ZB,r,_st z l,_dlr fun _ qe qd=>(_ms (z qd)).2 qe,q1,o⟩
 obtain ⟨ZR,ZB,r,d,g,qx,qB⟩:=e;have qf:=_0e H (A:=ZR) (B:=ZB) (k:=p - 1) (by omega) g (by omega) (by omega)
 suffices qa:∀ {H':_G V} (c:_PS H' n m p) {ZR ZB:_F V},
  ZR⊆c.WR->ZB⊆c.WB->Disjoint ZR ZB->_9 H' ZR ZB (p - 1)->_M H' n m p by
  rcases qf with hR|hB
  . exact qa q r d g hR
  .
   have hB':_9 Hᶜ ZB ZR (p - 1):=hB.symm;exact (qa q.swap (by rw[q._sR];exact d) (by rw[q._sB];exact r) g.symm hB').of_compl
 intro H' c ZR' ZB' hZR' hZB' hdisj' ⟨x0,y0,hc0⟩;let X:=univ.image x0;let Y:=univ.image y0;have q4:X⊆c.WR:=_isi fun i _=>hZR' (hc0.2.2.2.1 i);have q5:Y⊆c.WB:=_isi fun i _=>hZB' (hc0.2.2.2.2.1 i);have qC:X⊆c.W:=_st q4 (_fs _ _);have ql:Y⊆c.W:=_st q5 (_fs _ _);have qo:Disjoint X Y:=hdisj'.mono (_isi fun i _=>hc0.2.2.2.1 i) (_isi fun i _=>hc0.2.2.2.2.1 i);have qy:X.card=p - 1:=(by rw[_cii _ hc0.2.1,_cfn]);have qm:Y.card=p - 1:=by rw[_cii _ hc0.2.2.1,_cfn]
 have hQ:_9 H' X Y (p - 1) :=
  ⟨x0,y0,hc0.1,hc0.2.1,hc0.2.2.1,fun i=>_mgo x0 (_mv i),fun i=>_mgo y0 (_mv i),hc0.2.2.2.2.2.1,hc0.2.2.2.2.2.2⟩
 rcases c._pS qC ql qo qy qm q4 hQ with h|⟨S,qk,qg,hQ',qj⟩
 . exact h
 have qb:S⊆c.W:=_st qk _ss;have qD:Disjoint Y S:=_dlr fun _ hy hs=>(_ms (qk hs)).2 (_mur _ hy)
 rcases c.swap._pS (by rw[c._sW];exact ql) (by rw[c._sW];exact qb) qD qm qg
  (by rw[c._sR];exact q5) hQ' with h|⟨T,hTU,hTc,hC_cc,hTA_cc⟩
 . exact h.of_compl
 have qh:T⊆c.W:=by rw[c._sW] at hTU;exact _st hTU _ss
 have qi:Disjoint S T:=_dlr fun _ hs ht=>(_ms (hTU ht)).2 (_mur _ hs)
 have hC:_9 H' S T (p - 1):=by
  rcases hC_cc with ⟨x,y,h1,h2,h3,h4,h5,e1,e2⟩
  exact ⟨x,y,h1,h2,h3,h4,h5,fun i=>by simpa[compl_compl] using e1 i,
   fun i=>by simpa[compl_compl] using e2 i⟩
 have qA:∀ t∈T,∀ a∈c.A,H'ᶜ.Adj t a:=hTA_cc;obtain ⟨a0,qn⟩:=_cp (by have:=c.hAcard;omega:0<c.A.card);have q9:S⊆c.WR:=fun s hs=>_mfr ⟨qb hs,a0,qn,qj s hs a0 qn⟩;rcases c._pS qb qh qi qg hTc q9 hC with h|⟨R,qc,qs,q8,qr⟩
 . exact h
 have qq:R⊆c.W:=_st qc _ss;have qp:Disjoint R S:=_dlr fun _ hr hs=>(_ms (qc hr)).2 (_mul _ hs);have qw:Disjoint R T:=_dlr fun _ hr ht=>(_ms (qc hr)).2 (_mur _ ht);exact c.lemma5 qq qb qh qp qw qi qs qg hTc qr qj qA hC q8.symm
end _PS
end PolarCore
section PolarCases
variable {V:Type*} [Fintype V]
namespace _PS
variable {H:_G V} {n m p:ℕ}
lemma lemma7 (o:_PS H n m p) (hn:p - 1<=n) (qY:o.WB.card<=p - 3) : _M H n m p:=by
 have k0:=o.hp;have k1:=o.hm;set k:=(p - 3) - o.WB.card;have qS:o.WB.card=p - 3 - k:=(by omega);let U:=insert o.ρr o.W';have hhr_notW':o.ρr∉o.W':=fun h=>o.hr_notW (_ms h).1
 have q8:o.W'.card=o.W.card - o.WB.card:=by
  have hs:=_csd (_fs (fun w=>∃ a∈o.A,Hᶜ.Adj w a) o.W);change o.W'.card+o.WB.card=o.W.card at hs;omega
 have qG:n+p+k<=U.card:=by rw[_cin hhr_notW',q8];have:=o._W1;omega
 have qD:2*m+2*p+k<=U.card:=by rw[_cin hhr_notW',q8];have:=o._W2;omega
 have q:Disjoint o.A U :=
  Finset.disjoint_insert_right.mpr ⟨o.hr_notA,o._dAW.mono le_rfl _ss⟩
 have g:∀ u∈U,∀ a∈o.A,H.Adj u a:=fun u hu a ha=>by
  rcases _mi hu with rfl|hu'
  . exact o.hA_red a ha
  . exact o._wA hu' ha
 by_cases qL : m+p - 1<=n
 . exact Or.inl (_N (by omega) q.symm (by omega) (by rw[o.hAcard];omega) g)
 have qT:n+m+p+k+2<=U.card:=by omega
 by_cases qm : ∃ w1∈U,∃ w2∈U,H.Adj w1 w2
 . rcases qm with ⟨w1,qg,w2,qp,qt⟩;have q2:w1≠w2:=H.ne_of_adj qt;obtain ⟨A',l,qv⟩:=_esc (by rw[o.hAcard];omega:p<=o.A.card)
   obtain ⟨Wsub,d,q5⟩:=_esc
    (by rw[_ce (_mer ⟨q2.symm,qp⟩),
     _ce qg];omega:p - 2<=((U.erase w1).erase w2).card)
   let eA:Fin p ≃ A':=_fi qv;let eW:Fin (p - 2) ≃ Wsub:=_fi q5
   let P:Fin (2*p)->V:=fun r =>
    if h0:r.val=0 then (eA ⟨0,by omega⟩).1
    else if h1:r.val=1 then w1
    else if h2:r.val=2 then w2
    else if r.val%2=1 then (eA ⟨r.val/2,by omega⟩).1
    else (eW ⟨r.val/2 - 2,by omega⟩).1
   have qE:Injective P:=fun i j qb=>by
    dsimp only[P] at qb
    split_ifs at qb<;>first
     |exact _fx (by omega)
     |exact _fe (q2 qb)|exact _fe (q2 qb.symm)
     |exact _fe (_dl q (l (eA _).2) (qb▸qg))
     |exact _fe (_dl q (l (eA _).2) (qb.symm▸qg))
     |exact _fe (_dl q (l (eA _).2) (qb▸qp))
     |exact _fe (_dl q (l (eA _).2) (qb.symm▸qp))
     |exact _fe (_dl q (l (eA _).2)
      (qb▸(_me (_me (d (eW _).2)).2).2))
     |exact _fe (_dl q (l (eA _).2)
      (qb.symm▸(_me (_me (d (eW _).2)).2).2))
     |exact _fe ((_me (_me (d (eW _).2)).2).1 qb.symm)
     |exact _fe ((_me (_me (d (eW _).2)).2).1 qb)
     |exact _fe ((_me (d (eW _).2)).1 qb.symm)
     |exact _fe ((_me (d (eW _).2)).1 qb)
     |(have:=_cv (eA.injective (_sx qb));dsimp only at this;exact _fx (by omega))
     |(have:=_cv (eW.injective (_sx qb));dsimp only at this;exact _fx (by omega))
   let qe:=insert w1 (insert w2 Wsub);have qc:qe⊆U:=_is qg (_is qp (_st d (_st (_es _ _) (_es _ _))))
   have qx:qe.card=p:=by
    rw[_cin (fun h=>by
     rcases _mi h with h1|h2
     . exact q2 h1
     . exact (_me (_me (d h2)).2).1 rfl),
     _cin (fun h=>(_me (d h)).1 rfl),q5];omega
   let Urem:=U \ qe
   have qy:n+m<=Urem.card:=by
    have hs:=_csd qc;change Urem.card+qe.card=U.card at hs;omega
   obtain ⟨L0,qd,qH⟩:=_esc (by omega:n<=Urem.card);let L1:=Urem \ L0
   have qs:m<=L1.card:=by
    have hs:=_csd qd;change L1.card+L0.card=Urem.card at hs;omega
   have q7:∀ i:Fin (2*p),P i∉Urem:=fun i qN=>by
    have hU':=_ms qN;dsimp only[P] at hU'
    split_ifs at hU'
    . exact _dl q (l (eA _).2) hU'.1
    . exact hU'.2 (_mis _ _)
    . exact hU'.2 (_mio (_mis _ _))
    . exact _dl q (l (eA _).2) hU'.1
    . exact hU'.2 (_mio (_mio (eW _).2))
   refine Or.inl ⟨by omega,P,L0,L1,qE,?_,by omega,qs,
    _dlr fun _ h1 h2=>(_ms h2).2 h1,
    fun i h=>q7 i (qd h),fun i h=>q7 i (_ms h).1,?_,?_⟩
   . intro i hi;dsimp only[P]
     by_cases h0 : i=0
     . subst h0;simp;exact (g w1 qg _ (l (eA _).2)).symm
     . by_cases h1 : i=1
       . subst h1;simp;exact qt
       . by_cases h2 : i=2
         . subst h2;simp;exact g w2 qp _ (l (eA _).2)
         . rw[_dn h0,_dn h1,_dn h2,_dn (by omega),_dn (by omega),_dn (by omega)]
           by_cases ho : i%2=1
           . rw[_ip ho,_in (by omega)];exact (g _ (_me (_me (d (eW _).2)).2).2 _ (l (eA _).2)).symm
           . rw[_in ho,_ip (by omega)];exact g _ (_me (_me (d (eW _).2)).2).2 _ (l (eA _).2)
   . intro x hx;dsimp only[P];rw[_dp rfl];exact (g x (_ms (qd hx)).1 _ (l (eA _).2)).symm
   . intro x hx;dsimp only[P];rw[_dn (by omega),_dn (by omega),_dn (by omega),_ip (by omega)];exact (g x (_ms (_ms hx).1).1 _ (l (eA _).2)).symm
 push Not at qm;have q1:∀ x∈U,∀ y∈U,x≠y->Hᶜ.Adj x y:=fun x hx y hy hne=>⟨hne,qm x hx y hy⟩
 by_cases q4 : ∃ w∈U,Hᶜ.Adj o.ρb w
 . rcases q4 with ⟨w,qU,qV⟩
   obtain ⟨qf,q6,qa,f,h0⟩:=_y (G:=Hᶜ) (Q:=U) (L:=2*p - 1)
    (by omega) (by omega) qU q1
   have e:o.ρb∉U:=fun h=>by
    rcases _mi h with h1|h2
    . exact o.hne h1.symm
    . exact o.hb_notW (_ms h2).1
   have qn:=_p q6 (fun h=>e (f _ h)) (by omega) (by rw[h0];exact qV);let L1:=U \ qf.toFinset
   have qM:m<=L1.card:=by
    have qA:qf.toFinset⊆U:=fun z hz=>f z (_lfp hz);have hs:=_csd qA;rw[_tcn q6.1,qa] at hs;change L1.card+(2*p - 1)=U.card at hs;omega
   exact Or.inr (_e (by omega) qn (by simp[qa];omega) (L0:=o.A) (L1:=L1) (by rw[o.hAcard];omega) qM (q.mono le_rfl _ss)
    (fun z hz qC=>by
     rcases _lc hz with rfl|qK
     . exact o.hb_notA qC
     . exact _dl q qC (f z qK))
    (fun z hz qq=>by
     rcases _lc hz with rfl|qK
     . exact e (_ms qq).1
     . exact (_ms qq).2 (_lf qK))
    (fun z hz=>by simp;exact o.hA_blue z hz)
    (fun z hz=>by
     have q0:(o.ρb::qf)[(o.ρb::qf).length - 1]'(by simp)∈qf:=by rw[_t o.ρb qf (by omega)];exact _lg _
     exact q1 _ (f _ q0) z (_ms hz).1
      (fun qP=>(_ms hz).2 (_lf (qP▸q0)))))
 push Not at q4
 have ql:∀ w∈U,H.Adj o.ρb w:=fun w hw=>by
  by_contra qI
  have hne:o.ρb≠w:=fun h=>by
   rcases _mi hw with rfl|h2
   . exact o.hne h.symm
   . exact o.hb_notW (h▸(_ms h2).1)
  exact q4 w hw ⟨hne,qI⟩
 by_cases q3 : ∃ w1∈o.WB,∃ w2∈U,Hᶜ.Adj w1 w2
 . rcases q3 with ⟨w1,qg,w2,qp,qt⟩;obtain ⟨a0,qB,qF⟩:=(_mf qg).2;have qu:w1∈o.W:=(_mf qg).1
   have q9:w1∉U:=fun h=>by
    rcases _mi h with h1|h2
    . exact o.hr_notW (h1▸qu)
    . exact (_ms h2).2 qg
   have e:o.ρb∉U:=fun h=>by
    rcases _mi h with h1|h2
    . exact o.hne h1.symm
    . exact o.hb_notW (_ms h2).1
   obtain ⟨qf,q6,qa,f,h0⟩:=_y (G:=Hᶜ) (Q:=U) (L:=2*p - 3)
    (by omega) (by omega) qp q1
   have qr:([o.ρb,a0,w1]:List V).Nodup:=by
    simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];exact ⟨⟨fun h=>o.hb_notA (h▸qB),fun h=>o.hb_notW (h▸qu)⟩,fun h=>_dl o._dAW qB (h▸qu)⟩
   have qi:_8 Hᶜ [o.ρb,a0,w1]:=⟨qr,fun i hi=>by
    simp only[_l1,_l0] at hi;have qZ:i<2:=by omega
    interval_cases i
    . exact o.hA_blue a0 qB
    . exact qF.symm⟩
   have qh:∀ x∈([o.ρb,a0,w1]:List V),x∉qf:=fun x hx qO=>by
    simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl
    . exact e (f _ qO)
    . exact _dl q qB (f _ qO)
    . exact q9 (f _ qO)
   have qn:=_j qi q6 qh (by simp) (by omega) (by rw[h0];exact qt);let L0:=o.A.erase a0;let L1:=U \ qf.toFinset
   have qM:m<=L1.card:=by
    have qA:qf.toFinset⊆U:=fun z hz=>f z (_lfp hz);have hs:=_csd qA;rw[_tcn q6.1,qa] at hs;change L1.card+(2*p - 3)=U.card at hs;omega
   exact Or.inr (_e (by omega) qn (by simp[qa];omega) (L0:=L0) (L1:=L1) (by rw[_ce qB,o.hAcard];omega) qM (q.mono (_es _ _) _ss)
    (fun z hz qq=>by
     have qC:=(_me qq).2;rcases _la hz with h1|h2
     . simp only[_mc,_mn0,_of] at h1;rcases h1 with rfl|rfl|rfl
       . exact o.hb_notA qC
       . exact (_me qq).1 rfl
       . exact _dl o._dAW qC qu
     . exact _dl q qC (f z h2))
    (fun z hz qq=>by
     rcases _la hz with h1|h2
     . simp only[_mc,_mn0,_of] at h1;rcases h1 with rfl|rfl|rfl
       . exact e (_ms qq).1
       . exact _dl q qB (_ms qq).1
       . exact q9 (_ms qq).1
     . exact (_ms qq).2 (_lf h2))
    (fun z hz=>by simp;exact o.hA_blue z (_me hz).2)
    (fun z hz=>by
     have q0:(([o.ρb,a0,w1]++qf)[([o.ρb,a0,w1]++qf).length - 1]'(by simp))∈qf:=by
      rw[_g [o.ρb,a0,w1] qf (by omega)];exact _lg _
     exact q1 _ (f _ q0) z (_ms hz).1
      (fun qP=>(_ms hz).2 (_lf (qP▸q0)))))
 push Not at q3
 have qk:∀ w1∈o.WB,∀ w2∈U,H.Adj w1 w2:=fun w1 qg w2 qp=>by
  by_contra qI
  exact q3 w1 qg w2 qp ⟨fun h=>by
   rcases _mi qp with rfl|h2
   . exact o.hr_notW (h▸(_mf qg).1)
   . exact (_ms h2).2 (h▸qg),qI⟩
 by_cases qX : n<=m+k
 .
  exact Or.inr (_0B (by omega) (by omega) q1)
 .
  let Y:=insert o.ρb (o.A∪o.WB)
  have qo:Disjoint U Y:=by
   refine Finset.disjoint_insert_right.mpr ⟨fun h=>?_,Finset.disjoint_union_right.mpr ⟨q.symm,_dlr fun _ hu qR=>?_⟩⟩
   . rcases _mi h with h1|h2
     . exact o.hne h1.symm
     . exact o.hb_notW (_ms h2).1
   . rcases _mi hu with rfl|h2
     . exact o.hr_notW (_mf qR).1
     . exact (_ms h2).2 qR
  have qz:m+p<=Y.card:=by
   have qj:Disjoint o.A o.WB:=o._dAW.mono le_rfl (_fs _ _)
   have qw:o.ρb∉o.A∪o.WB:=fun h=>by
    rcases _mu h with h1|h2
    . exact o.hb_notA h1
    . exact o.hb_notW (_mf h2).1
   rw[_cin qw,_cud qj,o.hAcard];omega
  exact Or.inl (_N (by omega) qo (by omega) qz fun u hu y hy=>by
   rcases _mi hy with rfl|qJ
   . exact (ql u hu).symm
   . rcases _mu qJ with qW|qQ
     . exact g u hu y qW
     . exact (qk y qQ u hu).symm)
lemma _0r {V:Type*} [DecidableEq V] {G:_G V} : ∀ (r:ℕ) (S:_F V),S.card=4*r->(∀ v∈S,_0 G S v<=1) -> ∃ X Y:_F V,Disjoint X Y/\X∪Y=S/\X.card=2*r/\Y.card=2*r /\ ∀ x∈X,∀ y∈Y,¬ G.Adj x y:=by
 have o:∀ (S:_F V),2<=S.card->(∀ v∈S,_0 G S v<=1) ->
  ∃ u∈S,∃ v∈S,u≠v/\∀ z∈S \ {u,v},¬ G.Adj u z/\¬ G.Adj v z:=by
  intro S hS g
  by_cases d : ∃ u∈S,∃ v∈S,G.Adj u v
  . rcases d with ⟨u,hu,v,hv,huv⟩;refine ⟨u,hu,v,hv,G.ne_of_adj huv,fun z hz=>?_⟩;rw[_ms2,_mi0,_ms3] at hz;have qw:z≠u:=fun h=>hz.2 (Or.inl h);have qu:z≠v:=fun h=>hz.2 (Or.inr h);constructor
    . intro qx
      have:2<=(_2 G S u).card:=Finset.one_lt_card.mpr
       ⟨v,_1.mpr ⟨hv,huv⟩,z,_1.mpr ⟨hz.1,qx⟩,qu.symm⟩
      have:=g u hu;unfold _0 at this;omega
    . intro qy
      have:2<=(_2 G S v).card:=Finset.one_lt_card.mpr
       ⟨u,_1.mpr ⟨hu,huv.symm⟩,z,_1.mpr ⟨hz.1,qy⟩,qw.symm⟩
      have:=g v hv;unfold _0 at this;omega
  . push Not at d;obtain ⟨u,hu,v,hv,huv⟩:=_3 hS;exact ⟨u,hu,v,hv,huv,fun z hz=>⟨d u hu z (_ms hz).1,d v hv z (_ms hz).1⟩⟩
 intro r
 induction r with
 |zero =>
  intro S hS _;have qv:S=∅:=Finset.card_eq_zero.mp (by omega);exact ⟨∅,∅,Finset.disjoint_empty_left _,by simp[qv],rfl,rfl,by simp⟩
 |succ r ih =>
  intro S hS g;obtain ⟨u1,qq,v1,qr,qg,q1⟩:=o S (by omega) g;let S1:=S \ {u1,v1};have w:S1⊆S:=_ss
  have ql:S1.card=4*r+2:=by
   have q8:({u1,v1}:_F V)⊆S:=_is qq (Finset.singleton_subset_iff.mpr qr);have hs:=_csd q8;rw[Finset.card_pair qg] at hs;change S1.card+2=S.card at hs;omega
  have f:∀ v∈S1,_0 G S1 v<=1:=fun v hv=>_lt0 (_Y w) (g v (w hv));obtain ⟨u2,qj,v2,qk,qa,q5⟩:=o S1 (by omega) f;let S2:=S1 \ {u2,v2};have q:S2⊆S1:=_ss
  have q4:S2.card=4*r:=by
   have q8:({u2,v2}:_F V)⊆S1:=_is qj (Finset.singleton_subset_iff.mpr qk);have hs:=_csd q8;rw[Finset.card_pair qa] at hs;change S2.card+2=S1.card at hs;omega
  obtain ⟨X0,Y0,q9,l,qo,qn,qp⟩:=ih S2 q4 (fun v hv=>_lt0 (_Y q) (f v (q hv)));have e:X0⊆S2:=by rw[<- l];exact Finset.subset_union_left
  have q0:Y0⊆S2:=by rw[<- l];exact Finset.subset_union_right
  let P1:_F V:={u1,v1};let P2:_F V:={u2,v2};have q3:Disjoint P1 S1:=_dlr fun _ h1 h2=>(_ms h2).2 h1;have q6:Disjoint P2 S2:=_dlr fun _ h1 h2=>(_ms h2).2 h1;have qf:Disjoint P1 P2:=q3.mono le_rfl (_is qj (Finset.singleton_subset_iff.mpr qk));refine ⟨P1∪X0,P2∪Y0,?_,?_,?_,?_,?_⟩
  . exact Finset.disjoint_union_left.mpr
     ⟨Finset.disjoint_union_right.mpr ⟨qf,q3.mono le_rfl (_st q0 q)⟩,Finset.disjoint_union_right.mpr ⟨q6.symm.mono e le_rfl,q9⟩⟩
  . ext z;simp only[_mu0];constructor
    . rintro ((hz|hz)|(hz|hz))
      . rcases _mi hz with rfl|h'
        . exact qq
        . exact Finset.mem_singleton.mp h'▸qr
      . exact w (q (e hz))
      . rcases _mi hz with rfl|h'
        . exact w qj
        . exact w (Finset.mem_singleton.mp h'▸qk)
      . exact w (q (q0 hz))
    . intro hz
      by_cases qt : z∈P1
      . exact Or.inl (Or.inl qt)
      . have qm:z∈S1:=_msr ⟨hz,qt⟩
        by_cases qs : z∈P2
        . exact Or.inr (Or.inl qs)
        . have qi:z∈S2:=_msr ⟨qm,qs⟩;rw[<- l] at qi;rcases _mu qi with hX|hY
          . exact Or.inl (Or.inr hX)
          . exact Or.inr (Or.inr hY)
  . rw[_cud (q3.mono le_rfl (_st e q)),Finset.card_pair qg,qo];omega
  . rw[_cud (q6.mono le_rfl q0),Finset.card_pair qa,qn];omega
  . intro x hx y hy;rcases _mu hx with qb|qd<;>rcases _mu hy with qh|qe
    . have q2:y∈S1:=(_is qj (Finset.singleton_subset_iff.mpr qk)) qh;rcases _mi qb with rfl|h'
      . exact (q1 y q2).1
      . exact Finset.mem_singleton.mp h'▸(q1 y q2).2
    . have q2:y∈S1:=q (q0 qe);rcases _mi qb with rfl|h'
      . exact (q1 y q2).1
      . exact Finset.mem_singleton.mp h'▸(q1 y q2).2
    . have qc:x∈S2:=e qd;rcases _mi qh with rfl|h'
      . exact fun q7=>(q5 x qc).1 q7.symm
      . exact fun q7=>(Finset.mem_singleton.mp h'▸(q5 x qc).2) q7.symm
    . exact qp x qd y qe
lemma lemma8 (f:_PS H n m p) (hn:n=p - 2) (ku:m=p - 2) (kN:f.WB.card<=p - 3) : _M H n m p:=by
 have kS:=f.hp;let U:=insert f.ρr f.W';have hhr_notW':f.ρr∉f.W':=fun h=>f.hr_notW (_ms h).1
 have qw:f.W'.card=f.W.card - f.WB.card:=by
  have hs:=_csd (_fs (fun w=>∃ a∈f.A,Hᶜ.Adj w a) f.W);change f.W'.card+f.WB.card=f.W.card at hs;omega
 have kj:4*p - 4<=U.card:=by rw[_cin hhr_notW',qw];have:=f._W2;omega
 have hAcard':f.A.card=p - 1:=by rw[f.hAcard];omega
 have q:Disjoint f.A U :=
  Finset.disjoint_insert_right.mpr ⟨f.hr_notA,f._dAW.mono le_rfl _ss⟩
 have o:∀ u∈U,∀ a∈f.A,H.Adj u a:=fun u hu a ha=>by
  rcases _mi hu with rfl|hu'
  . exact f.hA_red a ha
  . exact f._wA hu' ha
 have g:∀ (ps:List V),_8 H ps->∀ qj:ps.length=2*p,
  (∀ z∈ps,z∈f.A∪U) ->
  ps[0]'(by have:=f.hp;omega)∈f.A->ps[ps.length - 1]'(by have:=f.hp;omega)∈f.A ->
  (ps.toFinset∩U).card<=p+1->_E H n m p:=by
  intro ps d qj qh kJ kI kv;let Urem:=U \ (ps.toFinset∩U)
  have qV:n+m<=Urem.card:=by
   have hs:=_csd (_isr (s₁:=ps.toFinset) (s₂:=U));change Urem.card+(ps.toFinset∩U).card=U.card at hs;omega
  obtain ⟨L0,q2,qi⟩:=_esc (by omega:n<=Urem.card);let L1:=Urem \ L0
  have q3:m<=L1.card:=by
   have hs:=_csd q2;change L1.card+L0.card=Urem.card at hs;omega
  have qe:∀ z∈ps,z∉Urem:=fun z hz kh =>
   (_ms kh).2 (_mnr ⟨_lf hz,(_ms kh).1⟩)
  exact _e (by omega) d qj (L0:=L0) (L1:=L1) (by omega) q3 (_dlr fun _ h1 h2=>(_ms h2).2 h1) (fun z hz qA=>qe z hz (q2 qA)) (fun z hz qA=>qe z hz (_ms qA).1) (fun z hz=>(o z (_ms (q2 hz)).1 _ kJ).symm) (fun z hz=>(o z (_ms (_ms hz).1).1 _ kI).symm)
 by_cases qL : ∃ w1∈U,∃ w2∈U,∃ w3∈U,∃ w4∈U,
  ([w1,w2,w3,w4]:List V).Nodup/\H.Adj w1 w2/\H.Adj w2 w3/\H.Adj w3 w4
 . rcases qL with ⟨w1,k8,w2,ki,w3,kk,w4,ke,ko,kC,kE,kD⟩;let eA:Fin (p - 1) ≃ f.A:=_fi hAcard';let U4:_F V:={w1,w2,w3,w4};have qX:U4⊆U:=_is k8 (_is ki (_is kk (Finset.singleton_subset_iff.mpr ke)))
   obtain ⟨Z,r,qU⟩:=_esc
    (by
     have hs:=_csd qX
     have kM:U4.card<=4:=by exact _lt0 (_cil _ _) (_alr (_lt0 (_cil _ _) (_alr (Finset.card_le_two) 1)) 1)
     omega:p - 3<=(U \ U4).card)
   let a0:=(eA ⟨0,by omega⟩).1;let a1:=(eA ⟨1,by omega⟩).1;let qM:=(eA ⟨p - 2,by omega⟩).1;have qD:a0≠a1:=fun h=>by have:=_cv (eA.injective (_sx h));dsimp only at this;omega
   have kp:a1≠qM:=fun h=>by have:=_cv (eA.injective (_sx h));dsimp only at this;omega
   have km:a0≠qM:=fun h=>by have:=_cv (eA.injective (_sx h));dsimp only at this;omega
   obtain ⟨l,qn,qp,q0,_,_,_,qm,qo⟩:=_O (G:=H) (X:=f.A.erase a0) (Y:=Z) (k:=p - 2) (by omega) (q.mono (_es _ _) (_st r _ss)) (by rw[_ce (eA _).2,hAcard'];omega) (by omega)
    (_mer ⟨qD.symm,(eA _).2⟩) (_mer ⟨km.symm,(eA _).2⟩) kp
    (fun a ha z hz=>(o z (_ms (r hz)).1 a (_me ha).2).symm)
   have qg:([a0,w1,w2,w3,w4]:List V).Nodup:=by
    rw[_nd1];refine ⟨?_,ko⟩;simp only[_mc,_mn0,_of,_no];exact ⟨fun h=>_dl q (eA _).2 (h▸k8),fun h=>_dl q (eA _).2 (h▸ki),fun h=>_dl q (eA _).2 (h▸kk),fun h=>_dl q (eA _).2 (h▸ke)⟩
   have e:_8 H [a0,w1,w2,w3,w4]:=⟨qg,fun i hi=>by
    simp only[_l1,_l0] at hi;have kR:i<4:=by omega
    interval_cases i
    . exact (o w1 k8 a0 (eA _).2).symm
    . exact kC
    . exact kE
    . exact kD⟩
   have qa:∀ x∈([a0,w1,w2,w3,w4]:List V),x∉l:=fun x hx kq=>by
    rcases _mu (q0 x kq) with qk|qr
    . simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl
      . exact (_me qk).1 rfl
      . exact _dl q (_me qk).2 k8
      . exact _dl q (_me qk).2 ki
      . exact _dl q (_me qk).2 kk
      . exact _dl q (_me qk).2 ke
    . simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl
      . exact _dl q (eA _).2 (_ms (r qr)).1
      . exact (_ms (r qr)).2 (_mis _ _)
      . exact (_ms (r qr)).2 (_mio (_mis _ _))
      . exact (_ms (r qr)).2 (_mio (_mio (_mis _ _)))
      . exact (_ms (r qr)).2 (_mio (_mio (_mio (Finset.mem_singleton_self _))))
   have d:=_j e qn qa (by simp) (by omega) (by rw[qm];exact o w4 ke a1 (eA _).2);have qj:([a0,w1,w2,w3,w4]++l).length=2*p:=by simp[qp];omega
   refine Or.inl (g ([a0,w1,w2,w3,w4]++l) d qj ?_ (by simp;exact (eA _).2) ?_ ?_)
   . intro z hz;rcases _la hz with h1|h2
     . simp only[_mc,_mn0,_of] at h1;rcases h1 with rfl|rfl|rfl|rfl|rfl
       . exact _mul _ (eA _).2
       . exact _mur _ k8
       . exact _mur _ ki
       . exact _mur _ kk
       . exact _mur _ ke
     . rcases _mu (q0 z h2) with k1|qY
       . exact _mul _ (_me k1).2
       . exact _mur _ (_ms (r qY)).1
   . rw[_g [a0,w1,w2,w3,w4] l (by omega),qo];exact (eA _).2
   . have qz:([a0,w1,w2,w3,w4]++l).toFinset∩U⊆U4∪Z:=by
      intro z hz;rw[_mn1,_mtf] at hz;rcases _la hz.1 with h1|h2
      . simp only[_mc,_mn0,_of] at h1;rcases h1 with rfl|rfl|rfl|rfl|rfl
        . exact _fe (_dl q (eA _).2 hz.2)
        . exact _mul _ (_mis _ _)
        . exact _mul _ (_mio (_mis _ _))
        . exact _mul _ (_mio (_mio (_mis _ _)))
        . exact _mul _ (_mio (_mio (_mio (Finset.mem_singleton_self _))))
      . rcases _mu (q0 z h2) with k1|qY
        . exact _fe (_dl q (_me k1).2 hz.2)
        . exact _mur _ qY
     calc (([a0,w1,w2,w3,w4]++l).toFinset∩U).card<=(U4∪Z).card:=_clc qz
       _ <=U4.card+Z.card:=Finset.card_union_le _ _
       _ <=4+(p - 3):=by
         have kG:U4.card<=4:=_lt0 (_cil _ _) (_alr (_lt0 (_cil _ _) (_alr (Finset.card_le_two) 1)) 1);omega
       _ =p+1:=by omega
 by_cases k7 : ∃ u1∈U,∃ u2∈U,∃ v1∈U,∃ v2∈U,∃ v3∈U,
  ([u1,u2,v1,v2,v3]:List V).Nodup/\H.Adj u1 u2/\H.Adj v1 v2/\H.Adj v2 v3
 . rcases k7 with ⟨u1,qN,u2,qJ,v1,qK,v2,qQ,v3,qO,qb,eu,kK,kL⟩;let eA:Fin (p - 1) ≃ f.A:=_fi hAcard';let U5:_F V:={u1,u2,v1,v2,v3};have qR:U5⊆U:=_is qN (_is qJ (_is qK (_is qQ (Finset.singleton_subset_iff.mpr qO))));have kt:U5.card<=5:=_lt0 (_cil _ _) (_alr (_lt0 (_cil _ _) (_alr (_lt0 (_cil _ _) (_alr (Finset.card_le_two) 1)) 1)) 1);let a0:=(eA ⟨0,by omega⟩).1;let a1:=(eA ⟨1,by omega⟩).1;let a2:=(eA ⟨2,by omega⟩).1;have qD:a0≠a1:=fun h=>by have:=_cv (eA.injective (_sx h));dsimp only at this;omega
   have k5:a0≠a2:=fun h=>by have:=_cv (eA.injective (_sx h));dsimp only at this;omega
   have kb:a1≠a2:=fun h=>by have:=_cv (eA.injective (_sx h));dsimp only at this;omega
   have qg:([a0,u1,u2,a1,v1,v2,v3,a2]:List V).Nodup:=by
    simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at] at qb ⊢;refine ⟨⟨fun h=>_dl q (eA _).2 (h▸qN),fun h=>_dl q (eA _).2 (h▸qJ),qD,fun h=>_dl q (eA _).2 (h▸qK),fun h=>_dl q (eA _).2 (h▸qQ),fun h=>_dl q (eA _).2 (h▸qO),k5⟩,⟨qb.1.1,fun h=>_dl q (eA _).2 (h.symm▸qN),qb.1.2.1,qb.1.2.2.1,qb.1.2.2.2,fun h=>_dl q (eA _).2 (h.symm▸qN)⟩,⟨fun h=>_dl q (eA _).2 (h.symm▸qJ),qb.2.1.1,qb.2.1.2.1,qb.2.1.2.2,fun h=>_dl q (eA _).2 (h.symm▸qJ)⟩,⟨fun h=>_dl q (eA _).2 (h▸qK),fun h=>_dl q (eA _).2 (h▸qQ),fun h=>_dl q (eA _).2 (h▸qO),kb⟩,⟨qb.2.2.1.1,qb.2.2.1.2,fun h=>_dl q (eA _).2 (h.symm▸qK)⟩,⟨qb.2.2.2,fun h=>_dl q (eA _).2 (h.symm▸qQ)⟩,fun h=>_dl q (eA _).2 (h.symm▸qO)⟩
   have e:_8 H [a0,u1,u2,a1,v1,v2,v3,a2]:=⟨qg,fun i hi=>by
    simp only[_l1,_l0] at hi;have kP:i<7:=by omega
    interval_cases i
    . exact (o u1 qN a0 (eA _).2).symm
    . exact eu
    . exact o u2 qJ a1 (eA _).2
    . exact (o v1 qK a1 (eA _).2).symm
    . exact kK
    . exact kL
    . exact o v3 qO a2 (eA _).2⟩
   by_cases k2 : p=4
   . refine Or.inl (g [a0,u1,u2,a1,v1,v2,v3,a2] e (by simp[k2]) ?_ (by simp;exact (eA _).2) (by simp;exact (eA _).2) ?_)
     . intro z hz;simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
       . exact _mul _ (eA _).2
       . exact _mur _ qN
       . exact _mur _ qJ
       . exact _mul _ (eA _).2
       . exact _mur _ qK
       . exact _mur _ qQ
       . exact _mur _ qO
       . exact _mul _ (eA _).2
     . have qz:([a0,u1,u2,a1,v1,v2,v3,a2]:List V).toFinset∩U⊆U5:=by
        intro z hz;rw[_mn1,_mtf] at hz;simp only[_mc,_mn0,_of] at hz;rcases hz.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        . exact _fe (_dl q (eA _).2 hz.2)
        . exact _mis _ _
        . exact _mio (_mis _ _)
        . exact _fe (_dl q (eA _).2 hz.2)
        . exact _mio (_mio (_mis _ _))
        . exact _mio (_mio (_mio (_mis _ _)))
        . exact _mio (_mio (_mio (_mio (Finset.mem_singleton_self _))))
        . exact _fe (_dl q (eA _).2 hz.2)
       exact _lt0 (_clc qz) (by omega)
   .
    obtain ⟨Z,r,qU⟩:=_esc (by have hs:=_csd qR;omega:p - 4<=(U \ U5).card);let Arem:=((f.A.erase a0).erase a1).erase a2;have qW:Arem.card=p - 4:=by rw[_ce (_mer ⟨kb.symm,_mer ⟨k5.symm,(eA _).2⟩⟩),_ce (_mer ⟨qD.symm,(eA _).2⟩),_ce (eA _).2,hAcard'];omega
    obtain ⟨z0,kw⟩:=_cp (by omega:0<Z.card);obtain ⟨al,kx⟩:=_cp (by omega:0<Arem.card)
    obtain ⟨l,qn,qp,q0,qm,qo⟩:=_B (G:=H) (X:=Z) (Y:=Arem) (k:=p - 4) (by omega) (q.symm.mono (_st r _ss) (_st (_es _ _) (_st (_es _ _) (_es _ _))))
     (by omega) (by omega) kw kx
     (fun z hz a ha=>o z (_ms (r hz)).1 a (_me (_me (_me ha).2).2).2)
    have qa:∀ x∈([a0,u1,u2,a1,v1,v2,v3,a2]:List V),x∉l:=fun x hx kq=>by
     rcases _mu (q0 x kq) with qr|qk
     . simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
       . exact _dl q (eA _).2 (_ms (r qr)).1
       . exact (_ms (r qr)).2 (_mis _ _)
       . exact (_ms (r qr)).2 (_mio (_mis _ _))
       . exact _dl q (eA _).2 (_ms (r qr)).1
       . exact (_ms (r qr)).2 (_mio (_mio (_mis _ _)))
       . exact (_ms (r qr)).2 (_mio (_mio (_mio (_mis _ _))))
       . exact (_ms (r qr)).2 (_mio (_mio (_mio (_mio (Finset.mem_singleton_self _)))))
       . exact _dl q (eA _).2 (_ms (r qr)).1
     . have hxA':=(_me (_me (_me qk).2).2).2;simp only[_mc,_mn0,_of] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
       . exact (_me (_me (_me qk).2).2).1 rfl
       . exact _dl q hxA' qN
       . exact _dl q hxA' qJ
       . exact (_me (_me qk).2).1 rfl
       . exact _dl q hxA' qK
       . exact _dl q hxA' qQ
       . exact _dl q hxA' qO
       . exact (_me qk).1 rfl
    have d:=_j e qn qa (by simp) (by omega) (by rw[qm];exact (o z0 (_ms (r kw)).1 a2 (eA _).2).symm);refine Or.inl (g ([a0,u1,u2,a1,v1,v2,v3,a2]++l) d (by simp[qp];omega) ?_ (by simp;exact (eA _).2) ?_ ?_)
    . intro z hz;rcases _la hz with h1|h2
      . simp only[_mc,_mn0,_of] at h1;rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        . exact _mul _ (eA _).2
        . exact _mur _ qN
        . exact _mur _ qJ
        . exact _mul _ (eA _).2
        . exact _mur _ qK
        . exact _mur _ qQ
        . exact _mur _ qO
        . exact _mul _ (eA _).2
      . rcases _mu (q0 z h2) with qY|k1
        . exact _mur _ (_ms (r qY)).1
        . exact _mul _ (_me (_me (_me k1).2).2).2
    . rw[_g [a0,u1,u2,a1,v1,v2,v3,a2] l (by omega),qo];exact (_me (_me (_me kx).2).2).2
    . have qz:([a0,u1,u2,a1,v1,v2,v3,a2]++l).toFinset∩U⊆U5∪Z:=by
       intro z hz;rw[_mn1,_mtf] at hz;rcases _la hz.1 with h1|h2
       . simp only[_mc,_mn0,_of] at h1;rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
         . exact _fe (_dl q (eA _).2 hz.2)
         . exact _mul _ (_mis _ _)
         . exact _mul _ (_mio (_mis _ _))
         . exact _fe (_dl q (eA _).2 hz.2)
         . exact _mul _ (_mio (_mio (_mis _ _)))
         . exact _mul _ (_mio (_mio (_mio (_mis _ _))))
         . exact _mul _ (_mio (_mio (_mio (_mio (Finset.mem_singleton_self _)))))
         . exact _fe (_dl q (eA _).2 hz.2)
       . rcases _mu (q0 z h2) with qY|k1
         . exact _mur _ qY
         . exact _fe (_dl q (_me (_me (_me k1).2).2).2 hz.2)
      exact _lt0 (_clc qz) (_lt0 (Finset.card_union_le _ _) (by omega))
 by_cases qx : ∀ v∈U,_0 H U v<=1
 . obtain ⟨S,qP,qZ⟩:=_esc (by omega:4*(p - 1)<=U.card);obtain ⟨X,Y,qs,k9,kO,kQ,qS⟩:=_0r (G:=H) (p - 1) S qZ (fun v hv=>_lt0 (_Y qP) (qx v (qP hv)));exact Or.inr (_N (by omega) qs (by omega) (by omega) fun x hx y hy => ⟨fun h=>_dl qs hx (h▸hy),qS x hx y hy⟩)
 push Not at qx;rcases qx with ⟨c,qB,k6⟩;obtain ⟨u,hu,v,hv,huv⟩:=_3 (by unfold _0 at k6;omega:2<=(_2 H U c).card);rw[_1] at hu hv;have qE:c≠u:=H.ne_of_adj hu.2;have qH:c≠v:=H.ne_of_adj hv.2;let T3:_F V:={c,u,v};have k0:T3⊆U:=_is qB (_is hu.1 (Finset.singleton_subset_iff.mpr hv.1));have qI:T3.card=3:=by rw[_cin (by simp[qE,qH]),Finset.card_pair huv]
 have q1:∀ x∈U \ T3,∀ y∈U \ T3,x≠y->Hᶜ.Adj x y:=fun x hx y hy hne=>by
  refine ⟨hne,fun qF=>k7 ⟨x,(_ms hx).1,y,(_ms hy).1,u,hu.1,c,qB,v,hv.1,?_,qF,hu.2.symm,hv.2⟩⟩;have ql:=(_ms hx).2;have kg:=(_ms hy).2;simp only[T3,_mi0,_ms3,_no] at ql kg;simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];exact ⟨⟨hne,ql.2.1,ql.1,ql.2.2⟩,⟨kg.2.1,kg.1,kg.2.2⟩,⟨qE.symm,huv⟩,qH⟩
 by_cases qC : H.Adj u v
 .
  have qd:∀ z∈T3,∀ x∈U \ T3,Hᶜ.Adj z x:=fun z hz x hx=>by
   have ql:=(_ms hx).2;have kn:=(_ms hx).1;refine ⟨fun h=>ql (h▸hz),fun k3=>?_⟩;simp only[T3,_mi0,_ms3,_no] at ql;simp only[T3,_mi0,_ms3] at hz;rcases hz with kH|kh|kz
   . rw[kH] at k3
     exact qL ⟨x,kn,c,qB,u,hu.1,v,hv.1,by
      simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at]
      exact ⟨⟨ql.1,ql.2.1,ql.2.2⟩,⟨qE,qH⟩,huv⟩,k3.symm,hu.2,qC⟩
   . rw[kh] at k3
     exact qL ⟨x,kn,u,hu.1,c,qB,v,hv.1,by
      simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at]
      exact ⟨⟨ql.2.1,ql.1,ql.2.2⟩,⟨qE.symm,huv⟩,qH⟩,k3.symm,hu.2.symm,hv.2⟩
   . rw[kz] at k3
     exact qL ⟨x,kn,v,hv.1,u,hu.1,c,qB,by
      simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at]
      exact ⟨⟨ql.2.2,ql.2.1,ql.1⟩,⟨huv.symm,qH.symm⟩,qE.symm⟩,k3.symm,qC.symm,hu.2.symm⟩
  have qT:4*p - 7<=(U \ T3).card:=by have hs:=_csd k0;omega
  obtain ⟨P0,q7,kl⟩:=_esc (by omega:2*p<=(U \ T3).card);obtain ⟨s0,kA⟩:=_cp (by omega:0<P0.card);obtain ⟨ps,d,qj,qh,_⟩:=_y (G:=Hᶜ) (Q:=P0) (L:=2*p) (by omega) (by omega) kA (fun x hx y hy hne=>q1 x (q7 hx) y (q7 hy) hne);let qf:=((U \ T3) \ P0)∪T3
  have qy:Disjoint ((U \ T3) \ P0) T3 :=
   _dlr fun _ h1 h2=>(_ms (_ms h1).1).2 h2
  have kd:n+m<=qf.card:=by
   have hs:=_csd q7;rw[_cud qy,qI];omega
  obtain ⟨L0,q2,qi⟩:=_esc (by omega:n<=qf.card);let L1:=qf \ L0
  have q3:m<=L1.card:=by
   have hs:=_csd q2;change L1.card+L0.card=qf.card at hs;omega
  have qc:∀ z∈P0,z∉qf:=fun z hz kF=>by
   rcases _mu kF with h1|h2
   . exact (_ms h1).2 hz
   . exact (_ms (q7 hz)).2 h2
  have q8:∀ x∈P0,∀ y∈qf,Hᶜ.Adj x y:=fun x hx y hy=>by
   rcases _mu hy with h1|h2
   . exact q1 x (q7 hx) y (_ms h1).1 (fun kf=>(_ms h1).2 (kf▸hx))
   . exact (qd y h2 x (q7 hx)).symm
  exact Or.inr (_e (by omega) d qj (L0:=L0) (L1:=L1) (by omega) q3 (_dlr fun _ h1 h2=>(_ms h2).2 h1) (fun z hz qA=>qc z (qh z hz) (q2 qA)) (fun z hz qA=>qc z (qh z hz) (_ms qA).1) (fun z hz=>q8 _ (qh _ (_lg _)) z (q2 hz)) (fun z hz=>q8 _ (qh _ (_lg _)) z (_ms hz).1))
 .
  have q9:∀ x∈U.erase c,∀ y∈U.erase c,x≠y->Hᶜ.Adj x y:=by
   intro x hx y hy hne;rw[_me0] at hx hy;refine ⟨hne,fun qF=>?_⟩
   by_cases kr : x=u
   . subst kr
     by_cases kc : y=v
     . exact qC (kc▸qF)
     . exact qL ⟨y,hy.2,x,hx.2,c,qB,v,hv.1,by
        simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at]
        exact ⟨⟨hne.symm,hy.1,kc⟩,⟨qE.symm,huv⟩,qH⟩,qF.symm,hu.2.symm,hv.2⟩
   . by_cases ks : x=v
     . subst ks
       by_cases ka : y=u
       . exact qC (ka▸qF.symm)
       . exact qL ⟨y,hy.2,x,hx.2,c,qB,u,hu.1,by
          simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at]
          exact ⟨⟨hne.symm,hy.1,ka⟩,⟨qH.symm,huv.symm⟩,qE⟩,qF.symm,hv.2.symm,hu.2⟩
     . by_cases ka : y=u
       . subst ka
         exact qL ⟨x,hx.2,y,hy.2,c,qB,v,hv.1,by
          simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at]
          exact ⟨⟨hne,hx.1,ks⟩,⟨qE.symm,huv⟩,qH⟩,qF,hu.2.symm,hv.2⟩
       . by_cases kc : y=v
         . subst kc
           exact qL ⟨x,hx.2,y,hy.2,c,qB,u,hu.1,by
            simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at]
            exact ⟨⟨hne,hx.1,kr⟩,⟨qH.symm,huv.symm⟩,qE⟩,qF,hv.2.symm,hu.2⟩
         . exact (q1 x (_msr ⟨hx.2,by simp[T3,hx.1,kr,ks]⟩) y (_msr ⟨hy.2,by simp[T3,hy.1,ka,kc]⟩) hne).2 qF
  obtain ⟨S',q6,qq⟩:=_esc (by rw[_ce qB];omega:4*p - 5<=(U.erase c).card)
  by_cases q5 : ∃ s∈S',∃ x∈univ \ S',Hᶜ.Adj s x
  . rcases q5 with ⟨s,hs,x,hx,kB⟩;obtain ⟨ps,d,qj,qh,h0⟩:=_y (G:=Hᶜ) (Q:=S') (L:=2*p) (by omega) (by omega) hs (fun a ha b hb hne=>q9 a (q6 ha) b (q6 hb) hne);have qG:ps.toFinset⊆S':=fun z hz=>qh z (_lfp hz)
    have k4:(S' \ ps.toFinset).card=2*p - 5:=by
     have hs':=_csd qG;rw[_tcn d.1,qj,qq] at hs';omega
    obtain ⟨L0',q4,qv⟩:=_esc (by omega:n - 1<=(S' \ ps.toFinset).card);let L0:=insert x L0';let L1:=(S' \ ps.toFinset) \ L0';have hx_notS':x∉S':=(_ms hx).2;have qi:n<=L0.card:=by rw[_cin (fun h=>hx_notS' (_ms (q4 h)).1),qv];omega
    have q3:m<=L1.card:=by
     have hs':=_csd q4;change L1.card+L0'.card=(S' \ ps.toFinset).card at hs';omega
    exact Or.inr (_e (by omega) d qj (L0:=L0) (L1:=L1) qi q3 (Finset.disjoint_insert_left.mpr ⟨fun h=>hx_notS' (_ms (_ms h).1).1,_dlr fun _ h1 h2=>(_ms h2).2 h1⟩)
     (fun z hz qA=>by
      rcases _mi qA with rfl|hz'
      . exact hx_notS' (qh z hz)
      . exact (_ms (q4 hz')).2 (_lf hz))
     (fun z hz qA=>(_ms (_ms qA).1).2 (_lf hz))
     (fun z hz=>by
      rw[h0];rcases _mi hz with rfl|hz'
      . exact kB
      . exact q9 s (q6 hs) z (q6 (_ms (q4 hz')).1)
         (fun kf=>(_ms (q4 hz')).2 (_lf (kf▸(h0▸_lg _)))))
     (fun z hz=>q9 _ (q6 (qh _ (_lg _))) z (q6 (_ms (_ms hz).1).1) (fun kf=>(_ms (_ms hz).1).2 (_lf (kf▸_lg _)))))
  .
   push Not at q5
   have qt:∀ s∈S',∀ x∈univ \ S',H.Adj s x:=fun s hs x hx=>by
    by_contra ky;exact q5 s hs x hx ⟨fun h=>(_ms hx).2 (h▸hs),ky⟩
   have qu:m+p<=(univ \ S').card:=by
    have hs:=_csd (_su S');rw[_ccu,qq] at hs;have:=f.hN2;omega
   exact Or.inl (_N (by omega) (_dlr fun _ h1 h2=>(_ms h2).2 h1) (by omega) qu qt)
lemma lemma9 (q:_PS H n m p) (q4:q.WB.card<=2*p - 3) {ps:List V} (r:_8 H ps) (q2:ps.length=2*p - 1) (g:∀ z∈ps,z∈q.W) (h0W':ps[0]'(by have:=q.hp;omega)∈q.W')
 (h1W':ps[ps.length - 1]'(by have:=q.hp;omega)∈q.W')
 (q3:(ps.toFinset∩q.W').card<=m+p - 1) :
 _E H n m p:=by
 have q5:=q.hp
 have q0:2*m+p - 1<=q.W'.card:=by
  have hs:=_csd (_fs (fun w=>∃ a∈q.A,Hᶜ.Adj w a) q.W);change q.W'.card+q.WB.card=q.W.card at hs;have:=q._W2;omega
 obtain ⟨a0,e⟩:=_cp (by have:=q.hAcard;omega:0<q.A.card);have o:a0∉ps:=fun h=>_dl q._dAW e (g a0 h);have hpath':=_p r o (by omega) (q._wA h0W' e).symm;let L0:=q.W' \ (ps.toFinset∩q.W');let L1:=q.A.erase a0
 have l:m<=L0.card:=by
  have hs:=_csd (_isr (s₁:=ps.toFinset) (s₂:=q.W'));change L0.card+(ps.toFinset∩q.W').card=q.W'.card at hs;omega
 have d:Disjoint L0 L1 :=
  q._dAW.symm.mono (_st _ss _ss) (_es _ _)
 have hmn:_E H m n p:=_e (by omega) hpath' (by simp[q2];omega)
  (L0:=L0) (L1:=L1) l (by rw[_ce e,q.hAcard];omega) d
  (fun z hz f=>by
   rcases _lc hz with rfl|q1
   . exact _dl q._dAW e (_ms (_ms f).1).1
   . exact (_ms f).2 (_mnr ⟨_lf q1,(_ms f).1⟩))
  (fun z hz f=>by
   rcases _lc hz with rfl|q1
   . exact (_me f).1 rfl
   . exact _dl q._dAW (_me f).2 (g z q1))
  (fun z hz=>by simp;exact (q._wA (_ms hz).1 e).symm)
  (fun z hz=>by
   rw[_t a0 ps (by omega)]
   exact q._wA h1W' (_me hz).2)
 exact hmn.swap_nm
lemma lemma10 (d:_PS H n m p) (qz:p - 2<=d.WB.card) (qx:d.WB.card<=2*p - 3) (hC:_n H d.W' (2*p - 2)) : _M H n m p:=by
 by_contra kc;have qQ:¬ _E H n m p:=fun h=>kc (Or.inl h);have qO:¬ _E Hᶜ n m p:=fun h=>kc (Or.inr h);have kv:=d.hp;rcases hC with ⟨c,hc⟩;let VC:_F V:=univ.image c;have hVC_W':VC⊆d.W':=_isi fun i _=>hc.2.2.1 i;have l:VC⊆d.W:=_st hVC_W' _ss;have qH:VC.card=2*p - 2:=(by rw[_cii _ hc.2.1,_cfn]);let U:=d.W \ VC;have qE:U⊆d.W:=_ss
 have k2:2*m+p - 2<=U.card:=by
  have hs:=_csd l;change U.card+VC.card=d.W.card at hs;have:=d._W2;omega
 have f:Disjoint VC U:=_dlr fun _ h1 h2=>(_ms h2).2 h1;obtain ⟨a0,kf⟩:=_cp (by have:=d.hAcard;omega:0<d.A.card)
 have q6:∀ v∈VC,U.card - (m - 1)<=_0 Hᶜ U v:=by
  intro v hv;have kp:=_5 (G:=H) (S:=U) (_dl f hv)
  by_contra kg;have qF:m<=_0 H U v:=(by omega);obtain ⟨j,_,rfl⟩:=_mg hv;have qL:=hc.rotate j.val;let ps:List V:=(List.finRange (2*p - 2)).map (fun i=>c ⟨(i.val+j.val)%(2*p - 2),_nl _ (by omega)⟩);have qM:ps.length=2*p - 2:=by simp[ps]
  have qb:_8 H ps:=⟨(_nf0 _).map qL.2.1,fun i hi=>by
   simp only[ps,_gm,List.getElem_finRange];have ha:=qL.2.2.2 ⟨i,by omega⟩
   have qq:(⟨(i+1)%(2*p - 2),_nl _ (by omega)⟩:Fin (2*p - 2))=⟨i+1,by omega⟩ :=
    _fx (by (try dsimp only);exact _nm (by omega))
   rw[qq] at ha;exact ha⟩
  have qn:ps[0]'(by omega)=c j:=by
   simp only[ps,_gm,List.getElem_finRange];congr 1;exact _fx (by simp only[_vc,_za];exact _nm j.isLt)
  have qo:ps[ps.length - 1]'(by omega)∈d.WR:=by
   have qe:ps[ps.length - 1]'(by omega)∈VC:=by simp only[ps,_gm,List.getElem_finRange];exact _mgo c (_mv _)
   exact _mfr ⟨l qe,a0,kf,d._wA (hVC_W' qe) kf⟩
  exact qQ (d._rEW qb qM
   (fun z hz=>by rw[_mm0] at hz;rcases hz with ⟨r,_,rfl⟩;exact l (_mgo c (_mv _)))
   qE (fun z hz kk=>by
    rw[_mm0] at hz;rcases hz with ⟨r,_,rfl⟩
    exact (_ms kk).2 (_mgo c (_mv _)))
   (by rw[qn];exact qF) qo)
 let S:_F V:=(univ:_F (Fin (p - 1))).image (fun j=>c ⟨2*j.val,by omega⟩);let S_odd:_F V:=(univ:_F (Fin (p - 1))).image (fun j=>c ⟨2*j.val+1,by omega⟩);have q:S⊆VC:=_isi fun j _=>_mgo c (_mv _);have g:S_odd⊆VC:=_isi fun j _=>_mgo c (_mv _);have qh:S.card=p - 1:=by rw[_cii _ (fun a b h=>_fx (by have:=_cv (hc.2.1 h);dsimp only at this;omega)),_ccu,_fcf]
 have qc:Disjoint S S_odd:=_dlr fun _ h1 h2=>by
  rw[_mg0] at h1 h2;rcases h1 with ⟨a,_,rfl⟩;rcases h2 with ⟨b,_,ks⟩
  have:=_cv (hc.2.1 ks);dsimp only at this;omega
 set k0:=U.card - (m - 1);have qv:=_Q Hᶜ (X:=S) (Y:=U) (k:=k0) (by omega) (by have:=d.hm;omega) (by have:=d.hm;omega) (fun s hs=>q6 s (q hs));rw[qh] at qv;obtain ⟨sB,tB,qg⟩:=qv;let T:=univ.image tB;have k1:T⊆U:=_isi fun i _=>qg.2.2.2.2.1 i;have kl:T.card=p - 1:=by rw[_cii _ qg.2.2.1,_cfn]
 have qs:univ.image sB=S :=
  _eqc (_isi fun i _=>qg.2.2.2.1 i) (by rw[_cii _ qg.2.1,_cfn,qh])
 have q9:Disjoint S T:=f.mono q k1
 have hcB':_l Hᶜ S T (p - 1) sB tB :=
  ⟨qg.1,qg.2.1,qg.2.2.1,qg.2.2.2.1,fun i=>_mgo tB (_mv i),qg.2.2.2.2.2.1,qg.2.2.2.2.2.2⟩
 have qm:Disjoint T d.WB:=_dlr fun t kr k5=>by
  obtain ⟨j,_,rfl⟩:=_mg kr;have qV:=hcB'.symm
  obtain ⟨ps,qb,ku,qe,h0,_,qa⟩:=_D q9.symm qV
   ⟨(p - 1 - 1 - j.val+1)%(p - 1),_nl _ (by omega)⟩
  have kn:ps[0]'(by omega)∈S:=by rw[h0];exact qg.2.2.2.1 _
  have q5:ps[ps.length - 1]'(by omega)=tB j:=by
   rw[qa];dsimp only;congr 1;apply _fx;dsimp only
   have qN:(p - 1 - 1 - j.val+1)%(p - 1)+(p - 1) - 1 =
    ((p - 1 - 1 - j.val+1)%(p - 1)+(p - 2)):=by omega
   have h1:(((p - 1 - 1 - j.val+1)%(p - 1)+(p - 1) - 1)%(p - 1))=p - 1 - 1 - j.val:=by
    rw[qN,_mm,
     show p - 1 - 1 - j.val+1+(p - 2)=(p - 1 - 1 - j.val)+(p - 1) by omega,
     _am,_nm (by omega)]
   rw[h1];omega
  have qr:m<=_0 Hᶜ (U \ T) (ps[0]'(by omega)):=by
   have h1:=_q (G:=Hᶜ) (S:=U) (T:=T) (u:=ps[0]'(by omega));have h2:=q6 _ (q kn);omega
  exact qO (d.swap._rEW qb (by omega)
   (fun w hw=>by
    rw[d._sW];rcases _mu (qe w hw) with h1|h2
    . exact qE (k1 h1)
    . exact l (q h2))
   (by rw[d._sW];exact _st _ss qE)
   (fun w hw k4=>by
    rw[_ms2] at k4
    rcases _mu (qe w hw) with h1|h2
    . exact k4.2 h1
    . exact _dl f (q h2) k4.1)
   qr (by rw[q5,d._sR];exact k5))
 have qk:∀ s∈S,∀ w∈d.WB,H.Adj s w:=by
  intro s hs w hw
  by_contra ki
  have q3:Disjoint VC d.WB :=
   _dlr fun _ kt k6=>(_ms (hVC_W' kt)).2 k6
  have km:Hᶜ.Adj s w:=⟨fun h=>_dl q3 (q hs) (h▸hw),ki⟩;rw[<- qs] at hs;obtain ⟨j,_,rfl⟩:=_mg hs;obtain ⟨e,q8,q7,q2,h0,qa⟩:=_02 q9 hcB' j
  have qf:w∉e:=fun h=>by
   rcases _mu (q2 w h).1 with h1|h2
   . exact _dl q3 (q h1) hw
   . exact _dl qm h2 hw
  let q0:=e.reverse++[w]
  have ql:_8 Hᶜ e.reverse:=⟨List.nodup_reverse.mpr q8.1,fun i hi=>by
   rw[_lr] at hi;simp only[List.getElem_reverse];have ha:=q8.2 (e.length - 1 - (i+1)) (by omega);have h1:e.length - 1 - (i+1)+1=e.length - 1 - i:=(by omega);have kb:e[e.length - 1 - (i+1)+1]'(by omega)=e[e.length - 1 - i]'(by omega):=by congr 1
   rw[kb] at ha;exact ha.symm⟩
  have qi:e.reverse[e.reverse.length - 1]'(by simp[q7];omega)=sB j:=by
   simp only[_lr,List.getElem_reverse]
   have:e.length - 1 - (e.length - 1)=0:=by omega
   have kb:e[e.length - 1 - (e.length - 1)]'(by omega)=e[0]'(by omega):=(by congr 1);rw[kb,h0]
  have qD:e.reverse[0]'(by simp[q7];omega)=e[e.length - 1]'(by omega):=by simp[List.getElem_reverse]
  have qb:=_m ql (by simpa using qf) (by simp[q7];omega) (by rw[qi];exact km);let Q:=U \ insert w (T.erase (tB j));have qw:Q⊆U:=_ss
  have qt:(insert w (T.erase (tB j))).card<=p - 1:=by
   calc (insert w (T.erase (tB j))).card<=(T.erase (tB j)).card+1:=_cil _ _
     _ =p - 1:=by rw[_ce (_mgo tB (_mv j)),kl];omega
  have qB:m<=_0 Hᶜ Q (q0[0]'(by simp[q0])):=by
   have qn:q0[0]'(by simp[q0])=e[e.length - 1]'(by omega):=by dsimp only[q0];rw[List.getElem_append_left (by simp[q7];omega),qD]
   rw[qn];have qW:e[e.length - 1]'(by omega)∈S:=by rw[qa];exact qg.2.2.2.1 _
   have h1:_0 Hᶜ U (e[e.length - 1]'(by omega)) <=
    _0 Hᶜ Q (e[e.length - 1]'(by omega))+(insert w (T.erase (tB j))).card:=_q
   have h2:=q6 _ (q qW);have:=d.hm;have:=d.hp;omega
  have q5:q0[q0.length - 1]'(by simp[q0])=w :=
   _h _ _
  exact qO (d.swap._rEW (Q:=Q) qb (by simp[q7];omega)
   (fun z hz=>by
    rw[d._sW];rcases _la hz with h1|h2
    . rw[_mr] at h1;rcases _mu (q2 z h1).1 with ha|hb
      . exact l (q ha)
      . exact qE (k1 hb)
    . simp only[_ms1] at h2;exact h2▸(_mf hw).1)
   (by rw[d._sW];exact _st qw qE)
   (fun z hz qT=>by
    rw[_ms2] at qT;rcases _la hz with h1|h2
    . rw[_mr] at h1;rcases _mu (q2 z h1).1 with ha|hb
      . exact _dl f (q ha) qT.1
      . exact qT.2 (_mio (_mer ⟨(q2 z h1).2,hb⟩))
    . simp only[_ms1] at h2;exact qT.2 (h2▸_mis _ _))
   qB (by rw[q5,d._sR];exact hw))
 obtain ⟨s1,kd,s2,kh,qX⟩:=_3 (by omega:2<=S.card)
 have qj:Disjoint S d.WB:=_dlr fun _ hs k6 =>
  (_ms (hVC_W' (q hs))).2 k6
 obtain ⟨e,q8,q7,q2,_,_,_,h0,qa⟩:=_O (G:=H)
  (X:=S) (Y:=d.WB) (k:=p - 1) (by omega) qj (by omega) qz kd kh qX qk
 have qu:∀ s∈S,∃ o1∈S_odd,∃ o2∈S_odd,o1≠o2/\H.Adj s o1/\H.Adj s o2:=by
  intro s hs;rw[_mg0] at hs;rcases hs with ⟨j,_,rfl⟩;let o1:=c ⟨2*j.val+1,by omega⟩;let q1:=(j.val+(p - 1) - 1)%(p - 1);let o2:=c ⟨2*q1+1,by have:=_nl (j.val+(p - 1) - 1) (by omega:0<p - 1);omega⟩;have qI:o1∈S_odd:=_mgo _ (_mv j);have qG:o2∈S_odd:=_mgo (fun r:Fin (p - 1)=>c ⟨2*r.val+1,by omega⟩) (_mv ⟨q1,_nl _ (by omega)⟩)
  have hne:o1≠o2:=fun h=>by
   have qy:=_cv (hc.2.1 h);dsimp only[q1] at qy
   by_cases qS : j.val=0
   . rw[qS,_za,_nm (by omega)] at qy;omega
   . have qA:j.val+(p - 1) - 1=(j.val - 1)+(p - 1):=(by omega);rw[qA,_am,_nm (by omega)] at qy;omega
  have h1:H.Adj (c ⟨2*j.val,by omega⟩) o1:=by
   have ha:=hc.2.2.2 ⟨2*j.val,by omega⟩
   have qq:(⟨(2*j.val+1)%(2*p - 2),_nl _ (by omega)⟩:Fin (2*p - 2)) =
    ⟨2*j.val+1,by omega⟩:=_fx (by (try dsimp only);exact _nm (by omega))
   rw[qq] at ha;exact ha
  have h2:H.Adj (c ⟨2*j.val,by omega⟩) o2:=by
   have kg:2*q1+1<2*p - 2:=by have:=_nl (j.val+(p - 1) - 1) (by omega:0<p - 1);omega
   have ha:=hc.2.2.2 ⟨2*q1+1,kg⟩
   have qq:(⟨(2*q1+1+1)%(2*p - 2),_nl _ (by omega)⟩:Fin (2*p - 2)) =
    ⟨2*j.val,by omega⟩:=by
    apply _fx;dsimp only
    by_cases qS : j.val=0
    . have qd:q1=p - 2:=by
       dsimp only[q1];rw[qS,_za,_nm (by omega)];omega
      rw[qd,qS,show 2*(p - 2)+1+1=2*p - 2 by omega,_ms0]
    . have qd:q1=j.val - 1:=by
       dsimp only[q1];have qA:j.val+(p - 1) - 1=(j.val - 1)+(p - 1):=(by omega);rw[qA,_am,_nm (by omega)]
      rw[qd,show 2*(j.val - 1)+1+1=2*j.val by omega,_nm (by omega)]
   rw[qq] at ha;exact ha.symm
  exact ⟨o1,qI,o2,qG,hne,h1,h2⟩
 obtain ⟨o1,qI,_,_,_,qP,_⟩:=qu s1 kd;obtain ⟨ke,qY,ko,k3,qJ,qZ,k9⟩:=qu s2 kh
 have qC:∃ o2∈S_odd,o2≠o1/\H.Adj s2 o2:=by
  by_cases h1 : ke≠o1
  . exact ⟨ke,qY,h1,qZ⟩
  . push Not at h1;exact ⟨ko,k3,fun h2=>qJ (h1.trans h2.symm),k9⟩
 obtain ⟨o2,qG,k8,qR⟩:=qC
 have q4:∀ o∈S_odd,o∉e:=fun o ho qe=>by
  rcases _mu (q2 o qe) with hS|qK
  . exact _dl qc hS ho
  . exact (_ms (hVC_W' (g ho))).2 qK
 have kj:=_p q8 (q4 o1 qI) (by omega) (by rw[h0];exact qP.symm);have qp:o2∉o1::e:=by simp only[_mc,_no];exact ⟨k8,q4 o2 qG⟩
 have kq:=_m kj qp (by simp) (by rw[_t o1 e (by omega),qa];exact qR);have qn:((o1::e)++[o2])[0]'(by simp)=o1:=by simp
 have qU:((o1::e)++[o2])[((o1::e)++[o2]).length - 1]'(by simp)=o2 :=
  _h _ _
 exact qQ (d.lemma9 qx kq (by simp[q7];omega)
  (fun z hz=>by
   rcases _la hz with h1|h2
   . rcases _lc h1 with rfl|ka
     . exact l (g qI)
     . rcases _mu (q2 z ka) with hS|qK
       . exact l (q hS)
       . exact (_mf qK).1
   . rw[List.mem_singleton.mp h2];exact l (g qG))
  (by rw[qn];exact hVC_W' (g qI)) (by rw[qU];exact hVC_W' (g qG))
  (by
   have k7:(((o1::e)++[o2]).toFinset∩d.W')⊆insert o1 (insert o2 S):=by
    intro z hz;rw[_mn1,_mtf] at hz;rcases _la hz.1 with h1|h2
    . rcases _lc h1 with rfl|ka
      . exact _mis _ _
      . rcases _mu (q2 z ka) with hS|qK
        . exact _mio (_mio hS)
        . exact _fe ((_ms hz.2).2 qK)
    . rw[List.mem_singleton.mp h2];exact _mio (_mis _ _)
   calc (((o1::e)++[o2]).toFinset∩d.W').card<=(insert o1 (insert o2 S)).card:=_clc k7
     _ <=(insert o2 S).card+1:=_cil _ _
     _ <=S.card+2:=_alr (_cil _ _) 1
     _ <=m+p - 1:=by have:=d.hm;omega))
lemma lemma12 (f:_PS H n m p) (qN:p - 2<=f.WB.card) (qJ:f.WB.card<=2*p - 3) : _M H n m p:=by
 have zH:=f.hp;have zI:=f.hm;have hmp:=f.hmp;let U:=insert f.ρr f.W';have hhr_notW':f.ρr∉f.W':=fun h=>f.hr_notW (_ms h).1
 have kJ:2*m+p - 1<=f.W'.card:=by
  have hs:=_csd (_fs (fun w=>∃ a∈f.A,Hᶜ.Adj w a) f.W);change f.W'.card+f.WB.card=f.W.card at hs;have:=f._W2;omega
 have qM:3*(p - 1) - 1<=U.card:=by rw[_cin hhr_notW'];omega
 have kh:=_0A H (S:=U) (k:=p - 1) (by omega) qM
 suffices ke:∀ (c:_PS H n m p),
  p - 2<=c.WB.card->c.WB.card<=2*p - 3 ->
  (_n H c.W' (2*p - 2)\/_n Hᶜ c.W' (2*p - 2))->_M H n m p by
  have qW:∀ {H':_G V} (hC:_n H' U (2*p - 2)),
   ∃ c:_PS H n m p,p - 2<=c.WB.card/\c.WB.card<=2*p - 3/\_n H' c.W' (2*p - 2):=by
   intro H' ⟨cy,qt⟩;let VC:=univ.image cy;have qV:VC⊆U:=_isi fun i _=>qt.2.2.1 i;have qq:VC.card=2*p - 2:=by rw[_cii _ qt.2.1,_cfn]
   by_cases qH : f.ρr∈VC
   .
    obtain ⟨rr',hrr'⟩:=_cp (by have hs:=_csd qV;omega:0<(U \ VC).card);rw[_ms2] at hrr';have qB:rr'≠f.ρr:=fun h=>hrr'.2 (h▸qH)
    have hrr'_W':rr'∈f.W':=by
     rcases _mi hrr'.1 with h1|h2
     . exact _fe (qB h1)
     . exact h2
    let c':_PS H n m p :=
     { ρr:=rr',ρb:=f.ρb,A:=f.A,hm:=f.hm,hmn:=f.hmn,hp:=f.hp,hmp:=f.hmp,hN1:=f.hN1,hN2:=f.hN2,hAcard:=f.hAcard,hA_red:=fun a ha=>f._wA hrr'_W' ha,hA_blue:=f.hA_blue }
    have kc:c'.W=insert f.ρr (f.W.erase rr'):=by
     ext v;simp only[c',W,_ms2,_mv,_ta,_mi0,_me0,_no];have qk:rr'∈f.W:=(_ms hrr'_W').1;constructor
     . rintro ⟨h1,h2,h3⟩
       by_cases zg : v=f.ρr
       . exact Or.inl zg
       . exact Or.inr ⟨h1,zg,h2,h3⟩
     . rintro (rfl|⟨h1,h2,h3,h4⟩)
       . exact ⟨qB.symm,f.hne,f.hr_notA⟩
       . exact ⟨h1,h3,h4⟩
    have qj:c'.WB=f.WB:=by
     ext v;simp only[WB,_mf0,kc,_mi0,_me0];constructor
     . rintro ⟨rfl|⟨_,kd⟩,a,ha,ku⟩
       . exact _fe (ku.2 (f.hA_red a ha))
       . exact ⟨kd,a,ha,ku⟩
     . rintro ⟨kd,a,ha,ku⟩;refine ⟨Or.inr ⟨fun h=>(_ms hrr'_W').2 (h▸_mfr ⟨kd,a,ha,ku⟩),kd⟩,a,ha,ku⟩
    have kk:c'.W'=insert f.ρr (f.W'.erase rr'):=by
     ext v;simp only[W',_ms2,kc,qj,_mi0,_me0];constructor
     . rintro ⟨rfl|⟨h1,h2⟩,zz⟩
       . exact Or.inl rfl
       . exact Or.inr ⟨h1,h2,zz⟩
     . rintro (rfl|⟨h1,h2,h3⟩)
       . exact ⟨Or.inl rfl,fun h=>f.hr_notW (_mf h).1⟩
       . exact ⟨Or.inr ⟨h1,h2⟩,h3⟩
    have hVC_sub_W':VC⊆c'.W':=fun v hv=>by
     rw[kk];rcases _mi (qV hv) with rfl|hvW'
     . exact _mis _ _
     . exact _mio (_mer ⟨fun h=>hrr'.2 (h▸hv),hvW'⟩)
    exact ⟨c',by rw[qj];exact qN,by rw[qj];exact qJ,
     ⟨cy,qt.1,qt.2.1,fun i=>hVC_sub_W' (_mgo cy (_mv i)),qt.2.2.2⟩⟩
   . have hVC_sub_W':VC⊆f.W':=fun v hv=>by
      rcases _mi (qV hv) with rfl|hvW'
      . exact _fe (qH hv)
      . exact hvW'
     exact ⟨f,qN,qJ,⟨cy,qt.1,qt.2.1,fun i=>hVC_sub_W' (_mgo cy (_mv i)),qt.2.2.2⟩⟩
  rcases kh with hR|hB
  . obtain ⟨c',kE,kq,kS⟩:=qW (by simpa[show 2*(p - 1)=2*p - 2 by omega] using hR);exact ke c' kE kq (Or.inl kS)
  . obtain ⟨c',kE,kq,kZ⟩:=qW (by simpa[show 2*(p - 1)=2*p - 2 by omega] using hB);exact ke c' kE kq (Or.inr kZ)
 intro c kE kq kx;rcases kx with kS|kZ
 . exact c.lemma10 kE kq kS
 by_contra kH;have k9:¬ _E H n m p:=fun h=>kH (Or.inl h);have kB:¬ _E Hᶜ n m p:=fun h=>kH (Or.inr h);rcases kZ with ⟨cy,qt⟩;let VC:_F V:=univ.image cy;have hVC_W':VC⊆c.W':=_isi fun i _=>qt.2.2.1 i;have o:VC⊆c.W:=_st hVC_W' _ss;have qq:VC.card=2*p - 2:=(by rw[_cii _ qt.2.1,_cfn]);have g:Disjoint VC c.WB:=_dlr fun _ h1 h2=>(_ms (hVC_W' h1)).2 h2;let U:=c.W \ VC;have k1:U⊆c.W:=_ss
 have qM:2*m+p - 2<=U.card:=by
  have hs:=_csd o;change U.card+VC.card=c.W.card at hs;have:=c._W2;omega
 have l:Disjoint VC U:=_dlr fun _ h1 h2=>(_ms h2).2 h1;let Tidx:_F (Fin (2*p - 2)):=univ.filter (fun i=>∃ w∈c.WB,Hᶜ.Adj (cy i) w)
 by_cases kF : p - 1<=Tidx.card
 .
  obtain ⟨T0,kl,k5⟩:=_esc kF
  let e:Fin (2*p - 2)->Fin (2*p - 2) :=
   fun i=>⟨(i.val+2)%(2*p - 2),_nl _ (by omega)⟩
  have qv:Injective e:=fun i j zp=>by
   have h1:(i.val+2)%(2*p - 2)=(j.val+2)%(2*p - 2):=_cv zp
   have h2:((i.val+2)%(2*p - 2)+(2*p - 4))%(2*p - 2) =
    ((j.val+2)%(2*p - 2)+(2*p - 4))%(2*p - 2):=by rw[h1]
   rw[_mm,_mm,
    show i.val+2+(2*p - 4)=i.val+(2*p - 2) by omega,
    show j.val+2+(2*p - 4)=j.val+(2*p - 2) by omega,
    _am,_am,_nm i.isLt,_nm j.isLt] at h2
   exact _fx h2
  let S:_F V:=(T0.image e).image cy;have q8:S⊆VC:=_isi fun j _=>_mgo cy (_mv _);have qi:S.card=p - 1:=by rw[_cii _ qt.2.1,_cii _ qv,k5]
  have qC:∀ s∈S,U.card - (m - 1)<=_0 H U s:=by
   intro s hs;have zs:=_5 (G:=H) (S:=U) (_dl l (q8 hs))
   by_contra zF;have kj:m<=_0 Hᶜ U s:=(by omega);rw[_mg0] at hs;rcases hs with ⟨zE,kt,rfl⟩;rw[_mg0] at kt;rcases kt with ⟨i0,kU,rfl⟩;obtain ⟨w,qE,kv⟩:=(_mf (kl kU)).2;obtain ⟨a0,qX,z3⟩:=(_mf qE).2;have ky:=qt.rotate (e i0).val;let q3:List V:=(List.finRange (2*p - 3)).map (fun r=>cy ⟨(r.val+(e i0).val)%(2*p - 2),_nl _ (by omega)⟩);have q6:q3.length=2*p - 3:=by simp[q3]
   have q0:_8 Hᶜ q3:=⟨(_nf0 _).map (fun a b zv=>by
    have:=ky.2.1 (a₁:=⟨a.val,by omega⟩) (a₂:=⟨b.val,by omega⟩) zv
    exact _fx (by have:=_cv this;dsimp only at this;exact this)),fun r hr=>by
    simp only[q3,_gm,List.getElem_finRange];have ha:=ky.2.2.2 ⟨r,by omega⟩
    have kn:(⟨(r+1)%(2*p - 2),_nl _ (by omega)⟩:Fin (2*p - 2))=⟨r+1,by omega⟩ :=
     _fx (by (try dsimp only);exact _nm (by omega))
    rw[kn] at ha;exact ha⟩
   let z:=cy ⟨(i0.val+1)%(2*p - 2),_nl _ (by omega)⟩
   have qz:z∉q3:=fun hz=>by
    rw[_mm0] at hz;rcases hz with ⟨r,_,hr⟩;have ki:=_cv (qt.2.1 hr);dsimp only[e] at ki;rw[_am0,_mm1,<- _am0] at ki
    have h3:((r.val+(i0.val+2))%(2*p - 2)+(2*p - 2 - (i0.val+1)%(2*p - 2)))%(2*p - 2) =
     ((i0.val+1)%(2*p - 2)+(2*p - 2 - (i0.val+1)%(2*p - 2)))%(2*p - 2):=by rw[ki]
    have zi:(i0.val+1)%(2*p - 2)<2*p - 2:=_nl _ (by omega);have zl:((i0.val+1)%(2*p - 2)+(2*p - 2 - (i0.val+1)%(2*p - 2)))%(2*p - 2)=0:=(by rw[show (i0.val+1)%(2*p - 2)+(2*p - 2 - (i0.val+1)%(2*p - 2))=2*p - 2 by omega,_ms0]);rw[zl,_mm] at h3
    have kg:(r.val+(i0.val+2)+(2*p - 2 - (i0.val+1)%(2*p - 2)))%(2*p - 2) =
     (r.val+1)%(2*p - 2):=by
     by_cases kM : i0.val+1<2*p - 2
     . rw[_nm kM,
        show r.val+(i0.val+2)+(2*p - 2 - (i0.val+1))=(r.val+1)+(2*p - 2) by omega,
        _am]
     . rw[show i0.val+1=2*p - 2 by omega,_ms0,_sz,
        show r.val+(i0.val+2)+(2*p - 2)=(r.val+1)+(2*p - 2)*2 by omega,
        Nat.add_mul_mod_self_left]
    rw[kg,_nm (by omega)] at h3;omega
   have qI:q3[0]'(by omega)=cy (e i0):=by
    simp only[q3,_gm,List.getElem_finRange];congr 1;exact _fx (by simp only[_vc,_za];exact _nm (e i0).isLt)
   have k2:q3[q3.length - 1]'(by omega)=cy i0:=by
    simp only[q3,_gm,List.getElem_finRange,q6];congr 1;apply _fx;simp only[e,_vc]
    rw[_am0,_mm1,<- _am0,
     show 2*p - 3 - 1+(i0.val+2)=i0.val+(2*p - 2) by omega,
     _am,_nm i0.isLt]
   have zu:Hᶜ.Adj (cy (e i0)) z:=by
    have ha:=qt.2.2.2 ⟨(i0.val+1)%(2*p - 2),_nl _ (by omega)⟩;have kn:(⟨((i0.val+1)%(2*p - 2)+1)%(2*p - 2),_nl _ (by omega)⟩:Fin (2*p - 2))=e i0:=by apply _fx;dsimp only[e];rw[_mm]
    rw[kn] at ha;exact ha.symm
   have qS:([w,a0,c.ρb]:List V).Nodup:=by
    simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];exact ⟨⟨fun h=>_dl c._dAW qX (h▸(_mf qE).1),fun h=>c.hb_notW (h.symm▸(_mf qE).1)⟩,fun h=>c.hb_notA (h▸qX)⟩
   have qu:_8 Hᶜ [w,a0,c.ρb]:=⟨qS,fun r hr=>by
    simp only[_l1,_l0] at hr;have zC:r<2:=by omega
    interval_cases r
    . exact z3
    . exact (c.hA_blue a0 qX).symm⟩
   have q5:∀ v∈q3,v∈VC:=fun v hv=>by
    rw[_mm0] at hv;rcases hv with ⟨r,_,rfl⟩;exact _mgo cy (_mv _)
   have k6:∀ x∈q3,x∉([w,a0,c.ρb]:List V):=fun x hx zd=>by
    simp only[_mc,_mn0,_of] at zd;rcases zd with rfl|rfl|rfl
    . exact _dl g (q5 x hx) qE
    . exact _dl c._dAW qX (o (q5 x hx))
    . exact c.hb_notW (o (q5 c.ρb hx))
   have qd:=_j q0 qu k6 (by omega) (by simp) (by rw[k2];exact kv);let L0:=insert z ((_2 Hᶜ U (cy (e i0))).erase w);let L1:=c.A.erase a0;have k7:z∉U:=fun h=>_dl l (_mgo cy (_mv _)) h
   have q7:m<=L0.card:=by
    rw[_cin (fun h=>k7 (_4 (_me h).2))]
    have:=pred_card_le_card_erase (s:=_2 Hᶜ U (cy (e i0))) (a:=w);unfold _0 at kj;omega
   have kw:_E Hᶜ m n p:=_e (by omega) qd (by simp[q6];omega) (L0:=L0) (L1:=L1) q7 (by rw[_ce qX,c.hAcard];omega) (Finset.disjoint_insert_left.mpr ⟨fun h=>_dl c._dAW (_me h).2 (o (_mgo cy (_mv _))),c._dAW.symm.mono (_st (_es _ _) (_st _4 k1)) (_es _ _)⟩)
    (fun x hx kK=>by
     rcases _mi kK with rfl|hx'
     . rcases _la hx with h1|h2
       . exact qz h1
       . simp only[_mc,_mn0,_of] at h2;rcases h2 with zm|zn|zq
         . exact _dl g (zm▸_mgo cy (_mv _)) qE
         . exact _dl c._dAW (zn▸qX) (o (_mgo cy (_mv _)))
         . exact c.hb_notW (zq▸o (_mgo cy (_mv _)))
     . have kR:x∈U:=_4 (_me hx').2;rcases _la hx with h1|h2
       . exact _dl l (q5 x h1) kR
       . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl|rfl
         . exact (_me hx').1 rfl
         . exact _dl c._dAW qX (k1 kR)
         . exact c.hb_notW (k1 kR))
    (fun x hx kK=>by
     have kW:=(_me kK).2;rcases _la hx with h1|h2
     . exact _dl c._dAW kW (o (q5 x h1))
     . simp only[_mc,_mn0,_of] at h2;rcases h2 with rfl|rfl|rfl
       . exact _dl c._dAW kW (_mf qE).1
       . exact (_me kK).1 rfl
       . exact c.hb_notA kW)
    (fun x hx=>by
     rw[List.getElem_append_left (by omega),qI];rcases _mi hx with rfl|hx'
     . exact zu
     . exact (_1.mp (_me hx').2).2)
    (fun x hx=>by
     rw[_g q3 [w,a0,c.ρb] (by simp)]
     exact c.hA_blue x (_me hx).2)
   exact kB kw.swap_nm
  set k0:=U.card - (m - 1);have kb:=_Q H (X:=S) (Y:=U) (k:=k0) (by omega) (by omega) (by omega) qC;rw[qi] at kb;obtain ⟨sR,rR,qD⟩:=kb;let R:=univ.image rR;have ko:R⊆U:=_isi fun i _=>qD.2.2.2.2.1 i;have ze:R.card=p - 1:=(by rw[_cii _ qD.2.2.1,_cfn]);have qb:Disjoint S R:=l.mono q8 ko
  have hcR':_l H S R (p - 1) sR rR :=
   ⟨qD.1,qD.2.1,qD.2.2.1,qD.2.2.2.1,fun i=>_mgo rR (_mv i),qD.2.2.2.2.2.1,qD.2.2.2.2.2.2⟩
  have qK:∀ r∈R,∀ a∈c.A,Hᶜ.Adj r a:=by
   intro r hr a ha;refine ⟨fun h=>_dl c._dAW ha (h▸k1 (ko hr)),fun z2=>?_⟩;obtain ⟨j,_,rfl⟩:=_mg hr;have kL:=hcR'.symm
   obtain ⟨ps,qd,kG,qU,h0,_,qc⟩:=_D qb.symm kL
    ⟨(p - 1 - 1 - j.val+1)%(p - 1),_nl _ (by omega)⟩
   have zr:ps[0]'(by omega)∈S:=by rw[h0];exact qD.2.2.2.1 _
   have qP:ps[ps.length - 1]'(by omega)=rR j:=by
    rw[qc];dsimp only;congr 1;apply _fx;dsimp only
    have kA:(p - 1 - 1 - j.val+1)%(p - 1)+(p - 1) - 1 =
     ((p - 1 - 1 - j.val+1)%(p - 1)+(p - 2)):=by omega
    have h1:(((p - 1 - 1 - j.val+1)%(p - 1)+(p - 1) - 1)%(p - 1))=p - 1 - 1 - j.val:=by
     rw[kA,_mm,
      show p - 1 - 1 - j.val+1+(p - 2)=(p - 1 - 1 - j.val)+(p - 1) by omega,
      _am,_nm (by omega)]
    rw[h1];omega
   have qZ:m<=_0 H (U \ R) (ps[0]'(by omega)):=by
    have h1:=_q (G:=H) (S:=U) (T:=R) (u:=ps[0]'(by omega));have h2:=qC _ zr;omega
   exact k9 (c._rEW qd (by omega)
    (fun w hw=>by
     rcases _mu (qU w hw) with h1|h2
     . exact k1 (ko h1)
     . exact o (q8 h2))
    (_st _ss k1)
    (fun w hw kX=>by
     rw[_ms2] at kX
     rcases _mu (qU w hw) with h1|h2
     . exact kX.2 h1
     . exact _dl l (q8 h2) kX.1)
    qZ (by rw[qP];exact _mfr ⟨k1 (ko hr),a,ha,z2⟩))
  obtain ⟨a0,qX⟩:=_cp (by have:=c.hAcard;omega:0<c.A.card);have ks:S⊆c.WR:=fun s hs=>_mfr ⟨o (q8 hs),a0,qX,c._wA (hVC_W' (q8 hs)) qX⟩
  rcases c._pS (_st q8 o) (_st ko k1) qb
   qi ze ks ⟨sR,rR,hcR'⟩ with hdone|⟨D,hDU,hDc,hC''_RD,hDA_red⟩
  . exact kH hdone
  have zA:D⊆c.W:=_st hDU _ss;have zo:Disjoint D S:=_dlr fun _ hd hs=>(_ms (hDU hd)).2 (_mul _ hs);have zy:Disjoint D R:=_dlr fun _ hd hr=>(_ms (hDU hd)).2 (_mur _ hr);exact kH (c.lemma5 zA (_st q8 o) (_st ko k1) zo zy qb hDc qi ze hDA_red (fun s hs a ha=>c._wA (hVC_W' (q8 hs)) ha) qK ⟨sR,rR,hcR'⟩ hC''_RD.symm)
 .
  let S':=VC \ (Tidx.image cy);have qA:S'⊆VC:=_ss;have hS'_W':S'⊆c.W':=_st qA hVC_W'
  have qL:p<=S'.card:=by
   have ql:Tidx.image cy⊆VC:=Finset.image_subset_image (_su _);have hs:=_csd ql;rw[_cii _ qt.2.1,qq] at hs;change S'.card+Tidx.card=2*p - 2 at hs;omega
  have d:∀ s∈S',∀ w∈c.WB,H.Adj s w:=fun s hs w hw=>by
   rw[_ms2] at hs;obtain ⟨i,_,rfl⟩:=_mg hs.1
   by_contra zk;exact hs.2 (_mgo cy (_mfr ⟨_mv i,w,hw,⟨fun h=>_dl g (_mgo cy (_mv i)) (h▸hw),zk⟩⟩))
  have q2:Disjoint S' c.WB:=g.mono qA le_rfl
  by_cases km : p - 1<=c.WB.card
  . obtain ⟨s1,zc,s2,zj,kN⟩:=_3 (by omega:2<=S'.card)
    obtain ⟨ps,qd,kG,qU,_,zb,_,h0,qc⟩:=_O (G:=H)
     (X:=S') (Y:=c.WB) (k:=p) (by omega) q2 qL km zc zj kN d
    have kY:(ps.toFinset∩c.W').card<=m+p - 1:=by
     have ql:ps.toFinset∩c.W'⊆ps.toFinset∩S':=fun z hz=>by
      rw[_mn1,_mtf] at hz ⊢;rcases _mu (qU z hz.1) with h1|h2
      . exact ⟨hz.1,h1⟩
      . exact _fe ((_ms hz.2).2 h2)
     have zD:=_clc ql
     have:=c.hmp;omega
    exact k9 (c.lemma9 kq qd kG
     (fun z hz=>by
      rcases _mu (qU z hz) with h1|h2
      . exact o (qA h1)
      . exact (_mf h2).1)
     (by rw[h0];exact hS'_W' zc) (by rw[qc];exact hS'_W' zj) kY)
  have qj:c.WB.card=p - 2:=by omega
  have kp:2*m+2*p - 2<=c.W'.card:=by
   have hs:=_csd (_fs (fun w=>∃ a∈c.A,Hᶜ.Adj w a) c.W);change c.W'.card+c.WB.card=c.W.card at hs;have:=c._W2;omega
  have q4:∀ x∈c.W',∀ y∈insert c.ρb c.W',¬ H.Adj x y:=by
   intro x hxW' y z9 kT;have qw:x≠y:=H.ne_of_adj kT
   have q1:y∉c.A:=fun h=>by
    rcases _mi z9 with rfl|hyW'
    . exact c.hb_notA h
    . exact _dl c._dAW h (_ms hyW').1
   have qs:y∉c.WB:=fun h=>by
    rcases _mi z9 with rfl|hyW'
    . exact c.hb_notW (_mf h).1
    . exact (_ms hyW').2 h
   obtain ⟨a1,qr,a2,qn,k3⟩:=_3 (by rw[c.hAcard];have:=c.hmn;omega:2<=c.A.card)
   by_cases z6 : p - 1<=((S'.erase x).erase y).card
   . obtain ⟨S'',qm,qQ⟩:=_esc z6;obtain ⟨w1'',hw1'',w2'',hw2'',hw12''⟩:=_3 (by omega:2<=S''.card);have hS''_S':S''⊆S':=_st qm (_st (_es _ _) (_es _ _));have hS''_W':S''⊆c.W':=_st hS''_S' hS'_W';obtain ⟨q3,q0,q6,q,_,_,_,h0,qc⟩:=_O (G:=H) (X:=S'') (Y:=c.WB) (k:=p - 1) (by omega) (q2.mono hS''_S' le_rfl) (by omega) (by omega) hw1'' hw2'' hw12'' (fun s hs w hw=>d s (hS''_S' hs) w hw);have hx_notS'':x∉S'':=fun h=>(_me (_me (qm h)).2).1 rfl;have hy_notS'':y∉S'':=fun h=>(_me (qm h)).1 rfl
     have qg:([x,a1]:List V).Nodup:=by
      have hne:x≠a1:=fun h=>_dl c._dAW qr (h▸(_ms hxW').1);simp[hne]
     have qa:_8 H [x,a1]:=⟨qg,fun i hi=>by
      simp only[_l1,_l0] at hi;have kU:i=0:=(by omega);subst kU
      exact c._wA hxW' qr⟩
     have q9:∀ z∈([x,a1]:List V),z∉q3:=fun z hz qY=>by
      simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl
      . rcases _mu (q z qY) with h1|h2
        . exact hx_notS'' h1
        . exact (_ms hxW').2 h2
      . rcases _mu (q z qY) with h1|h2
        . exact _dl c._dAW qr (_ms (hS''_W' h1)).1
        . exact _dl c._dAW qr (_mf h2).1
     have kQ:=_j qa q0 q9 (by simp) (by omega) (by rw[h0];exact (c._wA (hS''_W' hw1'') qr).symm)
     have qR:a2∉[x,a1]++q3:=fun h=>by
      rcases _la h with h1|h2
      . simp only[_mc,_mn0,_of] at h1;rcases h1 with qf|qy
        . exact _dl c._dAW qn (qf▸(_ms hxW').1)
        . exact k3 qy.symm
      . rcases _mu (q a2 h2) with ha|hb
        . exact _dl c._dAW qn (_ms (hS''_W' ha)).1
        . exact _dl c._dAW qn (_mf hb).1
     have z1:=_m kQ qR (by simp) (by
      rw[_g [x,a1] q3 (by omega),qc]
      exact c._wA (hS''_W' hw2'') qn)
     let L0:=insert y ((c.A.erase a1).erase a2);let L1:=c.W' \ insert x (insert y S'');have q7:n<=L0.card:=by rw[_cin (fun h=>q1 (_me (_me h).2).2),_ce (_mer ⟨k3.symm,qn⟩),_ce qr,c.hAcard];omega
     have qh:m<=L1.card:=by
      have ql:(insert x (insert y S''))∩c.W'⊆c.W':=_isr
      have qT:(insert x (insert y S'')).card<=p+1 :=
       _lt0 (_cil _ _) (_alr (_lt0 (_cil _ _) (by omega)) 1)
      have hs:=_csd ql;have z5:c.W' \ insert x (insert y S'')=c.W' \ (insert x (insert y S'')∩c.W'):=by ext z;simp
      dsimp only[L1];rw[z5];have:(insert x (insert y S'')∩c.W').card<=p+1 :=
       _lt0 (_clc _isl) qT
      omega
     have qx:Disjoint L0 L1:=Finset.disjoint_insert_left.mpr
      ⟨fun h=>(_ms h).2 (_mio (_mis _ _)),c._dAW.mono (_st (_es _ _) (_es _ _)) (_st _ss _ss)⟩
     exact k9 (_e (by omega) z1 (by simp[q6];omega) q7 qh qx
      (fun z hz qG=>by
       rcases _mi qG with rfl|hzA'
       . rcases _la hz with h1|h2
         . rcases _la h1 with qf|qy
           . simp only[_mc,_mn0,_of] at qf;rcases qf with zx|kf
             . exact qw zx.symm
             . exact q1 (kf▸qr)
           . rcases _mu (q z qy) with ha|hb
             . exact hy_notS'' ha
             . exact qs hb
         . simp only[_ms1] at h2;exact q1 (h2▸qn)
       . have qe:=(_me (_me hzA').2).2;rcases _la hz with h1|h2
         . rcases _la h1 with qf|qy
           . simp only[_mc,_mn0,_of] at qf;rcases qf with rfl|rfl
             . exact _dl c._dAW qe (_ms hxW').1
             . exact (_me (_me hzA').2).1 rfl
           . rcases _mu (q z qy) with ha|hb
             . exact _dl c._dAW qe (_ms (hS''_W' ha)).1
             . exact _dl c._dAW qe (_mf hb).1
         . simp only[_ms1] at h2;exact (_me hzA').1 h2)
      (fun z hz qG=>by
       have hzW':=(_ms qG).1;have kr:=(_ms qG).2;rcases _la hz with h1|h2
       . rcases _la h1 with qf|qy
         . simp only[_mc,_mn0,_of] at qf;rcases qf with rfl|rfl
           . exact kr (_mis _ _)
           . exact _dl c._dAW qr (_ms hzW').1
         . rcases _mu (q z qy) with ha|hb
           . exact kr (_mio (_mio ha))
           . exact (_ms hzW').2 hb
       . simp only[_ms1] at h2;exact _dl c._dAW qn (h2▸(_ms hzW').1))
      (fun z hz=>by
       have qI:(([x,a1]++q3)++[a2])[0]'(by simp)=x:=(by simp);rw[qI];rcases _mi hz with rfl|hzA'
       . exact kT
       . exact c._wA hxW' (_me (_me hzA').2).2)
      (fun z hz=>by
       rw[_h]
       exact (c._wA (_ms hz).1 qn).symm))
   .
    have kC:S'.card - 2<=((S'.erase x).erase y).card:=by
     have h1:=pred_card_le_card_erase (s:=S') (a:=x);have h2:=pred_card_le_card_erase (s:=S'.erase x) (a:=y);omega
    have ka:S'.card=p:=by omega
    have hxS':x∈S':=by
     by_contra kz
     have:(S'.erase x).card=S'.card:=by rw[_cme kz]
     have:=pred_card_le_card_erase (s:=S'.erase x) (a:=y);omega
    have hyS':y∈S':=by
     by_contra kD
     have:((S'.erase x).erase y).card=(S'.erase x).card:=by rw[_cme (fun h=>kD (_me h).2)]
     rw[_ce hxS'] at this;omega
    let S'':=(S'.erase x).erase y;have qQ:S''.card=p - 2:=by rw[_ce (_mer ⟨qw.symm,hyS'⟩),_ce hxS',ka];omega
    obtain ⟨z0,qF⟩:=_cp (by have hs:=_csd hS'_W';omega:0<(c.W' \ S').card);rw[_ms2] at qF;obtain ⟨s0,z8⟩:=_cp (by omega:0<S''.card);obtain ⟨b0,z7⟩:=_cp (by omega:0<c.WB.card);have hS''_S':S''⊆S':=_st (_es _ _) (_es _ _);obtain ⟨q3,q0,q6,q,h0,qc⟩:=_B (G:=H) (X:=S'') (Y:=c.WB) (k:=p - 2) (by omega) (q2.mono hS''_S' le_rfl) (by omega) (by omega) z8 z7 (fun s hs w hw=>d s (hS''_S' hs) w hw)
    have qg:([a1,z0,a2]:List V).Nodup:=by
     simp only[_nd1,_mc,_mn0,_of,_no,_nf,_nd0,_at];exact ⟨⟨fun h=>_dl c._dAW qr (h▸(_ms qF.1).1),k3⟩,fun h=>_dl c._dAW qn (h.symm▸(_ms qF.1).1)⟩
    have qa:_8 H [a1,z0,a2]:=⟨qg,fun i hi=>by
     simp only[_l1,_l0] at hi;have zG:i<2:=by omega
     interval_cases i
     . exact (c._wA qF.1 qr).symm
     . exact c._wA qF.1 qn⟩
    have q9:∀ z∈([a1,z0,a2]:List V),z∉q3:=fun z hz qY=>by
     simp only[_mc,_mn0,_of] at hz;rcases hz with rfl|rfl|rfl
     . rcases _mu (q z qY) with h1|h2
       . exact _dl c._dAW qr (_ms (hS'_W' (hS''_S' h1))).1
       . exact _dl c._dAW qr (_mf h2).1
     . rcases _mu (q z qY) with h1|h2
       . exact qF.2 (hS''_S' h1)
       . exact (_ms qF.1).2 h2
     . rcases _mu (q z qY) with h1|h2
       . exact _dl c._dAW qn (_ms (hS'_W' (hS''_S' h1))).1
       . exact _dl c._dAW qn (_mf h2).1
    have kQ:=_j qa q0 q9 (by simp) (by omega) (by rw[h0];exact (c._wA (hS'_W' (hS''_S' z8)) qn).symm)
    have k8:x∉[a1,z0,a2]++q3:=fun h=>by
     rcases _la h with h1|h2
     . simp only[_mc,_mn0,_of] at h1;rcases h1 with qf|qy|zt
       . exact _dl c._dAW qr (qf▸(_ms hxW').1)
       . exact qF.2 (qy▸hxS')
       . exact _dl c._dAW qn (zt▸(_ms hxW').1)
     . rcases _mu (q x h2) with ha|hb
       . exact (_me (_me ha).2).1 rfl
       . exact (_ms hxW').2 hb
    have z1:=_m kQ k8 (by simp) (by
     rw[_g [a1,z0,a2] q3 (by omega),qc]
     exact (d x hxS' b0 z7).symm)
    let L0:=c.W' \ insert z0 S';let L1:=insert y ((c.A.erase a1).erase a2)
    have q7:m<=L0.card:=by
     have ql:insert z0 S'⊆c.W':=_is qF.1 hS'_W';have hs:=_csd ql;rw[_cin qF.2,ka] at hs;change L0.card+(p+1)=c.W'.card at hs;omega
    have qh:n<=L1.card:=by rw[_cin (fun h=>q1 (_me (_me h).2).2),_ce (_mer ⟨k3.symm,qn⟩),_ce qr,c.hAcard];omega
    have qx:Disjoint L0 L1:=Finset.disjoint_insert_right.mpr
     ⟨fun h=>(_ms h).2 (_mio hyS'),c._dAW.symm.mono (_st _ss _ss) (_st (_es _ _) (_es _ _))⟩
    have hmn:_E H m n p:=_e (by omega) z1 (by simp[q6];omega) q7 qh qx
     (fun z hz qG=>by
      have hzW':=(_ms qG).1;have kr:=(_ms qG).2;rcases _la hz with h1|h2
      . rcases _la h1 with qf|qy
        . simp only[_mc,_mn0,_of] at qf;rcases qf with rfl|rfl|rfl
          . exact _dl c._dAW qr (_ms hzW').1
          . exact kr (_mis _ _)
          . exact _dl c._dAW qn (_ms hzW').1
        . rcases _mu (q z qy) with ha|hb
          . exact kr (_mio (hS''_S' ha))
          . exact (_ms hzW').2 hb
      . simp only[_ms1] at h2;exact kr (h2▸_mio hxS'))
     (fun z hz qG=>by
      rcases _mi qG with rfl|hzA'
      . rcases _la hz with h1|h2
        . rcases _la h1 with qf|qy
          . simp only[_mc,_mn0,_of] at qf;rcases qf with kf|zB|kV
            . exact q1 (kf▸qr)
            . exact qF.2 (zB▸hyS')
            . exact q1 (kV▸qn)
          . rcases _mu (q z qy) with ha|hb
            . exact (_me ha).1 rfl
            . exact qs hb
        . simp only[_ms1] at h2;exact qw h2.symm
      . have qe:=(_me (_me hzA').2).2;rcases _la hz with h1|h2
        . rcases _la h1 with qf|qy
          . simp only[_mc,_mn0,_of] at qf;rcases qf with rfl|rfl|rfl
            . exact (_me (_me hzA').2).1 rfl
            . exact _dl c._dAW qe (_ms qF.1).1
            . exact (_me hzA').1 rfl
          . rcases _mu (q z qy) with ha|hb
            . exact _dl c._dAW qe (_ms (hS'_W' (hS''_S' ha))).1
            . exact _dl c._dAW qe (_mf hb).1
        . simp only[_ms1] at h2;exact _dl c._dAW qe (h2▸(_ms hxW').1))
     (fun z hz=>by
      have qI:(([a1,z0,a2]++q3)++[x])[0]'(by simp)=a1:=by simp
      rw[qI];exact (c._wA (_ms hz).1 qr).symm)
     (fun z hz=>by
      rw[_h];rcases _mi hz with rfl|hzA'
      . exact kT
      . exact c._wA hxW' (_me (_me hzA').2).2)
    exact k9 hmn.swap_nm
  have qp:∀ x∈c.W',∀ y∈c.W',x≠y->Hᶜ.Adj x y:=fun x hx y hy hne =>
   ⟨hne,q4 x hx y (_mio hy)⟩
  have qO:∀ x∈c.W',Hᶜ.Adj c.ρb x:=fun x hx =>
   ⟨fun h=>c.hb_notW (h▸(_ms hx).1),fun kP=>q4 x hx c.ρb (_mis _ _) kP.symm⟩
  obtain ⟨w0,zh⟩:=_cp (by omega:0<c.W'.card)
  obtain ⟨q3,q0,q6,q,h0⟩:=_y (G:=Hᶜ) (Q:=c.W') (L:=2*p - 1)
   (by omega) (by omega) zh qp
  have k4:c.ρb∉q3:=fun h=>c.hb_notW (_ms (q _ h)).1;have qd:=_p q0 k4 (by omega) (by rw[h0];exact qO w0 zh);let L1:=c.W' \ q3.toFinset
  have zw:m<=L1.card:=by
   have ql:q3.toFinset⊆c.W':=fun z hz=>q z (_lfp hz);have hs:=_csd ql;rw[_tcn q0.1,q6] at hs;change L1.card+(2*p - 1)=c.W'.card at hs;omega
  exact kB (_e (by omega) qd (by simp[q6];omega) (L0:=c.A) (L1:=L1) (by rw[c.hAcard];omega) zw (c._dAW.mono le_rfl (_st _ss _ss))
   (fun z hz qe=>by
    rcases _lc hz with rfl|qY
    . exact c.hb_notA qe
    . exact _dl c._dAW qe (_ms (q z qY)).1)
   (fun z hz qG=>by
    rcases _lc hz with rfl|qY
    . exact c.hb_notW (_ms (_ms qG).1).1
    . exact (_ms qG).2 (_lf qY))
   (fun z hz=>by simp;exact c.hA_blue z hz)
   (fun z hz=>by
    have qo:(c.ρb::q3)[(c.ρb::q3).length - 1]'(by simp)∈q3:=by rw[_t c.ρb q3 (by omega)];exact _lg _
    exact qp _ (q _ qo) z (_ms hz).1
     (fun z5=>(_ms hz).2 (_lf (z5▸qo)))))
end _PS
theorem _0w (G:_G V) {n m p:ℕ} (hm:2<=m) (hmn:m<=n) (hp:4<=p) (hmp:p - 2<=m) (hN1:2*n+2*p - 1<=Fintype.card V) (hN2:n+2*m+3*p - 1<=Fintype.card V) (g:_k G n) : _M G n m p:=by
 rcases g with ⟨ρr,ρb,h⟩;obtain ⟨A,r,hAcard⟩:=_esc h
 let w:_PS G n m p :=
  { ρr:=ρr,ρb:=ρb,A:=A,hm:=hm,hmn:=hmn,hp:=hp,hmp:=hmp,hN1:=hN1,hN2:=hN2,hAcard:=hAcard,hA_red:=fun a ha=>(_1.mp (_mn (r ha)).1).2,hA_blue:=fun a ha=>(_1.mp (_mn (r ha)).2).2 }
 by_cases z : 2*p - 2<=w.WR.card/\2*p - 2<=w.WB.card
 . exact w.lemma6 z.1 z.2
 suffices q:∀ {H:_G V} (c:_PS H n m p),
  c.WB.card<=2*p - 3->_M H n m p by
  by_cases f : w.WB.card<=2*p - 3
  . exact q w f
  . have e:w.WR.card<=2*p - 3:=(by omega);exact (q w.swap (by rw[w._sB];exact e)).of_compl
 intro H c l
 by_cases o : p - 2<=c.WB.card
 . exact c.lemma12 o l
 . by_cases d : p - 1<=n
   . exact c.lemma7 d (by omega)
   . exact c.lemma8 (by omega) (by omega) (by omega)
end PolarCases
section NoPolarCore
variable {V:Type*}
lemma _E.of_induce {G:_G V} {U:_F V} {n m p:ℕ} (h:_E (G.induce (U:Set V)) n m p):_E G n m p:=by
 rcases h with ⟨hp,P,L0,L1,w,q,q0,f,z,o,r,h0,h1⟩
 refine ⟨hp,fun i=>(P i).1,L0.image Subtype.val,L1.image Subtype.val,fun a b g=>w (_sx g),fun i hi=>q i hi,
  by rw[_cii _ Subtype.val_injective];exact q0,
  by rw[_cii _ Subtype.val_injective];exact f,
  _dlr fun x q1 e=>by
   rcases _mg q1 with ⟨a,ha,rfl⟩;rcases _mg e with ⟨b,hb,d⟩
   have:a=b:=_sx d.symm;exact _dl z ha (this▸hb),
  fun i hi=>by
   rcases _mg hi with ⟨a,ha,l⟩;exact o i (_sx l▸ha),
  fun i hi=>by
   rcases _mg hi with ⟨a,ha,l⟩;exact r i (_sx l▸ha),
  fun x hx=>by rcases _mg hx with ⟨a,ha,rfl⟩;exact h0 a ha,
  fun x hx=>by rcases _mg hx with ⟨a,ha,rfl⟩;exact h1 a ha⟩
lemma _M.of_induce {G:_G V} {U:_F V} {n m p:ℕ} (h:_M (G.induce (U:Set V)) n m p):_M G n m p:=by
 rcases h with hR|hB
 . exact Or.inl hR.of_induce
 . right;rcases hB with ⟨hp,P,L0,L1,r,z,q2,d,w,l,o,h0,h1⟩
   have q:∀ x y:{v:V // v∈(U:Set V)},(G.induce (U:Set V))ᶜ.Adj x y->Gᶜ.Adj x.1 y.1 :=
    fun x y f=>⟨fun q4=>f.1 (_sx q4),f.2⟩
   refine ⟨hp,fun i=>(P i).1,L0.image Subtype.val,L1.image Subtype.val,fun a b e=>r (_sx e),fun i hi=>q _ _ (z i hi),
    by rw[_cii _ Subtype.val_injective];exact q2,
    by rw[_cii _ Subtype.val_injective];exact d,
    _dlr fun x q3 q0=>by
     rcases _mg q3 with ⟨a,ha,rfl⟩;rcases _mg q0 with ⟨b,hb,q1⟩
     have:a=b:=_sx q1.symm;exact _dl w ha (this▸hb),
    fun i hi=>by
     rcases _mg hi with ⟨a,ha,g⟩;exact l i (_sx g▸ha),
    fun i hi=>by
     rcases _mg hi with ⟨a,ha,g⟩;exact o i (_sx g▸ha),
    fun x hx=>by rcases _mg hx with ⟨a,ha,rfl⟩;exact q _ _ (h0 a ha),
    fun x hx=>by rcases _mg hx with ⟨a,ha,rfl⟩;exact q _ _ (h1 a ha)⟩
lemma _k.of_induce [Fintype V] {G:_G V} {U:_F V} {n:ℕ} (h:_k (G.induce (U:Set V)) n):_k G n:=by
 rcases h with ⟨ρr,ρb,q⟩;refine ⟨ρr.1,ρb.1,?_⟩;let S:=_2 (G.induce (U:Set V)) univ ρr∩_2 (G.induce (U:Set V))ᶜ univ ρb
 have z:S.image Subtype.val⊆_2 G univ ρr.1∩_2 Gᶜ univ ρb.1:=by
  intro v o;rcases _mg o with ⟨x,r,rfl⟩;rw[_mn1,_1,_1] at r ⊢;exact ⟨⟨_mv _,r.1.2⟩,⟨_mv _,⟨fun w=>r.2.2.1 (_sx w),r.2.2.2⟩⟩⟩
 have hcard':n+1<=S.card:=by convert q
 calc n+1<=S.card:=hcard'
   _ =(S.image Subtype.val).card:=(_cii _ Subtype.val_injective).symm
   _ <=(_2 G univ ρr.1∩_2 Gᶜ univ ρb.1).card:=_clc z
lemma _z {G:_G V} {S:_F V} {s L:ℕ} (l:∀ v∈S,s<=_0 G S v) {z:V} (hz:z∈S) (d:1<=L) (q0:L<=s+1) : ∃ ps:List V,_8 G ps/\∃ _hlen:ps.length=L,(∀ x∈ps,x∈S) /\ ps[0]'(by omega)=z:=by
 obtain ⟨P,e,o,w,q⟩:=_P l hz;let f:Fin L->V:=fun i=>P ⟨i.val,by omega⟩
 have r:Injective f:=fun a b g=>by
  have:=_cv (o g);dsimp only at this;exact _fx (by omega)
 let ps:List V:=(List.finRange L).map f;have h:ps.length=L:=(by simp[ps]);refine ⟨ps,⟨(_nf0 L).map r,?_⟩,h,?_,?_⟩
 . intro i hi;simp only[ps,_gm,List.getElem_finRange,f];exact q i (by omega)
 . intro x hx;rw[_mm0] at hx;rcases hx with ⟨i,_,rfl⟩;exact w _
 . simp only[ps,_gm,List.getElem_finRange,f];exact e
lemma _0f {G:_G V} {S:_F V} {t m:ℕ} (ht:1<=t) (h:t<=m+2) (q:S.card*(m+t - 2)<∑ v∈S,_0 G S v) : _0v G S t m:=by
 by_cases f : t=1
 . subst f
   have r:∃ v∈S,m<=_0 G S v:=by
    by_contra z;push Not at z
    have g:∑ v∈S,_0 G S v<=∑ _v∈S,(m - 1) :=
     _sls fun v d=>by have:=z v d;omega
    simp only[_sc,_sm] at g;rw[show m+1 - 2=m - 1 by omega] at q;omega
   obtain ⟨v,l,o⟩:=r
   refine ⟨le_rfl,fun _=>v,_2 G S v,fun a b _=>Subsingleton.elim a b,
    fun _=>l,fun i hi=>by omega,_4,o,
    fun _ w=>G.loopless.irrefl v (_1.mp w).2,
    fun x e=>(_1.mp e).2⟩
 . exact _0a (by omega) h q
lemma _T {H:_G V} {A B:_F V} (hAB:Disjoint A B) {ps:List V} (q1:_8 H ps) (q4:∀ x∈ps,x∈A∪B) (d:0<ps.length) (q5:ps[0]'d∈B) (g:ps[ps.length - 1]'(by omega)∈B) (q7:∀ i:ℕ,(hi:i+1<ps.length) -> ¬ (ps[i]'(by omega)∈A/\ps[i+1]'hi∈A)) : (ps.toFinset∩A).card<=(ps.toFinset∩B).card - 1:=by
 let w:_F (Fin ps.length):=univ.filter (fun i=>ps[i.val]'i.isLt∈A);let r:_F (Fin ps.length):=univ.filter (fun i=>ps[i.val]'i.isLt∈B)
 have z:Injective (fun i:Fin ps.length=>ps[i.val]'i.isLt) :=
  List.nodup_iff_injective_getElem.mp q1.1
 have q2:w.image (fun i:Fin ps.length=>ps[i.val]'i.isLt)=ps.toFinset∩A:=by
  ext x;simp only[w,_mg0,_mf0,_mv,_ta,_mn1,_mtf,List.mem_iff_getElem];constructor
  . rintro ⟨i,hi,rfl⟩;exact ⟨⟨i.val,i.isLt,rfl⟩,hi⟩
  . rintro ⟨⟨j,hj,rfl⟩,qb⟩;exact ⟨⟨j,hj⟩,qb,rfl⟩
 have q0:r.image (fun i:Fin ps.length=>ps[i.val]'i.isLt)=ps.toFinset∩B:=by
  ext x;simp only[r,_mg0,_mf0,_mv,_ta,_mn1,_mtf,List.mem_iff_getElem];constructor
  . rintro ⟨i,hi,rfl⟩;exact ⟨⟨i.val,i.isLt,rfl⟩,hi⟩
  . rintro ⟨⟨j,hj,rfl⟩,qc⟩;exact ⟨⟨j,hj⟩,qc,rfl⟩
 have qi:(ps.toFinset∩A).card=w.card:=(by rw[<- q2,_cii _ z]);have qj:(ps.toFinset∩B).card=r.card:=(by rw[<- q0,_cii _ z]);let q:Fin ps.length:=⟨ps.length - 1,by omega⟩;have h:q∈r:=_mfr ⟨_mv _,g⟩;let e:Fin ps.length->Fin ps.length:=fun i=>⟨i.val - 1,by omega⟩
 have l:∀ i∈w,e i∈r.erase q:=by
  intro i hi;have q3:ps[i.val]'i.isLt∈A:=(_mf hi).2
  have q8:i.val≠0:=fun h0=>by
   have f:ps[i.val]'i.isLt=ps[0]'d:=(by congr 1);exact _dl hAB q3 (f▸q5)
  have q9:i.val≠ps.length - 1:=fun hL=>by
   have f:ps[i.val]'i.isLt=ps[ps.length - 1]'(by omega):=(by congr 1);exact _dl hAB q3 (f▸g)
  refine _mer ⟨fun f=>by have:=_cv f;dsimp only[e,q] at this;omega,
   _mfr ⟨_mv _,?_⟩⟩
  rcases _mu (q4 _ (_lg (by omega:i.val - 1<ps.length))) with hA|hB
  . exfalso;have qd:=q7 (i.val - 1) (by omega);have f:ps[i.val - 1+1]'(by omega)=ps[i.val]'i.isLt:=by congr 1;omega
    exact qd ⟨hA,f▸q3⟩
  . exact hB
 have o:Set.InjOn e w:=by
  intro a ha b hb qa;have haA:ps[a.val]'a.isLt∈A:=(_mf ha).2;have qe:ps[b.val]'b.isLt∈A:=(_mf hb).2
  have qh:a.val≠0:=fun h0=>by
   have f:ps[a.val]'a.isLt=ps[0]'d:=(by congr 1);exact _dl hAB haA (f▸q5)
  have qg:b.val≠0:=fun h0=>by
   have f:ps[b.val]'b.isLt=ps[0]'d:=(by congr 1);exact _dl hAB qe (f▸q5)
  have q6:=_cv qa;dsimp only[e] at q6;exact _fx (by omega)
 have qf:w.card<=(r.erase q).card:=by
  rw[<- Finset.card_image_of_injOn o];exact _clc (_isi l)
 rw[_ce h] at qf;omega
lemma _0q {H:_G V} {B:_F V} {t:ℕ} {ps:List V} (q1:_8 H ps) (ht:1<=t) (d:t<=(ps.toFinset∩B).card) : ∃ ps0:List V,_8 H ps0/\∃ hpos:0<ps0.length, (∀ x∈ps0,x∈ps) /\ (∀ i:ℕ,(hi:i+1<ps0.length) -> ∃ j:ℕ,∃ hj:j+1<ps.length,ps0[i]'(by omega)=ps[j]'(by omega)/\ps0[i+1]'hi=ps[j+1]'hj) /\ ps0[0]'hpos=ps[0]'(by have hne:ps≠[]:=(fun h=>by subst h;simp at d;omega);exact List.length_pos_of_ne_nil hne) /\
 ps0[ps0.length - 1]'(by omega)∈B /\
 (ps0.toFinset∩B).card=t:=by
 have q7:0<ps.length:=by
  by_contra h0;have:ps=[]:=List.eq_nil_of_length_eq_zero (by omega);subst this;simp at d;omega
 let f:_F ℕ:=(Finset.range (ps.length+1)).filter (fun L=>t<=((ps.take L).toFinset∩B).card);have w:f.Nonempty:=⟨ps.length,_mfr ⟨Finset.mem_range.mpr (by omega),by simpa[List.take_length] using d⟩⟩;let L0:=f.min' w;have l:L0∈f:=Finset.min'_mem f w;have q3:L0<=ps.length:=by have:=Finset.mem_range.mp (_mf l).1;omega
 have z:t<=((ps.take L0).toFinset∩B).card:=(_mf l).2
 have q8:1<=L0:=by
  by_contra h0;have hL:L0=0:=(by omega);rw[hL] at z;simp at z;omega
 have q6:((ps.take (L0 - 1)).toFinset∩B).card<t:=by
  by_contra qa;have hmem':L0 - 1∈f:=_mfr ⟨Finset.mem_range.mpr (by omega),by omega⟩
  have:=Finset.min'_le f (L0 - 1) hmem';omega
 have r:ps.take L0=ps.take (L0 - 1)++[ps[L0 - 1]'(by omega)]:=by
  have h1:L0=(L0 - 1)+1:=by omega
  conv_lhs=>rw[h1,List.take_add_one]
  simp[List.getElem?_eq_getElem (by omega:L0 - 1<ps.length)]
 have g:ps[L0 - 1]'(by omega)∉ps.take (L0 - 1):=by
  intro q2;rw[List.mem_iff_getElem] at q2;rcases q2 with ⟨j,hj,q5⟩;simp only[List.length_take,List.getElem_take] at hj q5
  have h1:=List.nodup_iff_injective_getElem.mp q1.1
   (a₁:=⟨j,by omega⟩) (a₂:=⟨L0 - 1,by omega⟩) q5
  have:=_cv h1;dsimp only at this;omega
 have q:(ps.take L0).toFinset=insert (ps[L0 - 1]'(by omega)) (ps.take (L0 - 1)).toFinset:=by rw[r];ext x;simp only[_mtf,_mi0,_ma,_ms1,or_comm]
 have o:ps[L0 - 1]'(by omega)∈B:=by
  by_contra q4
  have q9:(ps.take L0).toFinset∩B=(ps.take (L0 - 1)).toFinset∩B:=by
   rw[q];ext x;simp only[_mn1,_mi0];exact ⟨fun ⟨hx,hxB⟩=>⟨hx.resolve_left (fun h=>q4 (h▸hxB)),hxB⟩,fun ⟨hx,hxB⟩=>⟨Or.inr hx,hxB⟩⟩
  rw[q9] at z;omega
 have q0:((ps.take L0).toFinset∩B).card=t:=by
  have q9:(ps.take L0).toFinset∩B=insert (ps[L0 - 1]'(by omega)) ((ps.take (L0 - 1)).toFinset∩B):=by
   rw[q];ext x;simp only[_mn1,_mi0];exact ⟨fun ⟨hx,hxB⟩=>hx.elim Or.inl (fun h=>Or.inr ⟨h,hxB⟩),fun hx=>hx.elim (fun h=>⟨Or.inl h,h▸o⟩) (fun h=>⟨Or.inr h.1,h.2⟩)⟩
  rw[q9,_cin (fun h=>g (_lfp (_mn h).1))] at z ⊢;omega
 have e:(ps.take L0).length=L0:=List.length_take_of_le q3
 refine ⟨ps.take L0,⟨q1.1.take,fun i hi=>by
  simp only[List.getElem_take];exact q1.2 i (by rw[e] at hi;omega)⟩,
  by rw[e];omega,
  fun x hx=>List.mem_of_mem_take hx,
  fun i hi=>⟨i,by rw[e] at hi;omega,by simp,by simp⟩,
  by simp,
  by simp only[List.getElem_take];convert o using 2;omega,
  q0⟩
lemma _0F {H:_G V} {t:ℕ} (ht:2<=t) {A' B' S':_F V} (hAB:Disjoint A' B') (qI:S'⊆B') (qQ:∀ a1∈A',∀ a2∈A',¬ H.Adj a1 a2) (d:∀ ps:List V,_8 H ps->(∀ x∈ps,x∈A'∪B') -> ∀ qa:0<ps.length,ps[0]'qa∈S'->(ps.toFinset∩B').card<t) (qb:∀ y∈A'∪B',∃ s∈S', ReflTransGen (fun u v=>u∈A'∪B'/\v∈A'∪B'/\H.Adj u v) s y) : ∑ b∈B',_0 H (A'∪B') b+(t - 2)*S'.card <= (t - 1)*A'.card+(3*t - 6)*B'.card:=by
 suffices kH:∀ N:ℕ,∀ (A' B' S':_F V),A'.card+B'.card=N ->
  Disjoint A' B'->S'⊆B' ->
  (∀ a1∈A',∀ a2∈A',¬ H.Adj a1 a2) ->
  (∀ ps:List V,_8 H ps->(∀ x∈ps,x∈A'∪B') -> ∀ qa:0<ps.length,ps[0]'qa∈S'->(ps.toFinset∩B').card<t) ->
  (∀ y∈A'∪B',∃ s∈S',ReflTransGen (fun u v=>u∈A'∪B'/\v∈A'∪B'/\H.Adj u v) s y) ->
  ∑ b∈B',_0 H (A'∪B') b+(t - 2)*S'.card <=
   (t - 1)*A'.card+(3*t - 6)*B'.card by
  exact kH (A'.card+B'.card) A' B' S' rfl hAB qI qQ d qb
 intro N
 induction N using Nat.strong_induction_on with
 |_ N ih =>
  intro A' B' S' hN hAB qI qQ d qb
  by_cases zf : N=0
  . have z1:A'=∅:=Finset.card_eq_zero.mp (by omega);have kU:B'=∅:=Finset.card_eq_zero.mp (by omega);have z7:S'=∅:=Finset.subset_empty.mp (kU▸qI);subst z1;subst kU;subst z7;simp
  have kg:(A'∪B').Nonempty:=by rw[<- _cp0,_cud hAB];omega
  obtain ⟨y0,z2⟩:=kg;obtain ⟨s0,kR,_⟩:=qb y0 z2
  let ValidP:List V->Prop:=fun ps =>
   _8 H ps/\(∀ x∈ps,x∈A'∪B')/\∃ qa:0<ps.length,ps[0]'qa∈S'
  let e:List V->ℕ:=fun ps=>(ps.toFinset∩B').card*(N+1)+ps.length
  have qg:∀ ps,ValidP ps->e ps<t*(N+1)+N+1:=by
   intro ps ⟨qB,k0,qa,kN⟩;have hβ:(ps.toFinset∩B').card<=t - 1:=by have:=d ps qB k0 qa kN;omega
   have zd:ps.length<=N:=by
    rw[<- _tcn qB.1,<- hN,<- _cud hAB];exact _clc (fun x hx=>k0 x (_lfp hx))
   have kD:(ps.toFinset∩B').card*(N+1)<=(t - 1)*(N+1):=Nat.mul_le_mul_right _ hβ
   have kV:(t - 1)*(N+1)+(N+1)=t*(N+1):=by
    calc (t - 1)*(N+1)+(N+1)=(t - 1+1)*(N+1):=by ring
      _ =t*(N+1):=by rw[Nat.sub_add_cancel (by omega:1<=t)]
   dsimp only[e];omega
  have qe:ValidP [s0] :=
   ⟨_03 s0,fun x hx=>by simp only[_ms1] at hx;exact hx▸_mur _ (qI kR),
    ⟨by simp,by simp[kR]⟩⟩
  let qh:_F ℕ:=(Finset.range (t*(N+1)+N+1)).filter (fun M=>∃ ps,ValidP ps/\e ps=M)
  have q8:qh.Nonempty :=
   ⟨e [s0],_mfr ⟨Finset.mem_range.mpr (qg [s0] qe),[s0],qe,rfl⟩⟩
  let Mmax:=qh.max' q8;obtain ⟨ps,qG,f⟩:=(_mf (Finset.max'_mem qh q8)).2
  have qx:∀ qs,ValidP qs->e qs<=Mmax:=fun qs qU =>
   Finset.le_max' qh (e qs) (_mfr ⟨Finset.mem_range.mpr (qg qs qU),qs,qU,rfl⟩)
  have q2:∀ qs (qU:ValidP qs),e qs=Mmax ->
   ∀ w∈A'∪B',H.Adj (qs[qs.length - 1]'(by obtain ⟨_,_,qa,_⟩:=qU;omega)) w->w∈qs:=by
   intro qs qU k1 w hw q7
   by_contra k9;obtain ⟨qB,k0,qa,kN⟩:=qU
   have hq':ValidP (qs++[w]):=by
    refine ⟨_m qB k9 qa q7,fun x hx=>?_,⟨by simp,by rw[List.getElem_append_left qa];exact kN⟩⟩;rcases _la hx with h1|h2
    . exact k0 x h1
    . simp only[_ms1] at h2;exact h2▸hw
   have hβ_le:(qs.toFinset∩B').card<=((qs++[w]).toFinset∩B').card :=
    _clc (fun x hx=>by
     rw[_mn1,_mtf] at hx ⊢
     exact ⟨List.mem_append_left _ hx.1,hx.2⟩)
   have kG:e qs<e (qs++[w]):=by
    have kD:=Nat.mul_le_mul_right (N+1) hβ_le;dsimp only[e];simp only[_la0,List.length_singleton];omega
   have:=qx (qs++[w]) hq';omega
  have q9:∀ qs,ValidP qs->e qs=Mmax->∀ qt:2<=qs.length,
   let z:=qs[qs.length - 1]'(by omega)
   (z∈A'->_0 H B' z<=t - 1) ->
   (z∈B'->z∉S'->_0 H A' z+2*_0 H B' z<=3*t - 6) ->
   (z∈S'->_0 H A' z+2*_0 H B' z<=2*t - 4) ->
   ∑ b∈B',_0 H (A'∪B') b+(t - 2)*S'.card <=
    (t - 1)*A'.card+(3*t - 6)*B'.card:=by
   intro qs qU k1 qt z kY ki z9;obtain ⟨g,q6,q3,qE⟩:=qU;have kb:z∈A'∪B':=q6 z (_lg _)
   have qJ:qs[0]'q3≠z:=fun ql=>by
    have:=_cv (List.nodup_iff_injective_getElem.mp g.1 (a₁:=⟨0,q3⟩) (a₂:=⟨qs.length - 1,by omega⟩) ql);dsimp only at this;omega
   let A1:=A'.erase z;let B1:=B'.erase z;let S1:=S'.erase z;have q:A1∪B1=(A'∪B').erase z:=by ext x;simp only[A1,B1,_mu0,_me0];tauto
   have qv:A1.card+B1.card<N:=by rw[<- _cud (hAB.mono (_es _ _) (_es _ _)),q,_ce kb,_cud hAB];omega
   let R1:V->V->Prop:=fun u v=>u∈A1∪B1/\v∈A1∪B1/\H.Adj u v
   have qO:∀ i:ℕ,(hi:i<qs.length - 1) ->
    ReflTransGen R1 (qs[0]'q3) (qs[i]'(by omega)):=by
    intro i
    induction i with
    |zero=>intro _;exact Relation.ReflTransGen.refl
    |succ i ihi =>
     intro hi;have kk:=ihi (by omega)
     have kP:qs[i]'(by omega)≠z:=fun ql=>by
      have:=_cv (List.nodup_iff_injective_getElem.mp g.1 (a₁:=⟨i,by omega⟩) (a₂:=⟨qs.length - 1,by omega⟩) ql);dsimp only at this;omega
     have kF:qs[i+1]'(by omega)≠z:=fun ql=>by
      have:=_cv (List.nodup_iff_injective_getElem.mp g.1 (a₁:=⟨i+1,by omega⟩) (a₂:=⟨qs.length - 1,by omega⟩) ql);dsimp only at this;omega
     exact Relation.ReflTransGen.tail kk
      ⟨q▸_mer ⟨kP,q6 _ (_lg _)⟩,q▸_mer ⟨kF,q6 _ (_lg _)⟩,g.2 i (by omega)⟩
   have qi:∀ y∈A1∪B1,∃ s∈S1,ReflTransGen R1 s y:=by
    intro y hy;have qm:y∈(A'∪B').erase z:=q▸hy;obtain ⟨s,hs,qd⟩:=qb y (_me qm).2
    have qN:∀ w,ReflTransGen (fun u v=>u∈A'∪B'/\v∈A'∪B'/\H.Adj u v) s w ->
     w=z\/∃ s'∈S1,ReflTransGen R1 s' w:=by
     intro w hw
     induction hw with
     |refl =>
      by_cases qY : s=z
      . exact Or.inl qY
      . exact Or.inr ⟨s,_mer ⟨qY,hs⟩,Relation.ReflTransGen.refl⟩
     |@tail u v _ huv ihu =>
      by_cases kh : v=z
      . exact Or.inl kh
      . right;rcases ihu with rfl|⟨s',hs',hwalk'⟩
        . have k3:v∈qs:=q2 qs ⟨g,q6,q3,qE⟩ k1 v huv.2.1 huv.2.2;rw[List.mem_iff_getElem] at k3;rcases k3 with ⟨i,hi,rfl⟩
          have qn:i<qs.length - 1:=by
           by_contra kQ;have kl:i=qs.length - 1:=(by omega);exact kh (by congr 1)
          exact ⟨qs[0]'q3,_mer ⟨qJ,qE⟩,qO i qn⟩
        . have kJ:u≠z:=by
           cases hwalk' with
           |refl=>exact (_me hs').1
           |tail _ hlast=>exact (_me (q▸hlast.2.1)).1
          exact ⟨s',hs',Relation.ReflTransGen.tail hwalk' ⟨q▸_mer ⟨kJ,huv.1⟩,q▸_mer ⟨kh,huv.2.1⟩,huv.2.2⟩⟩
    exact (qN y qd).resolve_left (_me qm).1
   have ko:=ih (A1.card+B1.card) qv A1 B1 S1 rfl (hAB.mono (_es _ _) (_es _ _)) (_ese z qI) (fun a1 z8 a2 kX=>qQ a1 (_me z8).2 a2 (_me kX).2)
    (fun r qu qP qT kE=>by
     have:=d r qu (fun x hx=>by
      have:=q▸qP x hx;exact (_me this).2) qT (_me kE).2
     have kS:=_clc (show r.toFinset∩B1⊆r.toFinset∩B' from fun x hx=>_mnr ⟨(_mn hx).1,_es z B' (_mn hx).2⟩)
     omega)
    qi
   have kj:∀ b∈B1,_0 H (A'∪B') b=_0 H (A1∪B1) b+(if H.Adj z b then 1 else 0):=by
    intro b _;have z0:A'∪B'=insert z (A1∪B1):=(by rw[q,_ie kb]);have k9:z∉A1∪B1:=by rw[q];exact _nme z _
    rw[z0];unfold _0
    by_cases q7 : H.Adj z b
    . rw[_ip q7]
      have ql:_2 H (insert z (A1∪B1)) b=insert z (_2 H (A1∪B1) b):=by
       ext x;simp only[_1,_mi0];exact ⟨fun ⟨hx,hbx⟩=>hx.elim Or.inl (fun h=>Or.inr ⟨h,hbx⟩),fun hx=>hx.elim (fun h=>⟨Or.inl h,h▸q7.symm⟩) (fun h=>⟨Or.inr h.1,h.2⟩)⟩
      rw[ql,_cin (fun h=>k9 (_4 h))]
    . rw[_in q7,add_zero]
      have ql:_2 H (insert z (A1∪B1)) b=_2 H (A1∪B1) b:=by
       ext x;simp only[_1,_mi0];exact ⟨fun ⟨hx,hbx⟩=>⟨hx.resolve_left (fun h=>q7 (h▸hbx.symm)),hbx⟩,fun ⟨hx,hbx⟩=>⟨Or.inr hx,hbx⟩⟩
      rw[ql]
   have qL:∑ b∈B1,(if H.Adj z b then (1:ℕ) else 0)=_0 H B' z:=by
    rw[<- _cfl]
    have ql:B1.filter (fun b=>H.Adj z b)=_2 H B' z:=by
     ext b;simp only[B1,_mf0,_me0,_1];exact ⟨fun ⟨⟨_,hbB⟩,hzb⟩=>⟨hbB,hzb⟩,fun ⟨hbB,hzb⟩=>⟨⟨(H.ne_of_adj hzb).symm,hbB⟩,hzb⟩⟩
    rw[ql];rfl
   have qZ:∑ b∈B1,_0 H (A'∪B') b=∑ b∈B1,_0 H (A1∪B1) b+_0 H B' z:=(by rw[_sc2 rfl kj,_sad,qL]);rcases _mu kb with kA|qr
   . have qA:z∉B':=_dl hAB kA;have qW:z∉S':=fun h=>qA (qI h);have kd:B1=B':=_cme qA;have qw:S1=S':=_cme qW;have kI:A1.card+1=A'.card:=by rw[_ce kA];have:=Finset.card_pos.mpr ⟨z,kA⟩;omega
     rw[kd] at ko qZ;rw[qw] at ko;have kx:=kY kA;have kT:(t - 1)*A'.card=(t - 1)*A1.card+(t - 1):=(by rw[<- kI,Nat.mul_add,mul_one]);omega
   . have qj:z∉A':=_dr hAB qr;have k7:A1=A':=_cme qj;have ka:B1.card+1=B'.card:=by rw[_ce qr];have:=Finset.card_pos.mpr ⟨z,qr⟩;omega
     have kf:∑ b∈B',_0 H (A'∪B') b =
      ∑ b∈B1,_0 H (A1∪B1) b+(_0 H A' z+2*_0 H B' z):=by
      have qV:=add_sum_erase B' (fun b=>_0 H (A'∪B') b) qr;have ks:=_d (G:=H) (S:=A') (T:=B') (u:=z) hAB;change _0 H (A'∪B') z+∑ b∈B1,_0 H (A'∪B') b=∑ b∈B',_0 H (A'∪B') b at qV;omega
     have ku:(3*t - 6)*B'.card=(3*t - 6)*B1.card+(3*t - 6):=(by rw[<- ka,Nat.mul_add,mul_one]);rw[k7] at ko kf
     by_cases qX : z∈S'
     . have kc:S1.card+1=S'.card:=by rw[_ce qX];have:=Finset.card_pos.mpr ⟨z,qX⟩;omega
       have kn:(t - 2)*S'.card=(t - 2)*S1.card+(t - 2):=(by rw[<- kc,Nat.mul_add,mul_one]);have kx:=z9 qX;omega
     . have qw:S1=S':=_cme qX;rw[qw] at ko;have kx:=ki qr qX;omega
  have q5:∀ qs,ValidP qs->e qs=Mmax->∀ qt:2<=qs.length,
   let z:=qs[qs.length - 1]'(by omega)
   (z∈A'->_0 H B' z<=t - 1) /\
   (z∈B'->_0 H A' z+2*_0 H B' z<=3*t - 6):=by
   intro qs qU k1 qt z;obtain ⟨g,q6,q3,qE⟩:=qU;have hβ:(qs.toFinset∩B').card<=t - 1:=by have:=d qs g q6 q3 qE;omega
   have q4:_2 H (A'∪B') z⊆qs.toFinset:=fun w hw=>by
    rw[_1] at hw;exact _lf (q2 qs ⟨g,q6,q3,qE⟩ k1 w hw.1 hw.2)
   constructor
   . intro _
     have ke:_2 H B' z⊆qs.toFinset∩B':=fun w hw =>
      _mnr ⟨q4 (_1.mpr ⟨_mur _ (_1.mp hw).1,(_1.mp hw).2⟩),(_1.mp hw).1⟩
     have kS:=_clc ke;unfold _0;omega
   . intro qr
     have km:_2 H B' z⊆(qs.toFinset∩B').erase z:=fun w hw =>
      _mer ⟨(H.ne_of_adj (_1.mp hw).2).symm,_mnr ⟨q4 (_1.mpr ⟨_mur _ (_1.mp hw).1,(_1.mp hw).2⟩),(_1.mp hw).1⟩⟩
     have qf:z∈qs.toFinset∩B':=_mnr ⟨_lf (_lg _),qr⟩;have zg:_0 H B' z<=(qs.toFinset∩B').card - 1:=by have:=_clc km;rw[_ce qf] at this;exact this
     have kp:_2 H A' z⊆qs.toFinset∩A':=fun w hw =>
      _mnr ⟨q4 (_1.mpr ⟨_mul _ (_1.mp hw).1,(_1.mp hw).2⟩),(_1.mp hw).1⟩
     have kt:=_T hAB g q6 q3 (qI qE) qr (fun i hi ⟨h1,h2⟩=>qQ _ h1 _ h2 (g.2 i hi));have ze:_0 H A' z<=(qs.toFinset∩B').card - 1:=_lt0 (_clc kp) kt;have hβpos:1<=(qs.toFinset∩B').card:=Finset.card_pos.mpr ⟨z,qf⟩;omega
  obtain ⟨o,q1,l,q0⟩:=qG
  by_cases kW : ps.length=1
  .
   let z:=ps[0]'l;have qX:z∈S':=q0;have qr:z∈B':=qI qX
   have qc:∀ w∈A'∪B',¬ H.Adj z w:=fun w hw q7=>by
    have qp:w∈ps:=q2 ps ⟨o,q1,l,q0⟩ f w hw (by convert q7 using 2;omega);rw[List.mem_iff_getElem] at qp;rcases qp with ⟨i,hi,rfl⟩;have z4:i=0:=(by omega);subst z4;exact H.loopless.irrefl z q7
   have kx:_0 H (A'∪B') z=0:=by
    unfold _0;rw[Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem];intro w hw;rw[_1] at hw;exact qc w hw.1 hw.2
   let B1:=B'.erase z;let S1:=S'.erase z;have qj:z∉A':=_dr hAB qr
   have q:A'∪B1=(A'∪B').erase z:=by
    ext x;simp only[B1,_mu0,_me0];exact ⟨fun hx=>hx.elim (fun h=>⟨fun ql=>qj (ql▸h),Or.inl h⟩) (fun h=>⟨h.1,Or.inr h.2⟩),fun ⟨hne,hx⟩=>hx.elim Or.inl (fun h=>Or.inr ⟨hne,h⟩)⟩
   have qv:A'.card+B1.card<N:=by rw[_ce qr];have:=Finset.card_pos.mpr ⟨z,qr⟩;omega
   have qi:∀ y∈A'∪B1,∃ s∈S1,
    ReflTransGen (fun u v=>u∈A'∪B1/\v∈A'∪B1/\H.Adj u v) s y:=by
    intro y hy;have qm:y∈(A'∪B').erase z:=q▸hy;obtain ⟨s,hs,qd⟩:=qb y (_me qm).2
    have qN:∀ w,ReflTransGen (fun u v=>u∈A'∪B'/\v∈A'∪B'/\H.Adj u v) s w ->
     w=z\/(s≠z/\ReflTransGen (fun u v=>u∈A'∪B1/\v∈A'∪B1/\H.Adj u v) s w):=by
     intro w hw
     induction hw with
     |refl =>
      by_cases qY : s=z
      . exact Or.inl qY
      . exact Or.inr ⟨qY,Relation.ReflTransGen.refl⟩
     |@tail u v _ huv ihu =>
      rcases ihu with rfl|⟨qY,kC⟩
      . exact _fe (qc v huv.2.1 huv.2.2)
      . by_cases kh : v=z
        . exact _fe (qc u huv.1 (kh▸huv.2.2).symm)
        . have kJ:u≠z:=fun ql=>qc v huv.2.1 (ql▸huv.2.2);exact Or.inr ⟨qY,Relation.ReflTransGen.tail kC ⟨q▸_mer ⟨kJ,huv.1⟩,q▸_mer ⟨kh,huv.2.1⟩,huv.2.2⟩⟩
    rcases (qN y qd).resolve_left (_me qm).1 with ⟨qY,kC⟩;exact ⟨s,_mer ⟨qY,hs⟩,kC⟩
   have ko:=ih (A'.card+B1.card) qv A' B1 S1 rfl
    (hAB.mono le_rfl (_es _ _)) (_ese z qI) qQ
    (fun r qu qP qT kE=>by
     have:=d r qu (fun x hx=>(_me (q▸qP x hx)).2)
      qT (_me kE).2
     have kS:=_clc (show r.toFinset∩B1⊆r.toFinset∩B' from fun x hx=>_mnr ⟨(_mn hx).1,_es z B' (_mn hx).2⟩)
     omega)
    qi
   have kw:∑ b∈B',_0 H (A'∪B') b=∑ b∈B1,_0 H (A'∪B1) b:=by
    have qV:=add_sum_erase B' (fun b=>_0 H (A'∪B') b) qr;rw[kx,zero_add] at qV;rw[<- qV];refine _sc2 rfl fun b hb=>?_;unfold _0;congr 1;ext w;simp only[_1,q,_me0];exact ⟨fun ⟨hw,hbw⟩=>⟨⟨fun ql=>qc b (_mur _ (_me hb).2) (ql▸hbw.symm),hw⟩,hbw⟩,fun ⟨⟨_,hw⟩,hbw⟩=>⟨hw,hbw⟩⟩
   have ka:B1.card+1=B'.card:=by rw[_ce qr];have:=Finset.card_pos.mpr ⟨z,qr⟩;omega
   have kc:S1.card+1=S'.card:=by rw[_ce qX];have:=Finset.card_pos.mpr ⟨z,qX⟩;omega
   have ku:(3*t - 6)*B'.card=(3*t - 6)*B1.card+(3*t - 6):=(by rw[<- ka,Nat.mul_add,mul_one]);have kn:(t - 2)*S'.card=(t - 2)*S1.card+(t - 2):=(by rw[<- kc,Nat.mul_add,mul_one]);omega
  have qS:2<=ps.length:=(by omega);let x:=ps[ps.length - 1]'(by omega)
  by_cases kB : x∈S'
  .
   by_cases qk : ∃ i:ℕ,∃ hi:i+1<ps.length,H.Adj x (ps[i]'(by omega))/\ps[i+1]'hi∉S'
   . rcases qk with ⟨i,hi,zc,qy⟩;let qs:=ps.take (i+1)++(ps.drop (i+1)).reverse;have qo:qs.length=ps.length:=by simp only[qs,_la0,List.length_take,_lr,_ld];omega
     have k2:qs.toFinset=ps.toFinset:=by
      ext v;simp only[qs,_mtf,_ma,_mr]
      conv_rhs=>rw[<- List.take_append_drop (i+1) ps]
      rw[_ma]
     have kK:qs.Nodup:=by
      have ks:=List.nodup_append.mp (List.take_append_drop (i+1) ps▸o.1);exact List.nodup_append.mpr ⟨ks.1,List.nodup_reverse.mpr ks.2.1,fun a ha b hb=>ks.2.2 a ha b (List.mem_reverse.mp hb)⟩
     have g:_8 H qs:=by
      refine ⟨kK,fun r hr=>?_⟩;rw[qo] at hr;have qM:(ps.take (i+1)).length=i+1:=List.length_take_of_le (by omega);have ky:(ps.drop (i+1)).reverse.length=ps.length - (i+1):=by simp only[_lr,_ld]
      by_cases h1 : (r+1< i+1)
      . dsimp only[qs];rw[List.getElem_append_left (by omega),List.getElem_append_left (by omega)];simp only[List.getElem_take];exact o.2 r (by omega)
      . by_cases h2 : r=i
        . dsimp only[qs];rw[List.getElem_append_left (by omega),List.getElem_append_right (by omega)];simp only[List.getElem_take,List.getElem_reverse,List.getElem_drop,qM,_ld];have kq:ps[r]'(by omega)=ps[i]'(by omega):=(by congr 1);have kr:ps[i+1+(ps.length - (i+1) - 1 - (r+1 - (i+1)))]'(by omega)=x:=by dsimp only[x];congr 1;omega
          rw[kq,kr];exact zc.symm
        . dsimp only[qs];rw[List.getElem_append_right (by omega),List.getElem_append_right (by omega)];simp only[List.getElem_reverse,List.getElem_drop,qM,_ld];have ha:=o.2 (ps.length - 1 - (r+1 - (i+1))) (by omega)
          have z5:ps[i+1+(ps.length - (i+1) - 1 - (r - (i+1)))]'(by omega) =
           ps[ps.length - 1 - (r+1 - (i+1))+1]'(by omega):=by congr 1;omega
          have z3:ps[i+1+(ps.length - (i+1) - 1 - (r+1 - (i+1)))]'(by omega) =
           ps[ps.length - 1 - (r+1 - (i+1))]'(by omega):=by congr 1;omega
          rw[z5,z3];exact ha.symm
     have kZ:qs[0]'(by rw[qo];omega)=ps[0]'l:=by dsimp only[qs];rw[List.getElem_append_left (by simp;omega)];simp
     have k8:qs[qs.length - 1]'(by rw[qo];omega)=ps[i+1]'hi:=by
      dsimp only[qs];rw[_g (ps.take (i+1)) (ps.drop (i+1)).reverse (by simp;omega)];simp only[_lr,_ld,List.getElem_reverse,List.getElem_drop];congr 1;omega
     have qz:ValidP qs:=⟨g,fun v hv=>q1 v (_lfp (k2▸_lf hv)),⟨by rw[qo];omega,kZ▸q0⟩⟩;have qC:e qs=Mmax:=by dsimp only[e];rw[k2,qo];exact f
     have qK:=q5 qs qz qC (by omega);exact q9 qs qz qC (by omega) qK.1 (fun hB _=>qK.2 hB) (fun hS=>_fe (qy (k8▸hS)))
   .
    push Not at qk
    have q4:_2 H (A'∪B') x⊆ps.toFinset:=fun w hw=>by
     rw[_1] at hw;exact _lf (q2 ps ⟨o,q1,l,q0⟩ f w hw.1 hw.2)
    let qR:_F (Fin ps.length):=univ.filter (fun i=>H.Adj x (ps[i.val]'i.isLt))
    have qq:Injective (fun i:Fin ps.length=>ps[i.val]'i.isLt) :=
     List.nodup_iff_injective_getElem.mp o.1
    have kv:_0 H (A'∪B') x<=qR.card:=by
     have ke:_2 H (A'∪B') x⊆qR.image (fun i:Fin ps.length=>ps[i.val]'i.isLt):=by
      intro w hw;have qp:w∈ps:=_lfp (q4 hw);rw[List.mem_iff_getElem] at qp;rcases qp with ⟨i,hi,rfl⟩;exact Finset.mem_image.mpr ⟨⟨i,hi⟩,_mfr ⟨_mv _,(_1.mp hw).2⟩,rfl⟩
     exact _lt0 (_clc ke) _cil2
    let qD:Fin ps.length->V:=fun i =>
     if hi:i.val+1<ps.length then ps[i.val+1]'hi else ps[0]'l
    have qF:∀ i∈qR,qD i∈(ps.toFinset∩B').erase (ps[0]'l):=by
     intro i hi;have q7:H.Adj x (ps[i.val]'i.isLt):=(_mf hi).2
     have qn:i.val+1<ps.length:=by
      by_contra kQ;have kl:ps[i.val]'i.isLt=x:=by dsimp only[x];congr 1;omega
      exact H.loopless.irrefl x (kl▸q7)
     dsimp only[qD];rw[_dp qn]
     refine _mer ⟨fun ql=>by
      have:=_cv (qq (a₁:=⟨i.val+1,qn⟩) (a₂:=⟨0,l⟩) ql);dsimp only at this;omega,
      _mnr ⟨_lf (_lg _),qI (qk i.val qn q7)⟩⟩
    have qH:Set.InjOn qD qR:=by
     intro a ha b hb kO
     have k5:a.val+1<ps.length:=by
      by_contra kQ;have kM:ps[a.val]'a.isLt=x:=by dsimp only[x];congr 1;omega
      exact H.loopless.irrefl x (kM▸(_mf ha).2)
     have k6:b.val+1<ps.length:=by
      by_contra kQ;have kL:ps[b.val]'b.isLt=x:=by dsimp only[x];congr 1;omega
      exact H.loopless.irrefl x (kL▸(_mf hb).2)
     dsimp only[qD] at kO;rw[_dp k5,_dp k6] at kO
     have:=_cv (qq (a₁:=⟨a.val+1,k5⟩) (a₂:=⟨b.val+1,k6⟩) kO);dsimp only at this;exact _fx (by omega)
    have k4:ps[0]'l∈ps.toFinset∩B' :=
     _mnr ⟨_lf (_lg _),qI q0⟩
    have kz:qR.card<=(ps.toFinset∩B').card - 1:=by
     rw[<- Finset.card_image_of_injOn qH]
     have:=_clc (_isi qF);rw[_ce k4] at this;exact this
    have hβ:(ps.toFinset∩B').card<=t - 1:=by have:=d ps o q1 l q0;omega
    have ks:=_d (G:=H) (S:=A') (T:=B') (u:=x) hAB
    have za:_0 H A' x+2*_0 H B' x<=2*t - 4:=by
     have:1<=(ps.toFinset∩B').card:=Finset.card_pos.mpr ⟨_,k4⟩;omega
    exact q9 ps ⟨o,q1,l,q0⟩ f qS (fun z6=>_fe (_dl hAB z6 (qI kB))) (fun _ zb=>_fe (zb kB)) (fun _=>za)
  .
   have qK:=q5 ps ⟨o,q1,l,q0⟩ f qS
   exact q9 ps ⟨o,q1,l,q0⟩ f qS
    qK.1 (fun hB _=>qK.2 hB) (fun hS=>_fe (kB hS))
structure _NP [Fintype V] (H:_G V) (n m p k:ℕ) where
 u:V
 hm:2<=m
 hmn:m<=n
 hp:4<=p
 hmp:p - 2<=m
 hVcard:Fintype.card V=max (2*n+2*p - 1) (n+2*m+3*p - 1)
 hmax_red:∀ v:V,_0 H univ v<=_0 H univ u
 hmax_blue:∀ v:V,_0 Hᶜ univ v<=_0 H univ u
 hAcard:(_2 H univ u).card=n+p - 1+k
 hnoPol:¬ _k H n
namespace _NP
variable [Fintype V] {H:_G V} {n m p k:ℕ} (c:_NP H n m p k)
noncomputable def A:_F V:=_2 H univ c.u
noncomputable def B:_F V:=_2 Hᶜ univ c.u
lemma u_not_A:c.u∉c.A:=fun h=>H.loopless.irrefl c.u (_1.mp h).2
lemma u_not_B:c.u∉c.B:=fun h=>Hᶜ.loopless.irrefl c.u (_1.mp h).2
lemma disj_A_B:Disjoint c.A c.B :=
 _dlr fun _ hA hB=>(_1.mp hB).2.2 (_1.mp hA).2
lemma A_red:∀ a∈c.A,H.Adj c.u a:=fun _ ha=>(_1.mp ha).2
lemma B_blue:∀ b∈c.B,Hᶜ.Adj c.u b:=fun _ hb=>(_1.mp hb).2
lemma univ_eq:(univ:_F V)=insert c.u (c.A∪c.B):=by
 ext v;simp only[_mv,_mi0,_mu0,A,B,_1,_ta,true_iff]
 by_cases z : v=c.u
 . exact Or.inl z
 . by_cases q : H.Adj c.u v
   . exact Or.inr (Or.inl q)
   . exact Or.inr (Or.inr ⟨fun h=>z h.symm,q⟩)
lemma A_card:c.A.card=n+p - 1+k:=c.hAcard
lemma card_A_add_B:c.A.card+c.B.card+1=Fintype.card V:=by
 have q:(univ:_F V).card=(insert c.u (c.A∪c.B)).card:=congrArg Finset.card c.univ_eq
 rw[_ccu,_cin (by
  rw[_mu0];push Not;exact ⟨c.u_not_A,c.u_not_B⟩),
  _cud c.disj_A_B] at q
 omega
lemma B_le_A:c.B.card<=c.A.card:=by have:=c.hmax_blue c.u;exact this
lemma deg_red_ge_B (v:V):c.B.card<=_0 H univ v:=by
 have z:=_6 (G:=H) (u:=v);have q:=c.hmax_blue v;have hAB:=c.card_A_add_B;change _0 Hᶜ univ v<=c.A.card at q;omega
lemma blue_degA_le (v:V):_0 Hᶜ c.A v<=n:=by
 by_contra q;apply c.hnoPol;refine ⟨c.u,v,?_⟩;have z:_2 H univ c.u∩_2 Hᶜ univ v=_2 Hᶜ c.A v:=by ext x;simp only[_mn1,_1,A,_mv,_ta]
 rw[z];unfold _0 at q;omega
lemma _rDm {a:V} (r:a∈c.A):p+k - 2<=_0 H c.A a:=by
 have q:=_C (G:=H) (S:=c.A) r;have w:=c.blue_degA_le a;have z:=c.A_card;have:=c.hp;omega
lemma _rDn {v:V} (r:v∉c.A):p+k - 1<=_0 H c.A v:=by
 have q:=_5 (G:=H) (S:=c.A) r;have w:=c.blue_degA_le v;have z:=c.A_card;have:=c.hp;omega
lemma _rpA {a:V} (ha:a∈c.A) {L:ℕ} (hL1:1<=L) (hL:L<=p+k - 1) : ∃ ps:List V,_8 H ps/\∃ _hlen:ps.length=L,(∀ x∈ps,x∈c.A) /\ ps[0]'(by omega)=a :=
 _z (s:=p+k - 2) (fun v hv=>c._rDm hv) ha hL1 (by have:=c.hp;omega)
lemma _rEB (_hk:k<=p - 1) (q2:_0v H c.B (p - k) m) : _E H n m p:=by
 rcases q2 with ⟨ht,P,L,q6,l,q5,e,q4,qh,q8⟩;let t:=p - k;have q9:1<=t:=(by omega);let x:=P ⟨t - 1,by omega⟩;have qf:x∈c.B:=l _;have d:x∉c.A:=_dr c.disj_A_B qf;have qa:1<=_0 H c.A x:=by have:=c._rDn d;have:=c.hp;omega
 obtain ⟨y,hy⟩:=_cp qa;rw[_1] at hy;obtain ⟨Q,g,o,w,qe⟩:=c._rpA hy.1 (L:=p+k - 1) (by have:=c.hp;omega) le_rfl;let pB:List V:=(List.finRange t).map P;have q:pB.length=t:=by simp[pB]
 have f:_8 H pB:=⟨(_nf0 t).map q6,fun i hi=>by
  simp only[pB,_gm,List.getElem_finRange];exact q5 i (by rw[q] at hi;omega)⟩
 have r:∀ z∈pB,z∉Q:=fun z hz qi=>by
  rw[_mm0] at hz;rcases hz with ⟨i,_,rfl⟩;exact _dl c.disj_A_B (w _ qi) (l i)
 have qj:_8 H (pB++Q):=_j f g r (by omega) (by have:=c.hp;omega) (by
  simp only[pB,_gm,List.getElem_finRange,q,qe];exact hy.2)
 have q1:c.u∉pB++Q:=fun h=>by
  rcases _la h with h1|h2
  . rw[_mm0] at h1;rcases h1 with ⟨i,_,hi⟩;exact c.u_not_B (hi▸l i)
  . exact c.u_not_A (w c.u h2)
 have qg:_8 H ((pB++Q)++[c.u]):=_m qj q1 (by simp[q,o];omega) (by
  rw[_g pB Q (by have:=c.hp;omega)]
  exact (c.A_red _ (w _ (_lg _))).symm)
 let L1:=c.A \ Q.toFinset
 have q0:n<=L1.card:=by
  have qb:Q.toFinset⊆c.A:=fun z hz=>w z (_lfp hz);have hs:=_csd qb;rw[_tcn g.1,o,c.A_card] at hs;change L1.card+(p+k - 1)=n+p - 1+k at hs;have:=c.hp;omega
 have hmn:_E H m n p:=_e (by have:=c.hp;omega) qg
  (by simp[q,o];omega) q4 q0
  (c.disj_A_B.symm.mono e _ss)
  (fun z hz q3=>by
   rcases _la hz with h1|h2
   . rcases _la h1 with q7|qc
     . rw[_mm0] at q7;rcases q7 with ⟨i,_,rfl⟩;exact qh i q3
     . exact _dl c.disj_A_B (w z qc) (e q3)
   . simp only[_ms1] at h2;exact c.u_not_B (h2▸e q3))
  (fun z hz q3=>by
   rcases _la hz with h1|h2
   . rcases _la h1 with q7|qc
     . rw[_mm0] at q7;rcases q7 with ⟨i,_,rfl⟩;exact _dl c.disj_A_B (_ms q3).1 (l i)
     . exact (_ms q3).2 (_lf qc)
   . simp only[_ms1] at h2;exact c.u_not_A (h2▸(_ms q3).1))
  (fun z hz=>by
   have qd:((pB++Q)++[c.u])[0]'(by simp)=P ⟨0,by omega⟩:=by
    rw[List.getElem_append_left (by simp[q,o];omega),List.getElem_append_left (by rw[q];omega)];simp[pB]
   rw[qd];exact q8 z hz)
  (fun z hz=>by
   rw[_h];exact c.A_red z (_ms hz).1)
 exact hmn.swap_nm
lemma _0L {n m p k:ℕ} (hk:1<=k) (hn:2*m+p<=n) (hp:4<=p) : (n+p - 1 - k:ℤ)*((n+p - 1+k:ℤ) - (n - m:ℤ))<(n+p - 1+k:ℤ)*(n - m:ℤ):=by
 have q:(n+p - 1+k:ℤ)*(n - m:ℤ) - (n+p - 1 - k:ℤ)*((n+p - 1+k:ℤ) - (n - m:ℤ)) =
  ((n:ℤ)+p - 1)*((n:ℤ) - 2*m - p+1)+(k:ℤ) ^ 2:=by ring
 nlinarith
lemma _0N {n m p k:ℕ} (hm:2<=m) (hp:4<=p) (hk:k<=m+p - 1) (hn:n<2*m+p) : (2*m+2*p - 1 - k:ℤ)*((n+p - 1+k:ℤ) - (m+p:ℤ))<(n+p - 1+k:ℤ)*(m+p:ℤ):=by
 have q:(n+p - 1+k:ℤ)*(m+p:ℤ) - (2*m+2*p - 1 - k:ℤ)*((n+p - 1+k:ℤ) - (m+p:ℤ)) =
  (2*((m:ℤ)+p) - 1)+(2*(m:ℤ)+p - n)*((m:ℤ)+p - 1 - k)+(k:ℤ) ^ 2:=by ring
 have z:0<=(2*(m:ℤ)+p - n)*((m:ℤ)+p - 1 - k):=mul_nonneg (by omega) (by omega);have w:0<=(k:ℤ) ^ 2:=sq_nonneg _;linarith [q,z,w]
lemma lemma18 (c:_NP H n m p k) (qE:p<=k) (qo:k<=m+p - 1):_E H n m p:=by
 have qj:c.B.card=max (n+p - 1 - k) (2*m+2*p - 1 - k):=by
  have hAB:=c.card_A_add_B;have qM:=c.A_card;have qL:=c.hVcard
  have:=c.hm;have:=c.hmn;have:=c.hp;omega
 by_cases q9 : ∃ x∈c.A,m - (k - p)<=_0 H c.B x
 . rcases q9 with ⟨x,qC,qy⟩;have qz:k - p<=_0 H c.A x:=by have:=c._rDm qC;have:=c.hp;omega
   obtain ⟨J,d,qc⟩:=_esc qz
   have q0:∀ a∈c.A \ J,2*p - 2<=_0 H (c.A \ J) a:=fun a ha=>by
    have h1:=_q (G:=H) (S:=c.A) (T:=J) (u:=a);have h2:=c._rDm (_ms ha).1;omega
   have qs:x∈c.A \ J:=_msr ⟨qC,fun h=>H.loopless.irrefl x (_1.mp (d h)).2⟩;obtain ⟨P,o,g,w,qx⟩:=_z q0 qs (L:=2*p - 1) (by have:=c.hp;omega) (by have:=c.hp;omega);have qe:c.u∉P:=fun h=>c.u_not_A (_ms (w c.u h)).1
   have qG:=_m o qe (by have:=c.hp;omega)
    (c.A_red _ (_ms (w _ (_lg _))).1).symm
   obtain ⟨Bsp,q,r⟩:=_esc qy;let L0:=J∪Bsp;let L1:=(c.A \ J) \ P.toFinset
   have l:Disjoint J Bsp :=
    c.disj_A_B.mono (_st d _4) (_st q _4)
   have e:m<=L0.card:=by rw[_cud l,qc,r];omega
   have f:n<=L1.card:=by
    have h1:=_csd (_st d _4:J⊆c.A);have h2:=_csd (fun z hz=>w z (_lfp hz):P.toFinset⊆c.A \ J);rw[_tcn o.1,g] at h2;rw[qc,c.A_card] at h1;change L1.card+(2*p - 1)=(c.A \ J).card at h2;have:=c.hp;omega
   have hmn:_E H m n p:=_e (by have:=c.hp;omega) qG (by simp[g];have:=c.hp;omega)
    e f
    (Finset.disjoint_union_left.mpr ⟨_dlr fun _ h1 h2=>(_ms (_ms h2).1).2 h1,c.disj_A_B.symm.mono (_st q _4) (_st _ss _ss)⟩)
    (fun z hz q8=>by
     rcases _la hz with h1|h2
     . rcases _mu q8 with hJ|q7
       . exact (_ms (w z h1)).2 hJ
       . exact _dl c.disj_A_B (_ms (w z h1)).1 (_4 (q q7))
     . simp only[_ms1] at h2;rcases _mu q8 with hJ|q7
       . exact c.u_not_A (h2▸_4 (d hJ))
       . exact c.u_not_B (h2▸_4 (q q7)))
    (fun z hz q8=>by
     rcases _la hz with h1|h2
     . exact (_ms q8).2 (_lf h1)
     . simp only[_ms1] at h2;exact c.u_not_A (h2▸(_ms (_ms q8).1).1))
    (fun z hz=>by
     have qm:(P++[c.u])[0]'(by simp)=x:=by rw[List.getElem_append_left (by have:=c.hp;omega)];exact qx
     rw[qm];rcases _mu hz with hJ|q7
     . exact (_1.mp (d hJ)).2
     . exact (_1.mp (q q7)).2)
    (fun z hz=>by
     rw[_h]
     exact c.A_red z (_ms (_ms hz).1).1)
   exact hmn.swap_nm
 by_cases qa : ∃ b∈c.B,m - (k - p+1)<=_0 H c.B b
 . rcases qa with ⟨b,hbB,qv⟩;have qp:k - p+2<=_0 H c.A b:=by have:=c._rDn (_dr c.disj_A_B hbB);have:=c.hp;omega
   obtain ⟨a',ha'⟩:=_cp (by unfold _0 at qp;omega:0<(_2 H c.A b).card);obtain ⟨J',q1,q5⟩:=_esc (by rw[_ce ha'];unfold _0 at qp;omega:k - p+1<=((_2 H c.A b).erase a').card);have q6:J'⊆c.A:=_st q1 (_st (_es _ _) _4)
   have q0:∀ a∈c.A \ J',2*p - 3<=_0 H (c.A \ J') a:=fun a ha=>by
    have h1:=_q (G:=H) (S:=c.A) (T:=J') (u:=a);have h2:=c._rDm (_ms ha).1;omega
   have qn:a'∈c.A \ J':=_msr ⟨(_1.mp ha').1,fun h=>(_me (q1 h)).1 rfl⟩;obtain ⟨P,o,g,w,qx⟩:=_z q0 qn (L:=2*p - 2) (by have:=c.hp;omega) (by have:=c.hp;omega);have qh:b∉P:=fun h=>_dl c.disj_A_B (_ms (w b h)).1 hbB;have qJ:=_p o qh (by have:=c.hp;omega) (by rw[qx];exact (_1.mp ha').2)
   have qg:c.u∉b::P:=fun h=>by
    rcases _lc h with h1|h2
    . exact c.u_not_B (h1▸hbB)
    . exact c.u_not_A (_ms (w c.u h2)).1
   have qF:=_m qJ qg (by simp) (by
    have qq:(b::P)[(b::P).length - 1]'(by simp)=P[P.length - 1]'(by have:=c.hp;omega):=by
     have:(b::P).length - 1=(P.length - 1)+1:=by simp[g];have:=c.hp;omega
     trans (b::P)[(P.length - 1)+1]'(by simp[g];have:=c.hp;omega)
     . congr 1
     . exact _gs _ _ _ _
    rw[qq];exact (c.A_red _ (_ms (w _ (_lg _))).1).symm)
   obtain ⟨Bsp,q,r⟩:=_esc qv;let L0:=J'∪Bsp;let L1:=(c.A \ J') \ P.toFinset;have l:Disjoint J' Bsp:=c.disj_A_B.mono q6 (_st q _4);have e:m<=L0.card:=by rw[_cud l,q5,r];omega
   have f:n<=L1.card:=by
    have h1:=_csd q6;have h2:=_csd (fun z hz=>w z (_lfp hz):P.toFinset⊆c.A \ J');rw[_tcn o.1,g] at h2;rw[q5,c.A_card] at h1;change L1.card+(2*p - 2)=(c.A \ J').card at h2;have:=c.hp;omega
   have hmn:_E H m n p:=_e (by have:=c.hp;omega) qF (by simp[g];have:=c.hp;omega)
    e f
    (Finset.disjoint_union_left.mpr ⟨_dlr fun _ h1 h2=>(_ms (_ms h2).1).2 h1,c.disj_A_B.symm.mono (_st q _4) (_st _ss _ss)⟩)
    (fun z hz q8=>by
     rcases _la hz with h1|h2
     . rcases _lc h1 with rfl|qt
       . rcases _mu q8 with hJ|q7
         . exact _dl c.disj_A_B (q6 hJ) hbB
         . exact H.loopless.irrefl z (_1.mp (q q7)).2
       . rcases _mu q8 with hJ|q7
         . exact (_ms (w z qt)).2 hJ
         . exact _dl c.disj_A_B (_ms (w z qt)).1 (_4 (q q7))
     . simp only[_ms1] at h2;rcases _mu q8 with hJ|q7
       . exact c.u_not_A (h2▸q6 hJ)
       . exact c.u_not_B (h2▸_4 (q q7)))
    (fun z hz q8=>by
     rcases _la hz with h1|h2
     . rcases _lc h1 with rfl|qt
       . exact _dl c.disj_A_B (_ms (_ms q8).1).1 hbB
       . exact (_ms q8).2 (_lf qt)
     . simp only[_ms1] at h2;exact c.u_not_A (h2▸(_ms (_ms q8).1).1))
    (fun z hz=>by
     have qm:((b::P)++[c.u])[0]'(by simp)=b:=(by simp);rw[qm];rcases _mu hz with hJ|q7
     . exact (_1.mp (_me (q1 hJ)).2).2
     . exact (_1.mp (q q7)).2)
    (fun z hz=>by
     rw[_h]
     exact c.A_red z (_ms (_ms hz).1).1)
   exact hmn.swap_nm
 exfalso;push Not at q9 qa;let M:=max (n - m) (m+p)
 have qk:c.A.card*M<=∑ a∈c.A,_0 Hᶜ c.B a:=by
  calc c.A.card*M=∑ _a∈c.A,M:=by simp
    _ <=∑ a∈c.A,_0 Hᶜ c.B a:=_sls fun a ha=>by
      have qH:=_5 (G:=H) (S:=c.B) (_dl c.disj_A_B ha);have qK:=q9 a ha;have:=c.hmn;omega
 have ql:∑ b∈c.B,_0 Hᶜ c.A b<=c.B.card*(c.A.card - M):=by
  calc ∑ b∈c.B,_0 Hᶜ c.A b<=∑ _b∈c.B,(c.A.card - M):=_sls fun b hb=>by
        have qD:=_C (G:=H) (S:=c.B) hb;have qK:=qa b hb;have qu:M<=_0 Hᶜ c.B b:=by have:=c.hmn;omega
        have qr:Disjoint c.A c.B:=c.disj_A_B;have qA:c.A∪c.B⊆univ:=_su _;have qN:=_d (G:=Hᶜ) (S:=c.A) (T:=c.B) (u:=b) qr;have qI:_0 Hᶜ (c.A∪c.B) b<=_0 Hᶜ univ b:=_Y qA;have qw:=c.hmax_blue b;change _0 Hᶜ univ b<=c.A.card at qw;omega
    _ =c.B.card*(c.A.card - M):=by simp
 have qB:=_L (G:=Hᶜ) c.A c.B;have qf:c.A.card*M<=c.B.card*(c.A.card - M):=(by omega);have qi:M<=c.A.card:=by have:=c.A_card;have:=c.hmn;have:=c.hp;omega
 have q4:(c.A.card:ℤ)*(M:ℤ)<=(c.B.card:ℤ)*((c.A.card:ℤ) - (M:ℤ)):=by
  have:((c.A.card*M:ℕ):ℤ)<=((c.B.card*(c.A.card - M):ℕ):ℤ):=Nat.cast_le.mpr qf
  push_cast [Nat.cast_sub qi] at this;exact this
 by_cases hn : 2*m+p<=n
 . have qb:(M:ℤ)=(n:ℤ) - m:=by
    have:M=n - m:=by dsimp only[M];omega
    rw[this,Nat.cast_sub c.hmn]
   have q2:(c.B.card:ℤ)=(n:ℤ)+p - 1 - k:=by
    have:c.B.card=n+p - 1 - k:=by rw[qj];omega
    rw[this];have:=c.hp;have:=c.hmn;omega
   have q3:(c.A.card:ℤ)=(n:ℤ)+p - 1+k:=by rw[c.A_card];have:=c.hp;omega
   have qd:=_0L (n:=n) (m:=m) (p:=p) (k:=k) (by have:=c.hp;omega) hn c.hp;rw[qb,q2,q3] at q4;linarith
 . have qb:(M:ℤ)=(m:ℤ)+p:=by
    have:M=m+p:=by dsimp only[M];omega
    rw[this];push_cast;ring
   have q2:(c.B.card:ℤ)=2*(m:ℤ)+2*p - 1 - k:=by
    have:c.B.card=2*m+2*p - 1 - k:=by rw[qj];omega
    rw[this];have:=c.hp;have:=c.hm;omega
   have q3:(c.A.card:ℤ)=(n:ℤ)+p - 1+k:=by rw[c.A_card];have:=c.hp;omega
   have qd:=_0N (n:=n) (m:=m) (p:=p) (k:=k) c.hm c.hp qo (by omega);rw[qb,q2,q3] at q4;linarith
lemma lemma19 (c:_NP H n m p k) (hk:m+p<=k):_E H n m p:=by
 obtain ⟨a0,q3⟩:=_cp (by rw[c.A_card];have:=c.hp;omega:0<c.A.card);obtain ⟨P,w,l,o,q4⟩:=c._rpA q3 (L:=2*p - 1) (by have:=c.hp;omega) (by have:=c.hp;omega)
 have q5:m<=(_2 H (c.A \ P.toFinset) a0).card:=by
  have q1:a0∈P.toFinset:=_lf (q4▸_lg _)
  have e:_2 H (c.A \ P.toFinset) a0=_2 H (c.A \ P.toFinset.erase a0) a0:=by
   ext v;simp only[_1,_ms2,_me0];exact ⟨fun ⟨⟨hvA,q0⟩,hadj⟩=>⟨⟨hvA,fun h=>q0 h.2⟩,hadj⟩,fun ⟨⟨hvA,hvE⟩,hadj⟩=>⟨⟨hvA,fun q0=>hvE ⟨(H.ne_of_adj hadj).symm,q0⟩⟩,hadj⟩⟩
  have h1:=_q (G:=H) (S:=c.A) (T:=P.toFinset.erase a0) (u:=a0);have h2:=c._rDm q3;rw[_ce q1,_tcn w.1,l] at h1;rw[e];unfold _0 at h1 h2;have:=c.hp;omega
 obtain ⟨L0,q,r⟩:=_esc q5;have g:c.u∉P:=fun h=>c.u_not_A (o c.u h)
 have q6:=_m w g (by have:=c.hp;omega)
  (c.A_red _ (o _ (_lg _))).symm
 let L1:=(c.A \ P.toFinset) \ L0
 have f:n<=L1.card:=by
  have h1:=_csd (fun z hz=>o z (_lfp hz):P.toFinset⊆c.A);have h2:=_csd (_st q _4:L0⊆c.A \ P.toFinset);rw[_tcn w.1,l,c.A_card] at h1;rw[r] at h2;change L1.card+m=(c.A \ P.toFinset).card at h2;have:=c.hp;omega
 have hmn:_E H m n p:=_e (by have:=c.hp;omega) q6 (by simp[l];have:=c.hp;omega)
  r.ge f
  (_dlr fun _ h1 h2=>(_ms h2).2 h1)
  (fun z hz d=>by
   rcases _la hz with h1|h2
   . exact (_ms (_4 (q d))).2 (_lf h1)
   . simp only[_ms1] at h2;exact c.u_not_A (h2▸(_ms (_4 (q d))).1))
  (fun z hz d=>by
   rcases _la hz with h1|h2
   . exact (_ms (_ms d).1).2 (_lf h1)
   . simp only[_ms1] at h2;exact c.u_not_A (h2▸(_ms (_ms d).1).1))
  (fun z hz=>by
   have q2:(P++[c.u])[0]'(by simp)=a0:=by rw[List.getElem_append_left (by have:=c.hp;omega)];exact q4
   rw[q2];exact (_1.mp (q hz)).2)
  (fun z hz=>by
   rw[_h]
   exact c.A_red z (_ms (_ms hz).1).1)
 exact hmn.swap_nm
lemma lemma21 (c:_NP H n m p k) (qF:1<=k) (qG:k<=p - 1) {a':V} (ha':a'∈c.A) (hda':m+(p - k)<=_0 H c.B a') {ps:List V} (qg:_8 H ps) (qq:∀ x∈ps,x∈c.A.erase a'∪c.B) (qn:0<ps.length) (qk:ps[0]'qn∈_2 H c.B a') (qp:∀ i:ℕ,(hi:i+1<ps.length) -> ¬ (ps[i]'(by omega)∈c.A/\ps[i+1]'hi∈c.A)) (hBcard:p - k<=(ps.toFinset∩c.B).card) : _E H n m p:=by
 let t:=p - k;have qA:1<=t:=(by omega);obtain ⟨w,q1,d,qe,ql,qb,q0,qr⟩:=_0q qg qA hBcard;have l:∀ x∈w,x∈c.A.erase a'∪c.B:=fun x hx=>qq x (qe x hx)
 have qi:∀ i:ℕ,(hi:i+1<w.length)->¬ (w[i]'(by omega)∈c.A/\w[i+1]'hi∈c.A):=by
  intro i hi ⟨h1,h2⟩;rcases ql i hi with ⟨j,hj,qB,qx⟩;exact qp j hj ⟨qB▸h1,qx▸h2⟩
 have h0S':w[0]'d∈_2 H c.B a':=qb▸qk
 have o:a'∉w:=fun h=>by
  rcases _mu (l a' h) with h1|h2
  . exact (_me h1).1 rfl
  . exact _dl c.disj_A_B ha' h2
 let P':=a'::w;have g:_8 H P':=_p q1 o d (_1.mp h0S').2
 have qd:(w.toFinset∩c.A).card<=t - 1:=by
  have:=_T c.disj_A_B q1
   (fun x hx=>by
    rcases _mu (l x hx) with h1|h2
    . exact _mul _ (_me h1).2
    . exact _mur _ h2)
   d (_1.mp h0S').1 q0 qi
  omega
 have q7:P'.toFinset∩c.A=insert a' (w.toFinset∩c.A):=by
  ext x;simp only[P',List.toFinset_cons,_mn1,_mi0];exact ⟨fun ⟨hx,hxA⟩=>hx.elim Or.inl (fun h=>Or.inr ⟨h,hxA⟩),fun hx=>hx.elim (fun h=>⟨Or.inl h,h▸ha'⟩) (fun h=>⟨Or.inr h.1,h.2⟩)⟩
 let rA:=(P'.toFinset∩c.A).card
 have q:rA<=t:=by
  dsimp only[rA];rw[q7,_cin (fun h=>o (_lfp (_mn h).1))];omega
 have q6:P'.toFinset∩c.B=w.toFinset∩c.B:=by
  ext x;simp only[P',List.toFinset_cons,_mn1,_mi0];exact ⟨fun ⟨hx,hxB⟩=>⟨hx.resolve_left (fun h=>_dl c.disj_A_B ha' (h▸hxB)),hxB⟩,fun ⟨hx,hxB⟩=>⟨Or.inr hx,hxB⟩⟩
 have qa:P'.length=t+rA:=by
  have qh:Disjoint (P'.toFinset∩c.A) (P'.toFinset∩c.B) :=
   c.disj_A_B.mono _isr _isr
  have qv:P'.toFinset=(P'.toFinset∩c.A)∪(P'.toFinset∩c.B):=by
   ext x;simp only[_mu0,_mn1,_mtf,P',_mc];constructor
   . rintro (rfl|hx)
     . exact Or.inl ⟨Or.inl rfl,ha'⟩
     . rcases _mu (l x hx) with h1|h2
       . exact Or.inl ⟨Or.inr hx,(_me h1).2⟩
       . exact Or.inr ⟨Or.inr hx,h2⟩
   . rintro (⟨h,_⟩|⟨h,_⟩)<;>exact h
  have hc:=congrArg Finset.card qv;rw[_tcn g.1,_cud qh,q6,qr] at hc;dsimp only[rA];omega
 let A_rem:=c.A \ (P'.toFinset∩c.A);let z:=w[w.length - 1]'(by omega)
 have qw:1<=_0 H A_rem z:=by
  have h1:=_q (G:=H) (S:=c.A) (T:=P'.toFinset∩c.A) (u:=z);have h2:=c._rDn (_dr c.disj_A_B q0);change (p+k - 1)<=_0 H c.A z at h2;dsimp only[A_rem];dsimp only[rA,t] at q;omega
 obtain ⟨y0,qm⟩:=_cp qw;rw[_1] at qm
 have f:∀ a∈A_rem,p+k - 2 - rA<=_0 H A_rem a:=fun a ha=>by
  have h1:=_q (G:=H) (S:=c.A) (T:=P'.toFinset∩c.A) (u:=a);have h2:=c._rDm (_ms ha).1;dsimp only[A_rem,rA];omega
 obtain ⟨Q,q2,q9,r,qC⟩:=_z f qm.1 (L:=p+k - 1 - rA) (by dsimp only[t] at q;omega) (by dsimp only[t] at q;omega)
 have e:∀ v∈P',v∉Q:=fun v hv qs =>
  (_ms (r v qs)).2 (_mnr ⟨_lf hv,(_ms (r v qs)).1⟩)
 have q4:P'[P'.length - 1]'(by simp[P'])=z:=by
  have qt:P'.length - 1=(w.length - 1)+1:=by simp[P'];omega
  dsimp only[P',z]
  trans (a'::w)[(w.length - 1)+1]'(by simp;omega)
  . congr 1
  . exact _gs _ _ _ _
 have qu:=_j g q2 e (by simp[P']) (by dsimp only[t] at q;omega) (by rw[q4,qC];exact qm.2)
 have q5:c.u∉P'++Q:=fun h=>by
  rcases _la h with h1|h2
  . rcases _lc h1 with qf|qj
    . exact c.u_not_A (qf▸ha')
    . rcases _mu (l c.u qj) with hA|hB
      . exact c.u_not_A (_me hA).2
      . exact c.u_not_B hB
  . exact c.u_not_A (_ms (r c.u h2)).1
 have qz:=_m qu q5 (by simp[P']) (by
  rw[_g P' Q (by dsimp only[t] at q;omega)]
  exact (c.A_red _ (_ms (r _ (_lg _))).1).symm)
 let L0:=(_2 H c.B a') \ (w.toFinset∩c.B);let L1:=A_rem \ Q.toFinset
 have q8:m<=L0.card:=by
  have h1:(_2 H c.B a').card - (w.toFinset∩c.B).card<=L0.card:=by
   have qo:(_2 H c.B a')∩(w.toFinset∩c.B)⊆_2 H c.B a':=_isl;have hs:=_csd qo;have qD:L0=_2 H c.B a' \ ((_2 H c.B a')∩(w.toFinset∩c.B)):=by ext v;simp[L0]
   have qE:((_2 H c.B a')∩(w.toFinset∩c.B)).card<=(w.toFinset∩c.B).card :=
    _clc _isr
   rw[qD];omega
  unfold _0 at hda';omega
 have q3:n<=L1.card:=by
  have h1:=_csd (_isr:P'.toFinset∩c.A⊆c.A);have h2:=_csd (fun v hv=>r v (_lfp hv):Q.toFinset⊆A_rem);rw[_tcn q2.1,q9] at h2;rw[c.A_card] at h1;change A_rem.card+rA=n+p - 1+k at h1;change L1.card+(p+k - 1 - rA)=A_rem.card at h2;dsimp only[t] at q;have:=c.hp;omega
 have hmn:_E H m n p:=_e (by have:=c.hp;omega) qz
  (by simp[qa,q9];dsimp only[t] at q;omega) q8 q3
  (c.disj_A_B.symm.mono (_st _ss _4) (_st _ss _ss))
  (fun v hv qc=>by
   have hvB:v∈c.B:=_4 (_ms qc).1;rcases _la hv with h1|h2
   . rcases _la h1 with qf|qj
     . rcases _lc qf with rfl|qy
       . exact _dl c.disj_A_B ha' hvB
       . exact (_ms qc).2 (_mnr ⟨_lf qy,hvB⟩)
     . exact _dl c.disj_A_B (_ms (r v qj)).1 hvB
   . simp only[_ms1] at h2;exact c.u_not_B (h2▸hvB))
  (fun v hv qc=>by
   rcases _la hv with h1|h2
   . rcases _la h1 with qf|qj
     . exact (_ms (_ms qc).1).2 (_mnr ⟨_lf qf,(_ms (_ms qc).1).1⟩)
     . exact (_ms qc).2 (_lf qj)
   . simp only[_ms1] at h2
     exact c.u_not_A (h2▸(_ms (_ms qc).1).1))
  (fun v hv=>by
   have qb:((P'++Q)++[c.u])[0]'(by simp)=a':=by simp[P']
   rw[qb];exact (_1.mp (_ms hv).1).2)
  (fun v hv=>by
   rw[_h]
   exact c.A_red v (_ms (_ms hv).1).1)
 exact hmn.swap_nm
end _NP
end NoPolarCore
section NoPolarMain
variable {V:Type*}
namespace _NP
variable [Fintype V] {H:_G V} {n m p k:ℕ} (c:_NP H n m p k)
lemma alg23_find_a' {n m p t δ:ℕ} (hm:2<=m) (hp:4<=p) (z:1<=t) (_htp:t<=p - 1) (hn:2*m+p<=n+δ) : ((n+2*p - t - 1:ℤ))*(m+t - 1:ℤ) < ((n+t - 1+δ:ℤ))*((n+t - 1+δ:ℤ) - m - t+2):=by
 let d:ℤ:=(n:ℤ)+δ - (2*m+p);have hd:0<=d:=by dsimp only[d];omega
 have q:((n:ℤ)+t - 1+δ)*(((n:ℤ)+t - 1+δ) - m - t+2) -
  ((n:ℤ)+2*p - t - 1)*((m:ℤ)+t - 1) =
  4*(m:ℤ)+((p:ℤ) - t) ^ 2+3*p+t - 2 +
  d*(2*m+2*p+d+1)+(δ:ℤ)*(m+t - 1):=by
  dsimp only[d];ring
 nlinarith [sq_nonneg ((p:ℤ) - t)]
lemma _0I {n m p t δ:ℕ} (hp:4<=p) (hmp:p - 2<=m) (z:2<=t) (q:t<=p - 1) (hn:2*m+p<=n+δ) : ((t:ℤ) - 1)*((n:ℤ)+2*p - t - 2)<((n:ℤ)+δ - t+2)*((m:ℤ)+t):=by
 let d:ℤ:=(n:ℤ)+δ - (2*m+p);let r:ℤ:=(m:ℤ) - (p - 2);let s:ℤ:=(p:ℤ) - 1 - t;have hd:0<=d:=by dsimp only[d];omega
 have hr:0<=r:=by dsimp only[r];omega
 have hs:0<=s:=by dsimp only[s];omega
 have w:((n:ℤ)+δ - t+2)*((m:ℤ)+t) - ((t:ℤ) - 1)*((n:ℤ)+2*p - t - 2) =
  2*r ^ 2+(4*(p:ℤ) - 3)*r+((m:ℤ)+2*p - 3)*s+(5*(p:ℤ) - 7) +
  d*((m:ℤ)+1)+(δ:ℤ)*((t:ℤ) - 1):=by
  dsimp only[d,r,s];ring
 nlinarith [sq_nonneg r]
lemma lemma23_25 (c:_NP H n m p k) (k0:1<=k) (qN:k<=p - 1) (hn:2*m+p - 1<=n) : _E H n m p:=by
 let t:=p - k;have qQ:1<=t:=(by omega);have qR:t<=p - 1:=(by omega);let δ:ℕ:=if n=2*m+p - 1 then 1 else 0;have hnδ:2*m+p<=n+δ:=by dsimp only[δ];split_ifs<;>omega
 have qD:c.A.card=n+2*p - t - 1:=by rw[c.A_card];dsimp only[t];have:=c.hp;omega
 have qS:c.B.card=n+t - 1+δ:=by
  have hAB:=c.card_A_add_B;have ka:=c.hVcard;dsimp only[δ,t];split_ifs<;>omega
 by_cases q5 : _0v H c.B t m
 . exact c._rEB qN q5
 have qr:∑ b∈c.B,_0 H c.B b<=c.B.card*(m+t - 2):=by
  by_contra kb;exact q5 (_0f qQ (by have:=c.hmp;omega) (by omega))
 have qg:c.B.card*c.B.card<=∑ b∈c.B,_0 H c.A b+∑ b∈c.B,_0 H c.B b:=by
  rw[<- _sad]
  calc c.B.card*c.B.card=∑ _b∈c.B,c.B.card:=by simp
    _ <=∑ b∈c.B,(_0 H c.A b+_0 H c.B b):=_sls fun b hb=>by
      have h1:=c.deg_red_ge_B b;have k7:=_d (G:=H) (S:=c.A) (T:=c.B) (u:=b) c.disj_A_B
      have qz:_2 H univ b=_2 H (c.A∪c.B) b:=by
        ext v;simp only[_1,_mv,_ta];refine ⟨fun qM=>⟨?_,qM⟩,fun h=>h.2⟩;have hv:=c.univ_eq▸_mv v;rcases _mi hv with rfl|hAB
        . exact _fe ((c.B_blue b hb).2 qM.symm)
        . exact hAB
      unfold _0 at h1 k7 ⊢;rw[qz] at h1;omega
 have hex_a':∃ a'∈c.A,m+t<=_0 H c.B a':=by
  by_contra qu;push Not at qu
  have qv:∑ a∈c.A,_0 H c.B a<=c.A.card*(m+t - 1):=by
   calc ∑ a∈c.A,_0 H c.B a<=∑ _a∈c.A,(m+t - 1) :=
         _sls fun a ha=>by have:=qu a ha;omega
     _ =c.A.card*(m+t - 1):=by simp
  have qO:=_L (G:=H) c.A c.B;have q7:c.B.card*c.B.card<=c.A.card*(m+t - 1)+c.B.card*(m+t - 2):=by omega
  have qo:(c.B.card:ℤ)*((c.B.card:ℤ) - m - t+2)<=(c.A.card:ℤ)*(m+t - 1:ℤ):=by
   have hz:((c.B.card*c.B.card:ℕ):ℤ)<=((c.A.card*(m+t - 1)+c.B.card*(m+t - 2):ℕ):ℤ) :=
    Nat.cast_le.mpr q7
   have qI:2<=m+t:=by have:=c.hm;omega
   have qH:1<=m+t:=by omega
   push_cast [Nat.cast_sub qI,Nat.cast_sub qH] at hz;linarith
  have qk:(c.A.card:ℤ)=(n:ℤ)+2*p - t - 1:=by rw[qD];have:=c.hp;omega
  have qh:(c.B.card:ℤ)=(n:ℤ)+t - 1+δ:=by rw[qS];have:=c.hp;omega
  have f:=alg23_find_a' c.hm c.hp qQ qR hnδ;rw[qk,qh] at qo;linarith
 obtain ⟨a',ha',hda'⟩:=hex_a';let S:=_2 H c.B a';have qi:S⊆c.B:=_4;have qF:m+t<=S.card:=hda'
 by_cases qA : t=1
 . obtain ⟨b,qL⟩:=_cp (by have:=c.hm;omega:0<S.card);have hbB:b∈c.B:=qi qL
   have hdbA':1<=_0 H (c.A.erase a') b:=by
    have h1:=_q (G:=H) (S:=c.A) (T:={a'}) (u:=b);have h2:=c._rDn (_dr c.disj_A_B hbB);rw[Finset.sdiff_singleton_eq_erase,Finset.card_singleton] at h1
    have:=c.hp;omega
   obtain ⟨a0,qK⟩:=_cp hdbA';rw[_1] at qK
   have qf:∀ a∈c.A.erase a',2*p - 4<=_0 H (c.A.erase a') a:=fun a ha=>by
    have h1:=_q (G:=H) (S:=c.A) (T:={a'}) (u:=a);have h2:=c._rDm (_me ha).2;rw[Finset.sdiff_singleton_eq_erase,Finset.card_singleton] at h1;have:=c.hp;omega
   obtain ⟨P,q0,e,o,k2⟩:=_z qf qK.1 (L:=2*p - 3) (by have:=c.hp;omega) (by have:=c.hp;omega);have q9:b∉P:=fun h=>_dl c.disj_A_B (_me (o b h)).2 hbB;have qZ:=_p q0 q9 (by have:=c.hp;omega) (by rw[k2];exact qK.2)
   have q2:a'∉b::P:=fun h=>by
    rcases _lc h with h1|h2
    . exact _dl c.disj_A_B ha' (h1▸hbB)
    . exact (_me (o a' h2)).1 rfl
   have k6:=_p qZ q2 (by simp) (by simp;exact (_1.mp qL).2)
   have qa:c.u∉a'::b::P:=fun h=>by
    rcases _lc h with h1|h2
    . exact c.u_not_A (h1▸ha')
    . rcases _lc h2 with qV|qW
      . exact c.u_not_B (qV▸hbB)
      . exact c.u_not_A (_me (o c.u qW)).2
   have qX:=_m k6 qa (by simp) (by
    have qp:(a'::b::P)[(a'::b::P).length - 1]'(by simp)=P[P.length - 1]'(by have:=c.hp;omega):=by
     have h1:(a'::b::P).length - 1=(P.length - 1)+2:=by simp[e];have:=c.hp;omega
     trans (a'::b::P)[(P.length - 1)+2]'(by simp[e];have:=c.hp;omega)
     . congr 1
     . exact _gs _ _ _ _
    rw[qp];exact (c.A_red _ (_me (o _ (_lg _))).2).symm)
   let L0:=S.erase b;let L1:=(c.A.erase a') \ P.toFinset;have qd:m<=L0.card:=by rw[_ce qL];omega
   have q6:n<=L1.card:=by
    have hs:=_csd (fun z hz=>o z (_lfp hz):P.toFinset⊆c.A.erase a');rw[_tcn q0.1,e,_ce ha',qD] at hs;change L1.card+(2*p - 3)=n+2*p - t - 1 - 1 at hs;have:=c.hp;omega
   have hmn:_E H m n p:=_e (by have:=c.hp;omega) qX (by simp[e];have:=c.hp;omega)
    qd q6
    (c.disj_A_B.symm.mono (_st (_es _ _) qi) (_st _ss (_es _ _)))
    (fun z hz qc=>by
     rcases _la hz with h1|h2
     . rcases _lc h1 with rfl|h1'
       . exact _dl c.disj_A_B ha' (qi (_me qc).2)
       . rcases _lc h1' with rfl|qB
         . exact (_me qc).1 rfl
         . exact _dl c.disj_A_B (_me (o z qB)).2 (qi (_me qc).2)
     . simp only[_ms1] at h2;exact c.u_not_B (h2▸qi (_me qc).2))
    (fun z hz qc=>by
     rcases _la hz with h1|h2
     . rcases _lc h1 with rfl|h1'
       . exact (_me (_ms qc).1).1 rfl
       . rcases _lc h1' with rfl|qB
         . exact _dl c.disj_A_B (_me (_ms qc).1).2 hbB
         . exact (_ms qc).2 (_lf qB)
     . simp only[_ms1] at h2;exact c.u_not_A (h2▸(_me (_ms qc).1).2))
    (fun z hz=>by
     have qy:((a'::b::P)++[c.u])[0]'(by simp)=a':=by simp
     rw[qy];exact (_1.mp (_me hz).2).2)
    (fun z hz=>by
     rw[_h]
     exact c.A_red z (_me (_ms hz).1).2)
   exact hmn.swap_nm
 have qJ:2<=t:=by omega
 let Haux:_G V :=
  { Adj:=fun x y=>H.Adj x y/\¬ (x∈c.A/\y∈c.A),symm:=⟨fun _ _ h=>⟨h.1.symm,fun ⟨ha,hb⟩=>h.2 ⟨hb,ha⟩⟩⟩,loopless:=⟨fun x h=>H.loopless.irrefl x h.1⟩ }
 let A_er:=c.A.erase a';let Raux:V->V->Prop:=fun x y=>x∈A_er∪c.B/\y∈A_er∪c.B/\Haux.Adj x y;let C:_F V:=(A_er∪c.B).filter (fun v=>∃ s∈S,ReflTransGen Raux s v);let AC:=A_er∩C;let BC:=c.B∩C
 have q:AC∪BC=C:=by
  ext v;simp only[AC,BC,C,_mu0,_mn1,_mf0];exact ⟨fun h=>h.elim (fun h1=>h1.2) (fun h2=>h2.2),fun ⟨hAB,hR⟩=>hAB.elim (fun hA=>Or.inl ⟨hA,hAB,hR⟩) (fun hB=>Or.inr ⟨hB,hAB,hR⟩)⟩
 have qe:S⊆BC:=fun s hs =>
  _mnr ⟨qi hs,_mfr ⟨_mur _ (qi hs),s,hs,Relation.ReflTransGen.refl⟩⟩
 by_cases r : ∃ ps:List V,_8 Haux ps/\(∀ x∈ps,x∈AC∪BC) /\
  ∃ q4:0<ps.length,ps[0]'q4∈S/\t<=(ps.toFinset∩BC).card
 . rcases r with ⟨ps,g,qm,q4,qC,qs⟩
   exact c.lemma21 k0 qN ha' hda'
    ⟨g.1,fun i hi=>(g.2 i hi).1⟩
    (fun x hx=>by
     rcases _mu (qm x hx) with h1|h2
     . exact _mul _ (_mn h1).1
     . exact _mur _ (_mn h2).1)
    q4 qC
    (fun i hi=>(g.2 i hi).2)
    (_lt0 qs (_clc (fun x hx=>_mnr ⟨(_mn hx).1,(_mn (_mn hx).2).1⟩)))
 exfalso;push Not at r
 have q8:∀ y∈AC∪BC,∃ s∈S,
  ReflTransGen (fun x z=>x∈AC∪BC/\z∈AC∪BC/\Haux.Adj x z) s y:=by
  intro y hy;rw[q] at hy;obtain ⟨s,hs,q1⟩:=(_mf hy).2;refine ⟨s,hs,?_⟩
  have qq:∀ w,ReflTransGen Raux s w ->
   ReflTransGen (fun x z=>x∈AC∪BC/\z∈AC∪BC/\Haux.Adj x z) s w:=by
   intro w hw
   induction hw with
   |refl=>exact Relation.ReflTransGen.refl
   |@tail u v hsu huv ihu =>
    refine Relation.ReflTransGen.tail ihu ⟨?_,?_,huv.2.2⟩
    . rw[q];exact _mfr ⟨huv.1,s,hs,hsu⟩
    . rw[q];exact _mfr ⟨huv.2.1,s,hs,Relation.ReflTransGen.tail hsu huv⟩
  exact qq y q1
 have qE:=_0F (H:=Haux) qJ (c.disj_A_B.mono (_st _isl (_es _ _)) _isl)
  qe
  (fun a1 k4 a2 qU qx=>qx.2 ⟨(_me (_mn k4).1).2,(_me (_mn qU).1).2⟩)
  (fun ps g qm q4 qC=>r ps g qm q4 qC)
  q8
 have qb:∀ b∈BC,c.B.card - 1<=_0 Haux (AC∪BC) b:=by
  intro b hb;have hbB:b∈c.B:=(_mn hb).1;have k9:b∈C:=(_mn hb).2;obtain ⟨s,hs,q1⟩:=(_mf k9).2
  have qG:_2 H (A_er∪c.B) b⊆_2 Haux (AC∪BC) b:=by
   intro v hv;rw[_1] at hv ⊢;have qt:Haux.Adj b v:=⟨hv.2,fun ⟨hbA,_⟩=>_dl c.disj_A_B hbA hbB⟩;refine ⟨?_,qt⟩;rw[q];exact _mfr ⟨hv.1,s,hs,Relation.ReflTransGen.tail q1 ⟨_mur _ hbB,hv.1,qt⟩⟩
  have h1:=c.deg_red_ge_B b
  have qz:_2 H univ b⊆insert a' (_2 H (A_er∪c.B) b):=by
   intro v hv;rw[_1] at hv
   by_cases hva' : v=a'
   . exact hva'▸_mis _ _
   . refine _mio (_1.mpr ⟨?_,hv.2⟩);rcases _mi (c.univ_eq▸_mv v) with rfl|hAB
     . exact _fe ((c.B_blue b hbB).2 hv.2.symm)
     . rcases _mu hAB with hvA|hvB
       . exact _mul _ (_mer ⟨hva',hvA⟩)
       . exact _mur _ hvB
  have k5:=_lt0 (_clc qz) (_cil _ _);have qT:=_clc qG;unfold _0 at h1 ⊢;omega
 have qw:(c.B.card - 1)*BC.card<=∑ b∈BC,_0 Haux (AC∪BC) b:=by
  calc (c.B.card - 1)*BC.card=∑ _b∈BC,(c.B.card - 1):=by rw[_sc,_sm,mul_comm]
    _ <=∑ b∈BC,_0 Haux (AC∪BC) b:=_sls qb
 have qj:AC.card<=c.A.card - 1:=by
  have:=_clc (_isl:AC⊆A_er);rw[_ce ha'] at this;exact this
 have qn:S.card<=BC.card:=_clc qe
 have l:((c.B.card:ℤ) - 1)*(BC.card:ℤ)+((t:ℤ) - 2)*(S.card:ℤ) <=
  ((t:ℤ) - 1)*((c.A.card:ℤ) - 1)+(3*(t:ℤ) - 6)*(BC.card:ℤ):=by
  have h1:(c.B.card - 1)*BC.card+(t - 2)*S.card<=(t - 1)*(c.A.card - 1)+(3*t - 6)*BC.card:=by
   change ∑ b∈BC,_0 Haux (AC∪BC) b+(t - 2)*S.card<=(t - 1)*AC.card+(3*t - 6)*BC.card at qE;have qY:=Nat.mul_le_mul_left (t - 1) qj;omega
  have hz:=Nat.cast_le (α:=ℤ).mpr h1;have k1:1<=c.B.card:=(by omega);have k3:1<=c.A.card:=(by omega);have k8:6<=3*t:=by omega
  push_cast [Nat.cast_sub k1,Nat.cast_sub qJ,Nat.cast_sub (by omega:1<=t),Nat.cast_sub k3,Nat.cast_sub k8] at hz;exact hz
 have qk:(c.A.card:ℤ)=(n:ℤ)+2*p - t - 1:=by rw[qD];have:=c.hp;omega
 have qh:(c.B.card:ℤ)=(n:ℤ)+t - 1+δ:=by rw[qS];have:=c.hp;omega
 have d:0<=(c.B.card:ℤ) - 3*t+5:=by have:=c.hmp;have:=c.hp;omega
 have q3:((c.B.card:ℤ) - 3*t+5)*((m:ℤ)+t)<=((c.B.card:ℤ) - 3*t+5)*(BC.card:ℤ) :=
  mul_le_mul_of_nonneg_left (by omega) d
 have ql:((t:ℤ) - 2)*((m:ℤ)+t)<=((t:ℤ) - 2)*(S.card:ℤ) :=
  mul_le_mul_of_nonneg_left (by omega) (by omega)
 have f:=_0I c.hp c.hmp qJ qR hnδ;rw[qk] at l;rw[qh] at l q3;linarith [l,q3,ql,f]
lemma _k0E (c:_NP H n m p k) (q0:k=0) (hn:2*m+p<=n) : _E H n m p\/(n+p - 1)*(n - m+1)<=∑ b∈c.B,_0 H c.A b:=by
 have q2:c.A.card=n+p - 1:=(by rw[c.A_card,q0,add_zero]);have l:c.B.card=n+p - 1:=by have hAB:=c.card_A_add_B;have q1:=c.hVcard;have:=c.hp;omega
 by_cases w : _0v H c.B p m
 . left;have e:k<=p - 1:=by have:=c.hp;omega
   have f:p - k=p:=(by omega);exact c._rEB e (f.symm▸w)
 right
 have z:∑ b∈c.B,_0 H c.B b<=c.B.card*(m+p - 2):=by
  by_contra q3;exact w (_0a (by have:=c.hp;omega) (by have:=c.hmp;omega) (by omega))
 have q:c.B.card*c.B.card<=∑ b∈c.B,_0 H c.A b+∑ b∈c.B,_0 H c.B b:=by
  rw[<- _sad]
  calc c.B.card*c.B.card=∑ _b∈c.B,c.B.card:=by simp
    _ <=∑ b∈c.B,(_0 H c.A b+_0 H c.B b):=_sls fun b hb=>by
      have h1:=c.deg_red_ge_B b;have d:=_d (G:=H) (S:=c.A) (T:=c.B) (u:=b) c.disj_A_B
      have g:_2 H univ b=_2 H (c.A∪c.B) b:=by
        ext v;simp only[_1,_mv,_ta];refine ⟨fun o=>⟨?_,o⟩,fun h=>h.2⟩;rcases _mi (c.univ_eq▸_mv v) with rfl|hAB
        . exact _fe ((c.B_blue b hb).2 o.symm)
        . exact hAB
      unfold _0 at h1 d ⊢;rw[g] at h1;omega
 have r:c.B.card*(n - m+1)+c.B.card*(m+p - 2)=c.B.card*c.B.card:=by rw[<- Nat.mul_add,l];congr 1;have:=c.hp;have:=c.hmn;have:=c.hm;omega
 rw[l] at r q z;omega
lemma lemma24 (c:_NP H n m p k) (e:k=0) (hn:2*m+p<=n):_M H n m p:=by
 have d:c.A.card=n+p - 1:=(by rw[c.A_card,e,add_zero]);have q0:c.B.card=n+p - 1:=by have hAB:=c.card_A_add_B;have q1:=c.hVcard;have:=c.hp;omega
 rcases c._k0E e hn with hR|z
 . exact Or.inl hR
 let cB:_NP Hᶜ n m p 0 :=
  { u:=c.u,hm:=c.hm,hmn:=c.hmn,hp:=c.hp,hmp:=c.hmp,hVcard:=c.hVcard,
    hmax_red:=fun v=>by
     have:=c.hmax_blue v;change _0 Hᶜ univ v<=c.A.card at this;change _0 Hᶜ univ v<=c.B.card;omega,
    hmax_blue:=fun v=>by
     have:=c.hmax_red v;change _0 H univ v<=c.A.card at this;have q3:_0 Hᶜᶜ univ v=_0 H univ v:=by unfold _0 _2;simp[compl_compl]
     change _0 Hᶜᶜ univ v<=c.B.card;omega,
    hAcard:=by change c.B.card=n+p - 1+0;omega,
    hnoPol:=fun h=>c.hnoPol h.of_compl }
 rcases cB._k0E rfl hn with hB|q
 . exact Or.inr hB
 exfalso;have r:cB.A=c.B:=rfl
 have w:cB.B=c.A:=by
  ext v;simp only[_NP.B,_NP.A,_1,_mv,_ta];change Hᶜᶜ.Adj c.u v↔H.Adj c.u v;simp[compl_compl]
 rw[r,w] at q;have f:=_L (G:=Hᶜ) c.A c.B
 have o:∑ b∈c.B,_0 H c.A b+∑ b∈c.B,_0 Hᶜ c.A b=c.B.card*c.A.card:=by
  rw[<- _sad]
  calc ∑ b∈c.B,(_0 H c.A b+_0 Hᶜ c.A b)
     =∑ _b∈c.B,c.A.card:=_sc2 rfl fun b hb =>
          _5 (G:=H) (S:=c.A) (_dr c.disj_A_B hb)
    _ =c.B.card*c.A.card:=by simp
 rw[d,q0] at o
 have g:(n+p - 1)*(2*(n - m+1))<=(n+p - 1)*(n+p - 1):=by
  have:2*((n+p - 1)*(n - m+1))=(n+p - 1)*(2*(n - m+1)):=by ring
  omega
 have l:0<n+p - 1:=by have:=c.hp;omega
 have q2:=Nat.le_of_mul_le_mul_left g l
 have:=c.hmn;omega
end _NP
lemma _0V [Fintype V] (G:_G V) {n m p:ℕ} (hm:2<=m) (hmn:m<=n) (hp:4<=p) (hmp:p - 2<=m) (hn:2*m+p - 1<=n) (hVcard:Fintype.card V=max (2*n+2*p - 1) (n+2*m+3*p - 1)) : _k G n\/_M G n m p:=by
 by_cases r : _k G n
 . exact Or.inl r
 right
 have hne:(univ:_F V).Nonempty :=
  _cp (by rw[_ccu,hVcard];omega)
 obtain ⟨u,_,q⟩:=Finset.exists_max_image univ (fun v=>max (_0 G univ v) (_0 Gᶜ univ v)) hne
 suffices z:∀ H:_G V,¬ _k H n ->
  (∀ v:V,_0 H univ v<=_0 H univ u) ->
  (∀ v:V,_0 Hᶜ univ v<=_0 H univ u) ->
  _M H n m p by
  by_cases q0 : _0 Gᶜ univ u<=_0 G univ u
  . exact z G r (fun v=>_lt0 (le_max_left _ _) (by simpa[max_eq_left q0] using q v (_mv v))) (fun v=>_lt0 (le_max_right _ _) (by simpa[max_eq_left q0] using q v (_mv v)))
  . have d:_0 G univ u<=_0 Gᶜ univ u:=by omega
    exact (z Gᶜ (fun h=>r h.of_compl) (fun v=>_lt0 (le_max_right _ _) (by simpa[max_eq_right d] using q v (_mv v)))
     (fun v=>by
      have q3:_0 Gᶜᶜ univ v=_0 G univ v:=by unfold _0 _2;simp[compl_compl]
      rw[q3]
      exact _lt0 (le_max_left _ _) (by simpa[max_eq_right d] using q v (_mv v)))).of_compl
 intro H hnoPol g w
 have f:n+p - 1<=_0 H univ u:=by
  have q2:=_6 (G:=H) (u:=u);have h1:=w u;omega
 let k:=_0 H univ u - (n+p - 1)
 let o:_NP H n m p k :=
  { u:=u,hm:=hm,hmn:=hmn,hp:=hp,hmp:=hmp,hVcard:=hVcard,hmax_red:=g,hmax_blue:=w,
    hAcard:=by change _0 H univ u=n+p - 1+k;dsimp only[k];omega,
    hnoPol:=hnoPol }
 by_cases q4 : k=0
 .
  have l:2*m+p<=n:=by
   by_contra q7;have hne':n=2*m+p - 1:=(by omega);have hAB:=o.card_A_add_B;have q5:=o.B_le_A;have q6:=o.A_card;omega
  exact o.lemma24 q4 l
 . by_cases q1 : k<=p - 1
   . exact Or.inl (o.lemma23_25 (by omega) q1 hn)
   . by_cases e : k<=m+p - 1
     . exact Or.inl (o.lemma18 (by omega) e)
     . exact Or.inl (o.lemma19 (by omega))
lemma _0U [Fintype V] {G:_G V} {n m p:ℕ} (hp:4<=p) (q4:_M G (n+2) m (p - 1)) : _k G n\/_M G n m p:=by
 suffices q7:∀ H:_G V,_E H (n+2) m (p - 1) ->
  _k H n\/_E H n m p by
  rcases q4 with hR|hB
  . rcases q7 G hR with q1|hE
    . exact Or.inl q1
    . exact Or.inr (Or.inl hE)
  . rcases q7 Gᶜ hB with q1|hE
    . exact Or.inl q1.of_compl
    . exact Or.inr (Or.inr hE)
 intro H hE;rcases hE with ⟨_,P,L0,L1,q6,q5,qf,qd,r,w,q3,h0,h1⟩;let u:=P ⟨0,by omega⟩;let v:=P ⟨1,by omega⟩
 by_cases f : ∃ x'∈L0,H.Adj v x'
 . rcases f with ⟨x',q,hvx'⟩
   by_cases o : ∃ x∈L0.erase x',H.Adj x' x
   . rcases o with ⟨x,q0,q8⟩
     right;have l:x∈L0:=(_me q0).2;have hxx':x≠x':=(_me q0).1
     let P':Fin (2*p)->V:=fun i =>
      if h0':i.val=0 then u
      else if h1':i.val=1 then x
      else if h2':i.val=2 then x'
      else P ⟨i.val - 2,by omega⟩
     let L0':=(L0.erase x').erase x;have g:n<=L0'.card:=by rw[_ce q0,_ce q];omega
     refine ⟨by omega,P',L0',L1,?_,?_,g,qd,
      r.mono (_st (_es _ _) (_es _ _)) le_rfl,
      ?_,?_,?_,?_⟩
     . intro a b d;dsimp only[P'] at d
       split_ifs at d<;>first |exact _fx (by omega)|exact _fe (hxx' d)|exact _fe (hxx' d.symm)|exact _fe (w _ (d▸l))|exact _fe (w _ (d.symm▸l))|exact _fe (w _ (d▸q))|exact _fe (w _ (d.symm▸q))|(have:=_cv (q6 d);dsimp only at this;exact _fx (by omega))
     . intro i hi;dsimp only[P']
       by_cases qc : i=0
       . subst qc;simp only[↓reduceDIte,one_ne_zero,zero_add];exact h0 x l
       . by_cases q9 : i=1
         . subst q9;simp only[one_ne_zero,↓reduceDIte,Nat.reduceAdd,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one];exact q8.symm
         . by_cases qa : i=2
           . subst qa;simp only[OfNat.ofNat_ne_zero,↓reduceDIte,OfNat.ofNat_ne_one,Nat.reduceAdd,
              show (3:ℕ)≠2 by omega]
             have e:(⟨3 - 2,by omega⟩:Fin (2*(p - 1)))=⟨1,by omega⟩:=_fx rfl;rw[e];exact hvx'.symm
           . rw[_dn qc,_dn q9,_dn qa,_dn (by omega),_dn (by omega),_dn (by omega)];have ha:=q5 (i - 2) (by omega);have e:(⟨i+1 - 2,by omega⟩:Fin (2*(p - 1)))=⟨i - 2+1,by omega⟩:=_fx (by dsimp only;omega);rw[e];exact ha
     . intro i hi;dsimp only[P'] at hi
       split_ifs at hi
       . exact w _ (_me (_me hi).2).2
       . exact (_me hi).1 rfl
       . exact (_me (_me hi).2).1 rfl
       . exact w _ (_me (_me hi).2).2
     . intro i hi;dsimp only[P'] at hi
       split_ifs at hi
       . exact q3 _ hi
       . exact _dl r l hi
       . exact _dl r q hi
       . exact q3 _ hi
     . intro z hz;dsimp only[P'];rw[_dp rfl];exact h0 z (_me (_me hz).2).2
     . intro z hz;dsimp only[P'];rw[_dn (by omega),_dn (by omega),_dn (by omega)]
       have e:(⟨2*p - 1 - 2,by omega⟩:Fin (2*(p - 1)))=⟨2*(p - 1) - 1,by omega⟩ :=
        _fx (by dsimp only;omega)
       rw[e];exact h1 z hz
   .
    push Not at o
    left;refine ⟨u,x',?_⟩
    have q2:L0.erase x'⊆_2 H univ u∩_2 Hᶜ univ x':=fun z hz =>
     _mnr ⟨_1.mpr ⟨_mv _,h0 z (_me hz).2⟩,_1.mpr ⟨_mv _,⟨(_me hz).1.symm,o z hz⟩⟩⟩
    have qb:=_clc q2;rw[_ce q] at qb;omega
 .
  push Not at f
  left;refine ⟨u,v,?_⟩
  have q2:L0⊆_2 H univ u∩_2 Hᶜ univ v:=fun z hz =>
   _mnr ⟨_1.mpr ⟨_mv _,h0 z hz⟩,_1.mpr ⟨_mv _,⟨fun h=>w ⟨1,by omega⟩ (h▸hz),f z hz⟩⟩⟩
  have qb:=_clc q2;omega
theorem _0T [Fintype V] (G:_G V) {n m p:ℕ} (hm:2<=m) (hmn:m<=n) (hp:3<=p) (hmp:p - 2<=m) (hN1:2*n+2*p - 1<=Fintype.card V) (hN2:n+2*m+3*p - 1<=Fintype.card V) : _k G n\/_M G n m p:=by
 induction p generalizing n with
 |zero=>omega
 |succ i ih =>
  by_cases h : i=2
  . subst h;right;exact _0R G hm hmn (by omega) (by omega)
  have g:3<=i:=by omega
  by_cases l : 2*m+(i+1) - 1<=n
  .
   let r:=max (2*n+2*(i+1) - 1) (n+2*m+3*(i+1) - 1);have o:r<=(univ:_F V).card:=by rw[_ccu];dsimp only[r];omega
   obtain ⟨U,_,w⟩:=_esc o;have q:Fintype.card {v:V // v∈(U:Set V)}=r:=(by simpa[Fintype.card_coe] using w);rcases _0V (G.induce (U:Set V)) hm hmn (by omega) (by omega) l q with z|f
   . exact Or.inl z.of_induce
   . exact Or.inr f.of_induce
  .
   rcases ih (n:=n+2) (by omega) g (by omega) (by omega) (by omega) with z|f
   . exact Or.inl (z.mono (by omega))
   . exact _0U (by omega) f
theorem ramsey_H1 [Fintype V] (G:_G V) {n m p:ℕ} (hm:2<=m) (hmn:m<=n) (hp:2<=p) (o:p<=m+2) (hN1:2*n+2*p - 1<=Fintype.card V) (hN2:n+2*m+3*p - 1<=Fintype.card V) : _M G n m p:=by
 by_cases w : p=2
 . subst w;exact _0S G hm hmn (by omega) (by omega)
 by_cases r : p=3
 . subst r;exact _0R G hm hmn (by omega) (by omega)
 have z:4<=p:=(by omega);rcases _0T G hm hmn (by omega) (by omega) hN1 hN2 with q|l
 . exact _0w G hm hmn z (by omega) hN1 hN2 q
 . exact l
end NoPolarMain

end RamseyELDS
theorem OMA.solution : OMA.R_ramsey_number_even_linked_double_stars_R1.H1 := by
  intro n m p hm hmn hp hpm G
  have hmono := RamseyELDS.ramsey_H1 G hm hmn hp hpm
    (by rw [Fintype.card_fin]; exact le_max_left _ _)
    (by rw [Fintype.card_fin]; exact le_max_right _ _)
  rcases hmono with hR | hB
  · exact Or.inl hR.to_isContained
  · exact Or.inr hB.to_isContained

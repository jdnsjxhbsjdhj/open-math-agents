import OMAStatements.S_mo_373040

namespace V
open OMA.S_mo_373040
theorem ba (a b:Bool):((a && b)=true)=(a=true∧b=true):=by simp
theorem Q1 {n:Nat} {f g:Fin n -> Int} (h:∀ i,f i=g i):finSum n f=finSum n g:=by
 have:f=g:=funext h
 rw [this]
theorem Q3:∀ (n:Nat) (f g:Fin n -> Int),finSum n (λ i=>f i+g i)=finSum n f+finSum n g:=by
 intro n;induction n with
 | zero=>intro f g;rfl
 | succ n ih=>intro f g;simp only [finSum];rw [ih];omega
theorem Q4:∀ (n:Nat) (c:Int) (f:Fin n -> Int),finSum n (λ i=>c*f i)=c*finSum n f:=by
 intro n;induction n with
 | zero=>intro c f;simp [finSum]
 | succ n ih=>intro c f;simp only [finSum];rw [ih,Int.mul_add]
theorem Q6:∀ (n:Nat) (f:Fin n -> Int),(∀ i,f i=0) -> finSum n f=0:=by
 intro n;induction n with
 | zero=>intro f _;rfl
 | succ n ih=>intro f h;simp only [finSum];rw [ih _ (λ i=>h _),h];rfl
theorem Q57:∀ (n m:Nat) (f:Fin n -> Fin m -> Int),
 finSum n (λ i=>finSum m (λ j=>f i j))=finSum m (λ j=>finSum n (λ i=>f i j)):=by
 intro n;induction n with
 | zero=>intro m f;simp only [finSum];exact (Q6 m _ (λ _=>rfl)).symm
 | succ n ih=>intro m f;simp only [finSum];rw [ih,← Q3]
theorem Q37:∀ (n:Nat) (f:Fin n -> Int) (i0:Fin n),(∀ i,i≠i0 -> f i=0) -> finSum n f=f i0:=by
 intro n;induction n with
 | zero=>intro f i0;exact i0.elim0
 | succ n ih =>
  intro f i0 h
  simp only [finSum]
  by_cases hl:i0=Fin.last n
  . subst hl
    rw [Q6 n _ (λ i=>h _ (λ e=>by have:=congrArg Fin.val e;simp at this;have:=i.isLt;omega))];omega
  . have hlt:i0.val<n:=by have:=i0.isLt;have:i0.val≠n:=λ e=>hl (Fin.ext e);omega
    rw [ih _ ⟨i0.val,hlt⟩ (λ i hi=>h _ (λ e=>hi (Fin.ext (by have:=congrArg Fin.val e;simp at this;exact this)))),
     h _ (λ e=>hl e.symm)]
    have:(⟨i0.val,hlt⟩:Fin n).castSucc=i0:=Fin.ext rfl
    rw [this];omega
theorem Q80:∀ (n:Nat) (f:Fin n -> Int),finSum n f≠0 -> ∃ i,f i≠0:=by
 intro n f h
 apply Classical.byContradiction;intro hn
 exact h (Q6 n f (λ i=>Classical.byContradiction (λ hi=>hn ⟨i,hi⟩)))
theorem Q48:∀ (n:Nat) (f:Fin n -> Int),(∀ i,0≤f i) -> 0≤finSum n f:=by
 intro n;induction n with
 | zero=>intro f _;simp [finSum]
 | succ n ih=>intro f h;simp only [finSum];have:=ih (λ i=>f i.castSucc) (λ i=>h _);have:=h (Fin.last n);omega
theorem Q0 {k:Nat} {f g:(Fin k -> Bool) -> Int} (h:∀ s,f s=g s):maskSum k f=maskSum k g:=by
 have:f=g:=funext h
 rw [this]
theorem Q62:∀ (k:Nat) (f g:(Fin k -> Bool) -> Int),maskSum k (λ s=>f s+g s)=maskSum k f+maskSum k g:=by
 intro k;induction k with
 | zero=>intro f g;rfl
 | succ k ih=>intro f g;simp only [maskSum];rw [ih,ih];omega
theorem Q12:∀ (k:Nat) (c:Int) (f:(Fin k -> Bool) -> Int),maskSum k (λ s=>c*f s)=c*maskSum k f:=by
 intro k;induction k with
 | zero=>intro c f;rfl
 | succ k ih=>intro c f;simp only [maskSum];rw [ih,ih,Int.mul_add]
theorem Q42:∀ (k:Nat) (f:(Fin k -> Bool) -> Int),(∀ s,f s=0) -> maskSum k f=0:=by
 intro k;induction k with
 | zero=>intro f h;exact h _
 | succ k ih=>intro f h;simp only [maskSum];rw [ih _ (λ _=>h _),ih _ (λ _=>h _)];rfl
theorem Q63:∀ (k m:Nat) (f:(Fin k -> Bool) -> (Fin m -> Bool) -> Int),
 maskSum k (λ s=>maskSum m (λ t=>f s t))=maskSum m (λ t=>maskSum k (λ s=>f s t)):=by
 intro k;induction k with
 | zero=>intro m f;rfl
 | succ k ih=>intro m f;simp only [maskSum];rw [ih,ih,← Q62]
theorem Q40:∀ (k n:Nat) (f:(Fin k -> Bool) -> Fin n -> Int),
 maskSum k (λ s=>finSum n (λ i=>f s i))=finSum n (λ i=>maskSum k (λ s=>f s i)):=by
 intro k;induction k with
 | zero=>intro n f;rfl
 | succ k ih=>intro n f;simp only [maskSum];rw [ih,ih,← Q3]
theorem Q50 {k:Nat} (s:Fin (k+1) -> Bool):maskSnoc (λ i=>s i.castSucc) (s (Fin.last k))=s:=by
 funext i
 simp only [maskSnoc]
 split
 . rename_i h;rfl
 . rename_i h
   have:i=Fin.last k:=Fin.ext (by have:=i.isLt;simp;omega)
   rw [this]
theorem Q29 {k:Nat} (s:Fin k -> Bool) (b:Bool) (i:Fin k):maskSnoc s b i.castSucc=s i:=by
 simp only [maskSnoc,Fin.val_castSucc,i.isLt,dite_true]
theorem Q30 {k:Nat} (s:Fin k -> Bool) (b:Bool):maskSnoc s b (Fin.last k)=b:=by
 simp only [maskSnoc,Fin.val_last,Nat.lt_irrefl,dite_false]
theorem Q16:∀ (k:Nat) (f:(Fin k -> Bool) -> Int) (a:Fin k -> Bool),(∀ s,s≠a -> f s=0) -> maskSum k f=f a:=by
 intro k;induction k with
 | zero =>
  intro f a _;have:a=Fin.elim0:=funext (λ i=>i.elim0)
  rw [this];rfl
 | succ k ih =>
  intro f a h
  simp only [maskSum]
  have ha:=Q50 a
  generalize hb:a (Fin.last k)=b at ha
  generalize ha':(λ i=>a (Fin.castSucc i))=a' at ha
  subst ha
  have inj:∀ s c,maskSnoc s c=maskSnoc a' b -> s=a'∧c=b:=by
   intro s c e
   refine ⟨funext (λ i=>by have:=congrFun e i.castSucc;rwa [Q29,Q29] at this),?_⟩
   have:=congrFun e (Fin.last k);rwa [Q30,Q30] at this
  cases b with
  | false =>
   rw [ih (λ s=>f (maskSnoc s false)) a' (λ s hs=>h _ (λ e=>hs (inj _ _ e).1)),
    Q42 k _ (λ s=>h _ (λ e=>Bool.noConfusion (inj _ _ e).2))];omega
  | true =>
   rw [ih (λ s=>f (maskSnoc s true)) a' (λ s hs=>h _ (λ e=>hs (inj _ _ e).1)),
    Q42 k _ (λ s=>h _ (λ e=>Bool.noConfusion (inj _ _ e).2))];omega
theorem Q22:∀ {k:Nat} (s t:Fin k -> Bool),maskEq s t=true↔s=t:=by
 intro k;induction k with
 | zero=>intro s t;simp only [maskEq,true_iff];funext i;exact i.elim0
 | succ k ih =>
  intro s t
  simp only [maskEq,ba,beq_iff_eq,ih]
  constructor
  . intro ⟨h1,h2⟩;rw [← Q50 s,← Q50 t,h1,h2]
  . intro e;subst e;exact ⟨rfl,rfl⟩
theorem Q9 (a b:Int):koszulSign (a+b)=koszulSign a*koszulSign b:=by
 simp only [koszulSign]
 by_cases ha:a % 2=0<;>by_cases hb:b % 2=0<;>by_cases hab:(a+b) % 2=0 <;>
  simp only [ha,hb,hab,beq_self_eq_true,if_true,beq_iff_eq,if_false]<;>first|rfl|omega
theorem Q38 {a b:Int} (h:(a-b) % 2=0):koszulSign a=koszulSign b:=by
 simp only [koszulSign]
 by_cases ha:a % 2=0<;>by_cases hb:b % 2=0 <;>
  simp only [ha,hb,beq_self_eq_true,if_true,beq_iff_eq,if_false]<;>first|rfl|omega
theorem Q60 {a b:Int} (h:(a-b) % 2=1):koszulSign a =-koszulSign b:=by
 simp only [koszulSign]
 by_cases ha:a % 2=0<;>by_cases hb:b % 2=0 <;>
  simp only [ha,hb,beq_self_eq_true,if_true,beq_iff_eq,if_false]<;>first|rfl|omega
def cnt {k:Nat} (s:Fin k -> Bool):Int:=finSum k (λ i=>if s i then 1 else 0)
def pos {k:Nat} (s:Fin k -> Bool) (i:Fin k):Int :=
 finSum k (λ j=>if s j && decide (j.val<i.val) then 1 else 0)
def inv {k:Nat} (s t:Fin k -> Bool):Int :=
 finSum k (λ i=>finSum k (λ j=>if s i && t j && decide (j.val<i.val) then 1 else 0))
theorem Q18 {n:Nat} (b:Fin n -> Bool):0≤finSum n (λ i=>if b i then (1:Int) else 0) :=
 Q48 n _ (λ i=>by split<;>omega)
theorem Q17 {k:Nat} (s:Fin k -> Bool):(maskCard s:Int)=cnt s:=by
 simp only [maskCard,cnt];exact Int.toNat_of_nonneg (Q18 _)
theorem Q65 {k:Nat} (s:Fin k -> Bool) (i:Fin k):(maskPos s i:Int)=pos s i:=by
 simp only [maskPos,pos];exact Int.toNat_of_nonneg (Q18 _)
theorem Q21 {k:Nat} (s t:Fin k -> Bool):(maskInv s t:Int)=inv s t:=by
 simp only [maskInv,inv]
 exact Int.toNat_of_nonneg (Q48 _ _ (λ i=>Q18 _))
theorem Q24 {k:Nat} (s:Fin k -> Bool) (i:Fin k):maskErase s i i=false:=by
 simp [maskErase]
theorem Q23 {k:Nat} (s:Fin k -> Bool) {i j:Fin k} (h:j≠i):maskErase s i j=s j:=by
 simp [maskErase,h]
theorem Q47 {k:Nat} (s:Fin k -> Bool) (i j:Fin k) :
 maskErase (maskErase s i) j=maskErase (maskErase s j) i:=by
 funext l;simp only [maskErase]
 by_cases h1:l=i<;>by_cases h2:l=j<;>simp [h1,h2]
theorem Q25 {n:Nat} (f g:Fin n -> Int) (i:Fin n) (h:∀ j,j≠i -> f j=g j) :
 finSum n f=finSum n g+(f i-g i):=by
 have e:=Q3 n g (λ j=>f j-g j)
 have e1:finSum n (λ j=>g j+(f j-g j))=finSum n f:=Q1 (λ j=>by omega)
 have e2:finSum n (λ j=>f j-g j)=f i-g i:=Q37 n _ i (λ j hj=>by rw [h j hj];omega)
 omega
theorem Q58 {k:Nat} (s:Fin k -> Bool) (i:Fin k) (hi:s i=true) (P:Fin k -> Bool) :
 finSum k (λ j=>if s j && P j then 1 else 0) =
  finSum k (λ j=>if maskErase s i j && P j then 1 else 0)+(if P i then 1 else 0):=by
 rw [Q25 (λ j=>if s j && P j then 1 else 0) (λ j=>if maskErase s i j && P j then 1 else 0) i
  (λ j hj=>by rw [Q23 s hj]),Q24,hi]
 cases P i<;>simp
theorem Q54 {k:Nat} (s:Fin k -> Bool) (i:Fin k) (hi:s i=true):cnt s=cnt (maskErase s i)+1:=by
 have:=Q58 s i hi (λ _=>true)
 simp only [Bool.and_true,if_true] at this;exact this
theorem Q66 {k:Nat} (s:Fin k -> Bool) (i j:Fin k) (hi:s i=true) :
 pos s j=pos (maskErase s i) j+(if i.val<j.val then 1 else 0):=by
 have:=Q58 s i hi (λ l=>decide (l.val<j.val))
 simp only [decide_eq_true_eq] at this;exact this
end V
namespace V
open OMA.S_mo_373040
section
variable (L:SubspaceLattice)
theorem jle {x y z:L.Elem}:L.le (L.join x y) z↔L.le x z∧L.le y z :=
 ⟨λ h=>⟨L.le_trans _ _ _ (L.le_join_left x y) h,L.le_trans _ _ _ (L.le_join_right x y) h⟩,
  λ ⟨h1,h2⟩=>L.join_le _ _ _ h1 h2⟩
theorem Q28:∀ {k:Nat} (A:Fin k -> L.Elem) (s:Fin k -> Bool) (i:Fin k),s i=true -> L.le (A i) (joinOf L A s):=by
 intro k;induction k with
 | zero=>intro A s i;exact i.elim0
 | succ k ih =>
  intro A s i hi
  simp only [joinOf]
  by_cases hl:i=Fin.last k
  . subst hl;rw [if_pos hi];exact L.le_join_right _ _
  . have hlt:i.val<k:=by have:=i.isLt;have:i.val≠k:=λ e=>hl (Fin.ext e);omega
    have e:(⟨i.val,hlt⟩:Fin k).castSucc=i:=Fin.ext rfl
    have h:=ih (λ j=>A j.castSucc) (λ j=>s j.castSucc) ⟨i.val,hlt⟩ (by rw [e];exact hi)
    rw [e] at h
    split
    . exact L.le_trans _ _ _ h (L.le_join_left _ _)
    . exact h
theorem Q44:∀ {k:Nat} (A:Fin k -> L.Elem) (s:Fin k -> Bool) (z:L.Elem),
 (∀ i,s i=true -> L.le (A i) z) -> L.le (joinOf L A s) z:=by
 intro k;induction k with
 | zero=>intro A s z _;exact L.bot_le z
 | succ k ih =>
  intro A s z h
  simp only [joinOf]
  have h1:=ih (λ j=>A j.castSucc) (λ j=>s j.castSucc) z (λ i hi=>h _ hi)
  split
  . rename_i hl;exact L.join_le _ _ _ h1 (h _ hl)
  . exact h1
variable {k:Nat} (A:Fin k -> L.Elem)
theorem Q45 (s t:Fin k -> Bool) (h:∀ i,s i=true -> t i=true) :
 L.le (joinOf L A s) (joinOf L A t) :=
 Q44 L A s _ (λ i hi=>Q28 L A t i (h i hi))
theorem Q7 (s t:Fin k -> Bool) :
 joinOf L A (maskUnion s t)=L.join (joinOf L A s) (joinOf L A t):=by
 apply L.le_antisymm
 . apply Q44;intro i hi
   simp only [maskUnion,Bool.or_eq_true] at hi
   rcases hi with h|h
   . exact L.le_trans _ _ _ (Q28 L A s i h) (L.le_join_left _ _)
   . exact L.le_trans _ _ _ (Q28 L A t i h) (L.le_join_right _ _)
 . exact (jle L).2 ⟨Q45 L A _ _ (λ i h=>by simp [maskUnion,h]),
    Q45 L A _ _ (λ i h=>by simp [maskUnion,h])⟩
theorem Q56 {x y:L.Elem} (h:L.le x y) (hc:L.cdim x=L.cdim y):x=y :=
 Classical.byContradiction (λ hne=>by have:=L.cdim_strict_mono x y h hne;omega)
theorem Q20 (s t:Fin k -> Bool) :
 L.cdim (joinOf L A (maskUnion s t))≤L.cdim (joinOf L A s)+L.cdim (joinOf L A t):=by
 rw [Q7];have:=L.cdim_submod (joinOf L A s) (joinOf L A t);omega
theorem Q72 (hA:∀ i,0<L.cdim (A i)) (s t:Fin k -> Bool) (i:Fin k)
 (hs:s i=true) (ht:t i=true) :
 L.cdim (joinOf L A (maskUnion s t))<L.cdim (joinOf L A s)+L.cdim (joinOf L A t):=by
 rw [Q7]
 have h1:=L.cdim_submod (joinOf L A s) (joinOf L A t)
 have h2:=L.cdim_mono _ _ (L.le_meet _ _ _ (Q28 L A s i hs) (Q28 L A t i ht))
 have:=hA i;omega
theorem Q19 (s:Fin k -> Bool) (i:Fin k) :
 L.le (joinOf L A (maskErase s i)) (joinOf L A s) :=
 Q45 L A _ _ (λ j h=>by simp only [maskErase] at h;split at h<;>simp_all)
end
variable (L:SubspaceLattice) {k:Nat} (A:Fin k -> L.Elem)
theorem Q26 (n:Nat) (c:Int) (f:Fin n -> Int):finSum n f*c=finSum n (λ i=>f i*c):=by
 rw [Int.mul_comm,← Q4];exact Q1 (λ i=>Int.mul_comm _ _)
theorem Q64 (k:Nat) (c:Int) (f:(Fin k -> Bool) -> Int):maskSum k f*c=maskSum k (λ s=>f s*c):=by
 rw [Int.mul_comm,← Q12];exact Q0 (λ i=>Int.mul_comm _ _)
theorem Q79 (n:Nat) (G:Fin n -> Fin n -> Int) (h:∀ i j,G i j =-G j i) :
 finSum n (λ i=>finSum n (λ j=>G i j))=0:=by
 have e1:=Q57 n n G
 have e2:finSum n (λ j=>finSum n (λ i=>G i j)) =-finSum n (λ j=>finSum n (λ i=>G j i)):=by
  rw [← Int.neg_one_mul,← Q4];apply Q1;intro j
  rw [← Q4];apply Q1;intro i;rw [h];omega
 omega
theorem Q14 {k:Nat} (s:Fin k -> Bool) (g:(Fin k -> Bool) -> Int) :
 maskSum k (λ r=>basis s r*g r)=g s:=by
 rw [Q16 k _ s (λ r hr=>by
  have:maskEq s r=false:=by
   cases h:maskEq s r
   . rfl
   . exact absurd ((Q22 s r).1 h).symm hr
  simp [basis,this])]
 have:maskEq s s=true:=(Q22 s s).2 rfl
 simp [basis,this]
theorem Q34 (s:Fin k -> Bool) :
 atomicDiff L A (basis s)=λ t=>diffBasisCoeff L A s t:=by
 funext t;exact Q14 s _
theorem Q11 {k:Nat} {a b:Fin k -> Bool} (h:a≠b):maskEq a b=false:=by
 cases e:maskEq a b
 . rfl
 . exact absurd ((Q22 a b).1 e) h
theorem Q15 {k:Nat} (a:Fin k -> Bool):maskEq a a=true:=(Q22 a a).2 rfl
theorem Q27 (a b:Bool) (x y:Int) :
 (if a=true then x else 0)*(if b=true then y else 0)=if (a && b)=true then x*y else 0:=by
 cases a<;>cases b<;>simp
theorem dd (f:Cochain k) :
 atomicDiff L A (atomicDiff L A f)=cochainZero k:=by
 funext u
 simp only [atomicDiff,cochainZero]
 have e1:maskSum k (λ t=>maskSum k (λ s=>f s*diffBasisCoeff L A s t)*diffBasisCoeff L A t u) =
  maskSum k (λ s=>f s*maskSum k (λ t=>diffBasisCoeff L A s t*diffBasisCoeff L A t u)):=by
  rw [Q0 (λ t=>Q64 k _ _),Q63]
  apply Q0;intro s;rw [← Q12];apply Q0;intro t;rw [Int.mul_assoc]
 rw [e1]
 apply Q42;intro s
 suffices h:maskSum k (λ t=>diffBasisCoeff L A s t*diffBasisCoeff L A t u)=0 by rw [h];omega
 simp only [diffBasisCoeff,Q65]
 rw [Q0 (λ t=>Q26 k _ _),Q40]
 rw [Q1 (λ i=>Q16 k _ (maskErase s i) (λ t ht=>by
  rw [Q11 (λ e=>ht e.symm),Bool.and_false];simp))]
 simp only [Q15,Bool.and_true]
 rw [Q1 (λ i=>Q4 k _ _ |>.symm)]
 simp only [Q27]
 apply Q79
 intro i j
 have symm:∀ i j,((s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s)) &&
  (maskErase s i j && L.beq (joinOf L A (maskErase (maskErase s i) j)) (joinOf L A (maskErase s i)) &&
   maskEq (maskErase (maskErase s i) j) u))=true ->
  ((s j && L.beq (joinOf L A (maskErase s j)) (joinOf L A s)) &&
  (maskErase s j i && L.beq (joinOf L A (maskErase (maskErase s j) i)) (joinOf L A (maskErase s j)) &&
   maskEq (maskErase (maskErase s j) i) u))=true:=by
  intro i j h
  simp only [ba,L.beq_iff,Q22] at h ⊢
  obtain ⟨⟨hi,hJi⟩,⟨hj,hJij⟩,hu⟩:=h
  have hne:j≠i:=λ e=>by subst e;rw [Q24] at hj;exact Bool.noConfusion hj
  rw [Q23 s hne] at hj
  have hJj:joinOf L A (maskErase s j)=joinOf L A s:=by
   apply L.le_antisymm _ _ (Q19 L A s j)
   rw [← hJi,← hJij,Q47];exact Q19 L A _ i
  refine ⟨⟨hj,hJj⟩,⟨by rw [Q23 s (λ e=>hne e.symm)];exact hi,?_⟩,?_⟩
  . rw [Q47,hJij,hJi,hJj]
  . rw [Q47];exact hu
 by_cases hP:((s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s)) &&
  (maskErase s i j && L.beq (joinOf L A (maskErase (maskErase s i) j)) (joinOf L A (maskErase s i)) &&
   maskEq (maskErase (maskErase s i) j) u))=true
 . have hQ:=symm i j hP
   rw [if_pos hP,if_pos hQ,← Q9,← Q9]
   simp only [ba] at hP hQ
   have hi:=hP.1.1
   have hj:=hQ.1.1
   have hne:j≠i:=λ e=>by have:=hP.2.1.1;subst e;rw [Q24] at this;exact Bool.noConfusion this
   have p1:=Q66 s i j hi
   have p2:=Q66 s j i hj
   rw [Q60 (b:=pos s j+pos (maskErase s j) i)]
   have:i.val≠j.val:=λ e=>hne (Fin.ext e).symm
   split at p1<;>split at p2<;>omega
 . have hQ:=λ h=>hP (symm j i h)
   rw [if_neg hP,if_neg hQ];rfl
end V
namespace V
open OMA.S_mo_373040
variable (L:SubspaceLattice) {k:Nat} (A:Fin k -> L.Elem)
theorem Q95 {k:Nat} (s t:Fin k -> Bool):maskUnion s t=maskUnion t s:=by
 funext i;simp [maskUnion,Bool.or_comm]
theorem Q51 {k:Nat} (s t v:Fin k -> Bool) :
 maskUnion (maskUnion s t) v=maskUnion s (maskUnion t v):=by
 funext i;simp [maskUnion,Bool.or_assoc]
theorem Q69 {k:Nat} (s:Fin k -> Bool):maskUnion s (λ _=>false)=s:=by
 funext i;simp [maskUnion]
theorem Q55 {k:Nat} (s:Fin k -> Bool):maskUnion (λ _=>false) s=s:=by
 funext i;simp [maskUnion]
theorem Q52 :
 L.cdim (joinOf L A (λ _=>false))=0:=by
 have:joinOf L A (λ _=>false)=L.bot :=
  L.le_antisymm _ _ (Q44 L A _ _ (λ i h=>Bool.noConfusion h)) (L.bot_le _)
 rw [this,L.cdim_bot]
theorem Q83 {k:Nat} (t:Fin k -> Bool):inv (λ _=>false) t=0 :=
 Q6 _ _ (λ i=>Q6 _ _ (λ j=>by simp))
theorem Q84 {k:Nat} (t:Fin k -> Bool):inv t (λ _=>false)=0 :=
 Q6 _ _ (λ i=>Q6 _ _ (λ j=>by simp))
theorem Q61:koszulSign 0=1:=rfl
theorem Q13 (f g:Cochain k) (u:Fin k -> Bool) :
 atomicMul L A f g u=maskSum k (λ s=>f s*maskSum k (λ t=>g t*mulBasisCoeff L A s t u)):=by
 simp only [atomicMul];apply Q0;intro s;rw [← Q12];apply Q0;intro t;rw [Int.mul_assoc]
theorem Q96 (f:Cochain k) :
 atomicMul L A (unitCochain k) f=f:=by
 funext u
 rw [Q13];simp only [unitCochain];rw [Q14]
 rw [Q16 k _ u (λ t ht=>by
  simp only [mulBasisCoeff,Q55,Q11 ht,Bool.and_false];simp)]
 simp only [mulBasisCoeff,Q55,Q15,Q52,Nat.zero_add,beq_self_eq_true,Bool.and_self,
  if_true,Q21,Q83,Q61,Int.mul_one]
theorem Q97 (f:Cochain k) :
 atomicMul L A f (unitCochain k)=f:=by
 funext u
 rw [Q13];simp only [unitCochain]
 rw [Q16 k _ u (λ t ht=>by
  rw [Q14];simp only [mulBasisCoeff,Q69,Q11 ht,Bool.and_false];simp)]
 rw [Q14]
 simp only [mulBasisCoeff,Q69,Q15,Q52,Nat.add_zero,beq_self_eq_true,Bool.and_self,
  if_true,Q21,Q84,Q61,Int.mul_one]
theorem Q49 (s t:Fin k -> Bool) :
 atomicMul L A (basis s) (basis t)=λ u=>mulBasisCoeff L A s t u:=by
 funext u;rw [Q13,Q14,Q14]
theorem Q35 (hA:∀ i,0<L.cdim (A i)) (s t:Fin k -> Bool)
 (h:L.cdim (joinOf L A s)+L.cdim (joinOf L A t)=L.cdim (joinOf L A (maskUnion s t))) (i:Fin k) :
 ¬ (s i=true∧t i=true):=λ ⟨h1,h2⟩=>by
 have:=Q72 L A hA s t i h1 h2;omega
theorem Q87 {k:Nat} (s t:Fin k -> Bool) (hd:∀ i,¬ (s i=true∧t i=true)) :
 inv s t+inv t s=cnt s*cnt t:=by
 simp only [inv,cnt]
 rw [Q57 k k (λ i j=>if t i && s j && decide (j.val<i.val) then (1:Int) else 0),← Q3]
 rw [Q26];apply Q1;intro i;rw [← Q3,Int.mul_comm,Q26];apply Q1;intro j
 have:=hd i
 by_cases h:i=j
 . subst h;cases hs:s i<;>cases ht:t i<;>simp_all
 . have:i.val≠j.val:=λ e=>h (Fin.ext e)
   cases hs:s i<;>cases ht:t j<;>simp only [Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true] <;>
    by_cases h1:j.val<i.val<;>simp [h1]<;>omega
theorem Q2 (hA:∀ i,0<L.cdim (A i)) (s t:Fin k -> Bool) :
 atomicMul L A (basis s) (basis t) =
  cochainSmul (koszulSign (atomicDeg L A s*atomicDeg L A t)) (atomicMul L A (basis t) (basis s)):=by
 rw [Q49,Q49];funext u
 simp only [cochainSmul,mulBasisCoeff,Q95 t s,Nat.add_comm (L.cdim (joinOf L A t))]
 split
 . rename_i h
   simp only [ba,beq_iff_eq] at h
   rw [Q21,Q21,← Q9]
   apply Q38
   have hs:=Q87 s t (Q35 L A hA s t h.1)
   simp only [atomicDeg,Q17]
   generalize cnt s=x at hs ⊢
   generalize cnt t=y at hs ⊢
   generalize (L.cdim (joinOf L A s):Int)=a
   generalize (L.cdim (joinOf L A t):Int)=b
   have e:(2*a-x)*(2*b-y)=x*y+2*(2*a*b-a*y-b*x):=by grind
   rw [e];omega
 . rw [Int.mul_zero]
end V
namespace V
open OMA.S_mo_373040
variable (L:SubspaceLattice) {k:Nat} (A:Fin k -> L.Elem)
theorem Q41 {k:Nat} (a:(Fin k -> Bool) -> Int) (B:(Fin k -> Bool) -> (Fin k -> Bool) -> Int) (C:(Fin k -> Bool) -> Int) :
 maskSum k (λ x=>maskSum k (λ t=>a t*B t x)*C x)=maskSum k (λ t=>a t*maskSum k (λ x=>B t x*C x)):=by
 rw [Q0 (λ x=>Q64 k _ _),Q63]
 apply Q0;intro t;rw [← Q12];apply Q0;intro x;rw [Int.mul_assoc]
theorem Q46 (s t:Fin k -> Bool) (Y:(Fin k -> Bool) -> Int) :
 maskSum k (λ u=>mulBasisCoeff L A s t u*Y u)=mulBasisCoeff L A s t (maskUnion s t)*Y (maskUnion s t) :=
 Q16 k _ _ (λ u hu=>by simp only [mulBasisCoeff,Q11 (λ e=>hu e.symm),Bool.and_false];simp)
theorem Q88 {k:Nat} (s t v:Fin k -> Bool) (hd:∀ i,¬ (s i=true∧t i=true)) :
 inv (maskUnion s t) v=inv s v+inv t v:=by
 simp only [inv];rw [← Q3];apply Q1;intro i;rw [← Q3];apply Q1;intro j
 have:=hd i
 cases h1:s i<;>cases h2:t i<;>simp_all [maskUnion]
theorem Q89 {k:Nat} (s t v:Fin k -> Bool) (hd:∀ i,¬ (t i=true∧v i=true)) :
 inv s (maskUnion t v)=inv s t+inv s v:=by
 simp only [inv];rw [← Q3];apply Q1;intro i;rw [← Q3];apply Q1;intro j
 have:=hd j
 cases h1:t j<;>cases h2:v j<;>simp_all [maskUnion]
theorem Q10 (hA:∀ i,0<L.cdim (A i)) (f g h:Cochain k) :
 atomicMul L A (atomicMul L A f g) h=atomicMul L A f (atomicMul L A g h):=by
 funext w
 have hl:∀ u,atomicMul L A f g u=maskSum k (λ s=>f s*maskSum k (λ t=>g t*mulBasisCoeff L A s t u)) :=
  λ u=>Q13 L A f g u
 rw [Q13,Q0 (λ u=>by rw [hl u]),Q41,Q13]
 apply Q0;intro s;congr 1
 have eL:maskSum k (λ x=>maskSum k (λ t=>g t*mulBasisCoeff L A s t x) *
  maskSum k (λ v=>h v*mulBasisCoeff L A x v w))=maskSum k (λ t=>g t *
  maskSum k (λ v=>h v*(mulBasisCoeff L A s t (maskUnion s t)*mulBasisCoeff L A (maskUnion s t) v w))):=by
  rw [Q41];apply Q0;intro t;rw [Q46,← Q12];congr 1;apply Q0;intro v
  rw [Int.mul_left_comm]
 have eR:maskSum k (λ x=>atomicMul L A g h x*mulBasisCoeff L A s x w)=maskSum k (λ t=>g t *
  maskSum k (λ v=>h v*(mulBasisCoeff L A t v (maskUnion t v)*mulBasisCoeff L A s (maskUnion t v) w))):=by
  rw [Q0 (λ x=>by rw [Q13]),Q41];apply Q0;intro t;rw [Q41];congr 1
  apply Q0;intro v;rw [Q46]
 rw [eL,eR];apply Q0;intro t;congr 1;apply Q0;intro v;congr 1
 simp only [mulBasisCoeff,Q15,Bool.and_true,Q51,Q21]
 have i1:=Q20 L A s t
 have i2:=Q20 L A (maskUnion s t) v
 have i3:=Q20 L A t v
 have i4:=Q20 L A s (maskUnion t v)
 rw [Q51] at i2
 have d1:=Q35 L A hA s t
 have d2:=Q35 L A hA (maskUnion s t) v
 rw [Q51] at d2
 generalize L.cdim (joinOf L A s)=a at *
 generalize L.cdim (joinOf L A t)=b at *
 generalize L.cdim (joinOf L A v)=c at *
 generalize L.cdim (joinOf L A (maskUnion s t))=x at *
 generalize L.cdim (joinOf L A (maskUnion t v))=y at *
 generalize L.cdim (joinOf L A (maskUnion s (maskUnion t v)))=z at *
 by_cases hc:a+b+c=z
 . have e1:=d1 (by omega)
   have e2:=d2 (by omega)
   rw [Q88 s t v e1,Q89 s t v (λ i ⟨h1,h2⟩=>e2 i ⟨by simp [maskUnion,h1],h2⟩),Q9,Q9]
   simp only [beq_iff_eq.2 (by omega:a+b=x),beq_iff_eq.2 (by omega:x+c=z),beq_iff_eq.2 (by omega:b+c=y),
    beq_iff_eq.2 (by omega:a+y=z),Bool.true_and,if_true]
   split
   . grind
   . simp
 . rw [Q27,Q27,if_neg,if_neg]
   . intro h;simp only [ba,beq_iff_eq] at h;omega
   . intro h;simp only [ba,beq_iff_eq] at h;omega
end V
namespace V
open OMA.S_mo_373040
variable (L:SubspaceLattice) {k:Nat} (A:Fin k -> L.Elem)
theorem Q77 {k:Nat} (s t:Fin k -> Bool) (i:Fin k) (h:t i=false) :
 maskErase (maskUnion s t) i=maskUnion (maskErase s i) t:=by
 funext j;simp only [maskErase,maskUnion];by_cases hj:j=i<;>simp_all
theorem Q78 {k:Nat} (s t:Fin k -> Bool) (i:Fin k) (h:s i=false) :
 maskErase (maskUnion s t) i=maskUnion s (maskErase t i):=by
 funext j;simp only [maskErase,maskUnion];by_cases hj:j=i<;>simp_all
def gt {k:Nat} (s:Fin k -> Bool) (i:Fin k):Int:=finSum k (λ l=>if s l && decide (i.val<l.val) then 1 else 0)
theorem Q67 {k:Nat} (s t:Fin k -> Bool) (i:Fin k) (hd:∀ i,¬ (s i=true∧t i=true)) :
 pos (maskUnion s t) i=pos s i+pos t i:=by
 simp only [pos];rw [← Q3];apply Q1;intro j;have:=hd j
 cases h1:s j<;>cases h2:t j<;>simp_all [maskUnion]
theorem Q85 {k:Nat} (s t:Fin k -> Bool) (i:Fin k) (hi:s i=true) :
 inv s t=inv (maskErase s i) t+pos t i:=by
 simp only [inv]
 rw [Q25 _ (λ l=>finSum k (λ j=>if maskErase s i l && t j && decide (j.val<l.val) then (1:Int) else 0)) i
  (λ l hl=>by rw [Q23 s hl])]
 simp only [Q24,hi,Bool.true_and,Bool.false_and];simp [pos,Q6]
theorem Q86 {k:Nat} (s t:Fin k -> Bool) (i:Fin k) (hi:t i=true) :
 inv s t=inv s (maskErase t i)+gt s i:=by
 simp only [inv,gt];rw [← Q3];apply Q1;intro l
 rw [Q25 _ (λ j=>if s l && maskErase t i j && decide (j.val<l.val) then (1:Int) else 0) i
  (λ j hj=>by rw [Q23 t hj])]
 simp only [Q24,hi,Bool.and_true,Bool.and_false];simp
theorem Q75 {k:Nat} (s:Fin k -> Bool) (i:Fin k) (hi:s i=false):cnt s=pos s i+gt s i:=by
 simp only [cnt,pos,gt];rw [← Q3];apply Q1;intro l
 by_cases h:l=i
 . subst h;simp [hi]
 . have:l.val≠i.val:=λ e=>h (Fin.ext e)
   cases s l<;>simp<;>by_cases h1:l.val<i.val<;>simp [h1]<;>omega
theorem Q53 (L:SubspaceLattice) {x y:L.Elem} (h:x≠y):L.beq x y=false:=by
 cases e:L.beq x y
 . rfl
 . exact absurd ((L.beq_iff _ _).1 e) h
theorem Q32 (L:SubspaceLattice) (x:L.Elem):L.beq x x=true:=(L.beq_iff x x).2 rfl
theorem Q90 (hA:∀ i,0<L.cdim (A i)) (s t:Fin k -> Bool) :
 atomicDiff L A (atomicMul L A (basis s) (basis t)) =
  cochainAdd (atomicMul L A (atomicDiff L A (basis s)) (basis t))
   (cochainSmul (koszulSign (atomicDeg L A s)) (atomicMul L A (basis s) (atomicDiff L A (basis t)))):=by
 funext w
 simp only [cochainAdd,cochainSmul]
 rw [Q49,Q34,Q34]
 simp only [atomicDiff]
 rw [Q46,Q13,Q13,Q14]
 rw [Q0 (λ a=>by rw [Q14])]
 simp only [diffBasisCoeff,Q65]
 rw [Q0 (λ a=>Q26 k _ _),Q40,Q0 (λ a=>Q26 k _ _),Q40]
 rw [Q1 (λ i=>Q16 k _ (maskErase s i) (λ t ht=>by
  rw [Q11 (λ e=>ht e.symm),Bool.and_false];simp))]
 rw [Q1 (λ i=>Q16 k _ (maskErase t i) (λ u hu=>by
  rw [Q11 (λ e=>hu e.symm),Bool.and_false];simp))]
 simp only [Q15,Bool.and_true]
 rw [← Q4,← Q4,← Q3]
 apply Q1;intro i
 simp only [mulBasisCoeff,Q21]
 have cs:=L.cdim_mono _ _ (Q19 L A s i)
 have ct:=L.cdim_mono _ _ (Q19 L A t i)
 have u1:=Q20 L A (maskErase s i) t
 have u2:=Q20 L A s (maskErase t i)
 by_cases hC:L.cdim (joinOf L A s)+L.cdim (joinOf L A t)=L.cdim (joinOf L A (maskUnion s t))
 . have hdd:=Q35 L A hA s t hC
   rw [if_pos (by simp only [ba,beq_iff_eq,Q15,and_true];exact hC)]
   cases hsi:s i<;>cases hti:t i
   . simp [maskUnion,hsi,hti]
   . have hst:maskUnion s t i=true:=by simp [maskUnion,hti]
     rw [Q78 s t i hsi]
     simp only [hst,Bool.true_and,Bool.false_and,Bool.false_eq_true,if_false,Int.zero_mul,Int.zero_add]
     rw [Q7 L A s (maskErase t i)] at u2 ⊢
     rw [Q7 L A s t] at hC ⊢
     by_cases hJ:joinOf L A (maskErase t i)=joinOf L A t
     . rw [hJ,Q32,Q32,beq_iff_eq.2 hC];simp only [Bool.true_and,Bool.and_true,hti,hsi,if_true]
       split
       . rw [← Q9,← Q9,← Q9];apply Q38
         have:=Q67 s t i hdd
         have:=Q86 s t i hti
         have:=Q75 s i hsi
         simp only [atomicDeg,Q17];omega
       . simp
     . rw [Q53 L hJ];simp only [Bool.false_eq_true,if_false,Int.zero_mul,Int.mul_zero]
       split
       . rename_i h;simp only [ba,L.beq_iff] at h
         exact absurd (Q56 L (Q19 L A t i) (by have:=congrArg L.cdim h.1;omega)) hJ
       . simp
   . have hst:maskUnion s t i=true:=by simp [maskUnion,hsi]
     rw [Q77 s t i hti]
     simp only [hst,Bool.true_and,Bool.false_and,Bool.false_eq_true,if_false,Int.zero_mul,Int.mul_zero,Int.add_zero]
     rw [Q7 L A (maskErase s i) t] at u1 ⊢
     rw [Q7 L A s t] at hC ⊢
     by_cases hJ:joinOf L A (maskErase s i)=joinOf L A s
     . rw [hJ,Q32,Q32,beq_iff_eq.2 hC];simp only [Bool.true_and,Bool.and_true,hti,hsi,if_true]
       split
       . rw [← Q9,← Q9];apply Q38
         have:=Q67 s t i hdd
         have:=Q85 s t i hsi
         omega
       . simp
     . rw [Q53 L hJ];simp only [Bool.false_eq_true,if_false,Int.zero_mul,Int.mul_zero]
       split
       . rename_i h;simp only [ba,L.beq_iff] at h
         exact absurd (Q56 L (Q19 L A s i) (by have:=congrArg L.cdim h.1;omega)) hJ
       . simp
   . exact absurd ⟨hsi,hti⟩ (hdd i)
 . have n0:(L.cdim (joinOf L A s)+L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t)) &&
    maskEq (maskUnion s t) (maskUnion s t))=false:=by
    cases h:(L.cdim (joinOf L A s)+L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion s t)))
    . rfl
    . exact absurd ((beq_iff_eq).1 h) hC
   rw [n0];simp only [Bool.false_eq_true,if_false,Int.zero_mul]
   have z1:((if (s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s))=true then koszulSign (pos s i) else 0) *
    if (L.cdim (joinOf L A (maskErase s i))+L.cdim (joinOf L A t) == L.cdim (joinOf L A (maskUnion (maskErase s i) t)) &&
     maskEq (maskUnion (maskErase s i) t) w)=true then koszulSign (inv (maskErase s i) t) else 0)=0:=by
    rw [Q27,if_neg];intro h
    simp only [ba,L.beq_iff,beq_iff_eq] at h
    obtain ⟨⟨_,hJ⟩,hc,_⟩:=h
    apply hC;rw [Q7,hJ,← Q7] at hc;exact hc
   have z2:((if (t i && L.beq (joinOf L A (maskErase t i)) (joinOf L A t))=true then koszulSign (pos t i) else 0) *
    if (L.cdim (joinOf L A s)+L.cdim (joinOf L A (maskErase t i)) == L.cdim (joinOf L A (maskUnion s (maskErase t i))) &&
     maskEq (maskUnion s (maskErase t i)) w)=true then koszulSign (inv s (maskErase t i)) else 0)=0:=by
    rw [Q27,if_neg];intro h
    simp only [ba,L.beq_iff,beq_iff_eq] at h
    obtain ⟨⟨_,hJ⟩,hc,_⟩:=h
    apply hC;rw [Q7,hJ,← Q7] at hc;exact hc
   rw [z1,z2];omega
end V
namespace V
open OMA.S_mo_373040
def Q39:SubspaceLattice where
 Elem:=Fin 5
 beq:=λ x y=>x == y
 beq_iff:=λ x y=>beq_iff_eq
 le:=λ x y=>mixLe x y=true
 join:=mixJoin
 meet:=mixMeet
 bot:=0
 cdim:=mixCdim
 le_refl:=by decide
 le_trans:=by decide
 le_antisymm:=by decide
 bot_le:=by decide
 le_join_left:=by decide
 le_join_right:=by decide
 join_le:=by decide
 meet_le_left:=by decide
 meet_le_right:=by decide
 le_meet:=by decide
 cdim_bot:=rfl
 cdim_mono:=by decide
 cdim_strict_mono:=by decide
 cdim_submod:=by decide
def Q92:FinPoset 5:=⟨mixLe,by decide,by decide,by decide⟩
def Q91 (a b:Fin 5):Int:=if a=b then 1 else if a=0∧b=4 then 2 else if mixLe a b=true then -1 else 0
theorem m3 (t:Fin 3 -> Bool):t=mask3 (t 0) (t 1) (t 2):=by
 funext i;match i with
 | ⟨0,_⟩=>rfl
 | ⟨1,_⟩=>rfl
 | ⟨2,_⟩=>rfl
theorem Q8 (F G:(Fin 3 -> Bool) -> Int) (h:∀ b0 b1 b2:Bool,F (mask3 b0 b1 b2)=G (mask3 b0 b1 b2)):F=G:=by
 funext t;rw [m3 t];exact h _ _ _
theorem Q36 {n:Nat} (i:Fin (n+1)):i=Fin.last n∨∃ j:Fin n,i=j.castSucc:=by
 by_cases h:i.val<n
 . exact Or.inr ⟨⟨i.val,h⟩,Fin.ext rfl⟩
 . exact Or.inl (Fin.ext (by have:=i.isLt;simp;omega))
theorem Q31:∀ (n:Nat) (p:Fin n -> Bool),isOpenChain.allIn n p=true↔∀ i,p i=true:=by
 intro n;induction n with
 | zero=>intro p;simp only [isOpenChain.allIn,true_iff];intro i;exact i.elim0
 | succ n ih =>
  intro p;simp only [isOpenChain.allIn,ba,ih]
  constructor
  . intro ⟨h1,h2⟩ i;rcases Q36 i with rfl|⟨j,rfl⟩
    . exact h1
    . exact h2 j
  . intro h;exact ⟨h _,λ j=>h _⟩
theorem Q33 {m:Nat} (le:Fin m -> Fin m -> Bool) (a b:Fin m) (s:Fin m -> Bool) :
 isOpenChain le a b s=true↔(∀ x,s x=true -> strictLt le a x=true∧strictLt le x b=true) ∧
  (∀ x y,s x=true -> s y=true -> le x y=true∨le y x=true):=by
 simp only [isOpenChain,ba,Q31,Bool.or_eq_true,Bool.not_eq_true']
 constructor
 . intro ⟨h1,h2⟩
   refine ⟨λ x hx=>?_,λ x y hx hy=>?_⟩
   . rcases h1 x with h|h
     . rw [hx] at h;exact absurd h (by decide)
     . exact h
   . rcases h2 x y with h|h
     . simp [hx,hy] at h
     . exact h
 . intro ⟨h1,h2⟩
   refine ⟨λ x=>?_,λ x y=>?_⟩
   . cases hx:s x
     . exact Or.inl rfl
     . exact Or.inr (h1 x hx)
   . cases hx:s x<;>cases hy:s y<;>simp<;>exact h2 x y hx hy
section
variable {m:Nat} (P:FinPoset m)
theorem Q5 (x y:Fin m):strictLt P.le x y=true↔P.le x y=true∧x≠y:=by
 simp [strictLt]
theorem Q68 {x y z:Fin m} (h1:strictLt P.le x y=true) (h2:strictLt P.le y z=true) :
 strictLt P.le x z=true:=by
 rw [Q5] at *
 refine ⟨P.le_trans _ _ _ h1.1 h2.1,λ e=>?_⟩
 subst e;exact h2.2 (P.le_antisymm _ _ h2.1 h1.1)
theorem Q43 (x:Fin m):strictLt P.le x x=false:=by simp [strictLt]
theorem Q81 {n:Nat} (h:Fin n -> Int) (j:Fin n) (hn:∀ i,0≤h i):h j≤finSum n h:=by
 rw [Q25 h (λ i=>if i=j then 0 else h i) j (λ i hi=>by simp [hi])]
 have:=Q48 n (λ i=>if i=j then 0 else h i) (λ i=>by split<;>simp_all)
 rw [if_pos rfl];omega
theorem Q59 {n:Nat} (f g:Fin n -> Int) (j:Fin n) (h:∀ i,f i≤g i) (hj:f j<g j) :
 finSum n f<finSum n g:=by
 have e:=Q3 n f (λ i=>g i-f i)
 have e1:finSum n (λ i=>f i+(g i-f i))=finSum n g:=Q1 (λ i=>by omega)
 have:=Q81 (λ i=>g i-f i) j (λ i=>by have:=h i;omega)
 omega
theorem Q73 (s:Fin m -> Bool) (hc:∀ x y,s x=true -> s y=true -> P.le x y=true∨P.le y x=true) :
 ∀ (n:Nat) x,s x=true -> finSum m (λ z=>if s z && strictLt P.le x z then 1 else 0)≤(n:Int) ->
  ∃ x,s x=true∧∀ y,s y=true -> P.le y x=true:=by
 intro n;induction n using Nat.strongRecOn with
 | _ n ih =>
  intro x hx hn
  by_cases hm:∀ y,s y=true -> P.le y x=true
  . exact ⟨x,hx,hm⟩
  . have:∃ y,s y=true∧P.le y x=false:=by
     apply Classical.byContradiction;intro hne
     exact hm (λ y hy=>by cases h:P.le y x;exact absurd ⟨y,hy,h⟩ hne;rfl)
    obtain ⟨y,hy,hyx⟩:=this
    have hxy:strictLt P.le x y=true:=by
     rw [Q5];refine ⟨?_,λ e=>by subst e;rw [P.le_refl] at hyx;exact Bool.noConfusion hyx⟩
     rcases hc x y hx hy with h|h
     . exact h
     . rw [h] at hyx;exact Bool.noConfusion hyx
    have hlt:=Q59 (λ z=>if s z && strictLt P.le y z then (1:Int) else 0)
     (λ z=>if s z && strictLt P.le x z then 1 else 0) y (λ z=>by
      cases h1:s z
      . simp
      . cases h2:strictLt P.le y z
        . simp;split<;>omega
        . simp [Q68 P hxy h2]) (by simp [hy,hxy,Q43])
    have h0:=Q18 (λ z=>s z && strictLt P.le y z)
    exact ih (finSum m (λ z=>if s z && strictLt P.le y z then 1 else 0)).toNat (by omega) y hy (by omega)
end
end V
namespace V
open OMA.S_mo_373040
variable (L:SubspaceLattice) {k:Nat} (A:Fin k -> L.Elem)
theorem Q76 (s t:Fin k -> Bool)
 (h:diffBasisCoeff L A s t≠0):joinOf L A t=joinOf L A s∧atomicDeg L A t=atomicDeg L A s+1:=by
 obtain ⟨i,hi⟩:=Q80 k _ h
 split at hi
 . rename_i hc
   simp only [ba,L.beq_iff,Q22] at hc
   obtain ⟨⟨h1,h2⟩,rfl⟩:=hc
   refine ⟨h2,?_⟩
   simp only [atomicDeg,Q17,h2]
   have:=Q54 s i h1;omega
 . exact absurd rfl hi
theorem Q71 (L:SubspaceLattice):∀ {k:Nat} (A:Fin k -> L.Elem),(∀ i,L.cdim (A i)=1) ->
 ∀ s:Fin k -> Bool,(L.cdim (joinOf L A s):Int)≤cnt s:=by
 intro k;induction k with
 | zero=>intro A _ s;simp [joinOf,cnt,finSum,L.cdim_bot]
 | succ k ih =>
  intro A hA s
  have:=ih (λ j=>A j.castSucc) (λ j=>hA _) (λ j=>s j.castSucc)
  simp only [joinOf,cnt,finSum] at this ⊢
  split
  . rename_i h
    have:=L.cdim_submod (joinOf L (λ i=>A i.castSucc) λ i=>s i.castSucc) (A (Fin.last k))
    have:=hA (Fin.last k);omega
  . omega
theorem os1 (s:Fin k -> Bool) (h1:∀ i,L.cdim (A i)=1)
 (h2:L.cdim (joinOf L A s)=maskCard s):atomicDiff L A (basis s)=cochainZero k:=by
 rw [Q34];funext t;apply Q6;intro i
 rw [if_neg];intro hc
 simp only [ba,L.beq_iff] at hc
 have e:=Q71 L A h1 (maskErase s i)
 rw [hc.1.2,h2,Q17,Q54 s i hc.1.1] at e;omega
theorem os2 (s:Fin k -> Bool)
 (h:∀ i,s i=true -> joinOf L A (maskErase s i)=joinOf L A s):atomicDiff L A (basis s)=osBoundary s:=by
 rw [Q34];funext t;apply Q1;intro i
 cases hs:s i
 . simp
 . rw [show L.beq (joinOf L A (maskErase s i)) (joinOf L A s)=true from (L.beq_iff _ _).2 (h i hs)];simp
theorem gm {m:Nat} (P:FinPoset m) (mu:Fin m -> Fin m -> Int) (hmu:IsMobius P mu) (cdim:Fin m -> Nat)
 (bot top:Fin m) (hb:∀ x,P.le bot x=true) (ht:∀ x,P.le x top=true) (hlt:strictLt P.le bot top=true) :
 gmEulerChar (λ x=>2*cdim x) mu bot=0:=by
 rw [← hmu.2.1 bot top hlt]
 apply Q1;intro x
 have e:koszulSign ((2*cdim x:Nat):Int)=1:=Q38 (b:=0) (by omega)
 show koszulSign ((2*cdim x:Nat):Int)*mu bot x=(if (P.le bot x && P.le x top)=true then mu bot x else 0)
 rw [e,hb,ht];simp
end V
namespace V
open OMA.S_mo_373040
def tog {k:Nat} (x:Fin k) (s:Fin k -> Bool):Fin k -> Bool:=λ i=>if i=x then !s i else s i
theorem Q93:∀ (k:Nat) (x:Fin k) (f:(Fin k -> Bool) -> Int),maskSum k f=maskSum k (λ s=>f (tog x s)):=by
 intro k;induction k with
 | zero=>intro x;exact x.elim0
 | succ k ih =>
  intro x f
  simp only [maskSum]
  rcases Q36 x with rfl|⟨y,rfl⟩
  . have e:∀ (s:Fin k -> Bool) (b:Bool),tog (Fin.last k) (maskSnoc s b)=maskSnoc s (!b):=by
     intro s b;funext i;simp only [tog]
     rcases Q36 i with rfl|⟨j,rfl⟩
     . simp [Q30]
     . rw [if_neg (λ h=>by have:=congrArg Fin.val h;simp at this;omega)];simp only [Q29]
    simp only [e,Bool.not_false,Bool.not_true];omega
  . have e:∀ (s:Fin k -> Bool) (b:Bool),tog y.castSucc (maskSnoc s b)=maskSnoc (tog y s) b:=by
     intro s b;funext i;simp only [tog]
     rcases Q36 i with rfl|⟨j,rfl⟩
     . rw [if_neg (λ h=>by have:=congrArg Fin.val h;simp at this;omega),Q30,Q30]
     . rw [Q29,Q29]
       by_cases h:j=y
       . subst h;simp [tog]
       . rw [if_neg (λ e=>h (Fin.castSucc_inj.1 e))];simp only [tog];rw [if_neg h]
    simp only [e]
    rw [ih y (λ s=>f (maskSnoc s false)),ih y (λ s=>f (maskSnoc s true))]
section
variable {m:Nat} (P:FinPoset m)
def T (a b:Fin m) (s:Fin m -> Bool):Int :=
 if isOpenChain P.le a b s=true then koszulSign ((maskCard s:Int)+1) else 0
def gx (a b x:Fin m) (s:Fin m -> Bool):Int :=
 if (s x && isOpenChain.allIn m (λ y=>!s y || P.le y x) && isOpenChain P.le a b s)=true then
  koszulSign ((maskCard s:Int)+1) else 0
theorem Q94 (a b x:Fin m) (hax:strictLt P.le a x=true) (hxb:strictLt P.le x b=true) (c:Fin m -> Bool) :
 gx P a b x (tog x c) =-T P a x c:=by
 simp only [gx,T]
 cases hcx:c x
 . have hs:tog x c x=true:=by simp [tog,hcx]
   have hy:∀ y,y≠x -> tog x c y=c y:=λ y hy=>by simp [tog,hy]
   have hcard:(maskCard (tog x c):Int)=maskCard c+1:=by
    rw [Q17,Q17];simp only [cnt]
    rw [Q25 (λ i=>if tog x c i=true then (1:Int) else 0) (λ i=>if c i=true then 1 else 0) x
     (λ i hi=>by rw [hy i hi])]
    rw [hs,hcx];simp
   rw [hcard,Q60 (b:=(maskCard c:Int)+1) (by omega)]
   have key:(tog x c x && isOpenChain.allIn m (λ y=>!tog x c y || P.le y x) && isOpenChain P.le a b (tog x c))=true
   ↔isOpenChain P.le a x c=true:=by
    simp only [ba,Q31,Bool.or_eq_true,Bool.not_eq_true',Q33,hs,true_and]
    constructor
    . intro ⟨hmax,h1,h2⟩
      refine ⟨λ y hcy=>?_,λ y z h3 h4=>?_⟩
      . have hne:y≠x:=λ e=>by subst e;rw [hcx] at hcy;exact Bool.noConfusion hcy
        have:=h1 y (by rw [hy y hne];exact hcy)
        refine ⟨this.1,(Q5 P y x).2 ⟨?_,hne⟩⟩
        rcases hmax y with h|h
        . rw [hy y hne,hcy] at h;exact Bool.noConfusion h
        . exact h
      . have n3:y≠x:=λ e=>by subst e;rw [hcx] at h3;exact Bool.noConfusion h3
        have n4:z≠x:=λ e=>by subst e;rw [hcx] at h4;exact Bool.noConfusion h4
        exact h2 y z (by rw [hy y n3];exact h3) (by rw [hy z n4];exact h4)
    . intro ⟨h1,h2⟩
      have hin:∀ y,tog x c y=true -> y=x∨(c y=true∧y≠x):=λ y h=>by
       by_cases e:y=x
       . exact Or.inl e
       . exact Or.inr ⟨by rw [← hy y e];exact h,e⟩
      refine ⟨λ y=>?_,λ y h=>?_,λ y z hy' hz'=>?_⟩
      . cases ht:tog x c y
        . exact Or.inl rfl
        . rcases hin y ht with rfl|⟨hc,_⟩
          . exact Or.inr (P.le_refl _)
          . exact Or.inr ((Q5 P y x).1 (h1 y hc).2).1
      . rcases hin y h with rfl|⟨hc,_⟩
        . exact ⟨hax,hxb⟩
        . exact ⟨(h1 y hc).1,Q68 P (h1 y hc).2 hxb⟩
      . rcases hin y hy' with rfl|⟨hc,_⟩<;>rcases hin z hz' with rfl|⟨hd,_⟩
        . exact Or.inl (P.le_refl _)
        . exact Or.inr ((Q5 P z y).1 (h1 z hd).2).1
        . exact Or.inl ((Q5 P y z).1 (h1 y hc).2).1
        . exact h2 y z hc hd
   by_cases hk:isOpenChain P.le a x c=true
   . rw [if_pos (key.2 hk),if_pos hk]
   . rw [if_neg (λ h=>hk (key.1 h)),if_neg hk];rfl
 . have hs:tog x c x=false:=by simp [tog,hcx]
   rw [hs]
   have:isOpenChain P.le a x c=false:=by
    cases h:isOpenChain P.le a x c
    . rfl
    . have:=((Q33 _ a x c).1 h).1 x hcx;rw [Q43] at this;exact Bool.noConfusion this.2
   simp [this]
theorem Q70 (a b:Fin m) (s:Fin m -> Bool) :
 T P a b s=(if maskEq s (λ _=>false)=true then -1 else 0) +
  finSum m (λ x=>if (strictLt P.le a x && strictLt P.le x b)=true then gx P a b x s else 0):=by
 simp only [T]
 by_cases hc:isOpenChain P.le a b s=true
 . rw [if_pos hc]
   by_cases he:s=λ _=>false
   . subst he
     rw [if_pos (Q15 _),Q6 m _ (λ x=>by simp [gx])]
     have:(maskCard (λ _:Fin m=>false):Int)=0:=by
      rw [Q17];exact Q6 _ _ (λ _=>rfl)
     rw [this];rfl
   . rw [if_neg (by rw [Q11 he];exact Bool.noConfusion)]
     have ⟨x0,hx0⟩:∃ x,s x=true:=by
      apply Classical.byContradiction;intro hn
      exact he (funext λ x=>by cases h:s x;rfl;exact absurd ⟨x,h⟩ hn)
     have hch:=(Q33 _ a b s).1 hc
     obtain ⟨x,hx,hmax⟩:=Q73 P s hch.2 (finSum m (λ z=>if s z && strictLt P.le x0 z then 1 else 0)).toNat x0 hx0
      (by have:=Q18 (λ z=>s z && strictLt P.le x0 z);omega)
     have hgx:gx P a b x s=koszulSign ((maskCard s:Int)+1):=by
      rw [gx,if_pos]
      simp only [ba,Q31,Bool.or_eq_true,Bool.not_eq_true']
      refine ⟨⟨hx,λ y=>?_⟩,hc⟩
      cases h:s y
      . exact Or.inl rfl
      . exact Or.inr (hmax y h)
     rw [Q37 m _ x (λ y hy=>by
      suffices h0:gx P a b y s=0 by rw [h0];split<;>rfl
      rw [gx,if_neg]
      simp only [ba,Q31,Bool.or_eq_true,Bool.not_eq_true']
      intro ⟨⟨h1,h2⟩,_⟩
      apply hy;apply P.le_antisymm _ _ (hmax y h1)
      rcases h2 x with h|h
      . rw [hx] at h;exact Bool.noConfusion h
      . exact h)]
     rw [if_pos (by rw [ba];exact hch.1 x hx),hgx];omega
 . rw [if_neg hc]
   have hne:s≠λ _=>false:=λ e=>hc (by subst e;rw [Q33];simp)
   rw [if_neg (by rw [Q11 hne];exact Bool.noConfusion),Q6 m _ (λ x=>by
    suffices h0:gx P a b x s=0 by rw [h0];split<;>rfl
    rw [gx,if_neg (λ h=>hc (by simp only [ba] at h;exact h.2))])]
   rfl
theorem Q74 (a b:Fin m) :
 orderComplexChi P.le a b=-1-finSum m (λ x=>if (strictLt P.le a x && strictLt P.le x b)=true then
  orderComplexChi P.le a x else 0):=by
 have e1:orderComplexChi P.le a b=maskSum m (T P a b):=rfl
 rw [e1,Q0 (Q70 P a b),Q62,Q16 m _ (λ _=>false) (λ s hs=>by rw [Q11 hs];rfl),
  if_pos (Q15 _),Q40]
 have:∀ x,maskSum m (λ s=>if (strictLt P.le a x && strictLt P.le x b)=true then gx P a b x s else 0) =
 -(if (strictLt P.le a x && strictLt P.le x b)=true then orderComplexChi P.le a x else 0):=by
  intro x
  split
  . rename_i h;simp only [ba] at h
    rw [Q93 m x,Q0 (λ c=>Q94 P a b x h.1 h.2 c),show orderComplexChi P.le a x=maskSum m (T P a x) from rfl,
     ← Int.neg_one_mul,← Q12]
    apply Q0;intro c;omega
  . simp only [Int.neg_zero];exact Q42 m _ (λ _=>rfl)
 have hneg:finSum m (λ x=>-(if (strictLt P.le a x && strictLt P.le x b)=true then orderComplexChi P.le a x else 0)) =
 -finSum m (λ x=>if (strictLt P.le a x && strictLt P.le x b)=true then orderComplexChi P.le a x else 0):=by
  rw [← Int.neg_one_mul,← Q4];exact Q1 (λ i=>by omega)
 rw [Q1 this,hneg];omega
theorem Q82 (mu:Fin m -> Fin m -> Int) (hmu:IsMobius P mu) :
 ∀ (n:Nat) (b:Fin m),finSum m (λ y=>if P.le y b then 1 else 0)≤(n:Int) ->
  ∀ a,strictLt P.le a b=true -> mu a b=orderComplexChi P.le a b:=by
 intro n;induction n using Nat.strongRecOn with
 | _ n ih =>
  intro b hb a hab
  have hsum:=hmu.2.1 a b hab
  have hne:a≠b:=((Q5 P a b).1 hab).2
  rw [Q1 (g:=λ x=>(if x=a then 1 else 0)+(if x=b then mu a b else 0) +
   (if (strictLt P.le a x && strictLt P.le x b)=true then orderComplexChi P.le a x else 0)) (λ x=>by
    by_cases h1:x=a
    . subst h1;rw [if_pos (by rw [P.le_refl,((Q5 P x b).1 hab).1];rfl),hmu.1,Q43];simp [hne]
    . by_cases h2:x=b
      . subst h2;rw [if_pos (by rw [P.le_refl,((Q5 P a x).1 hab).1];rfl),Q43];simp [h1]
      . rw [if_neg h1,if_neg h2]
        by_cases h3:(P.le a x && P.le x b)=true
        . simp only [ba] at h3
          have s1:strictLt P.le a x=true:=(Q5 P a x).2 ⟨h3.1,λ e=>h1 e.symm⟩
          have s2:strictLt P.le x b=true:=(Q5 P x b).2 ⟨h3.2,h2⟩
          rw [if_pos (by simp only [ba];exact h3),if_pos (by rw [s1,s2];rfl)]
          have hlt:finSum m (λ y=>if P.le y x then (1:Int) else 0)<finSum m (λ y=>if P.le y b then 1 else 0) :=
           Q59 _ _ b (λ y=>by
            cases h:P.le y x
            . simp;split<;>omega
            . simp [P.le_trans _ _ _ h h3.2]) (by
              rw [P.le_refl];simp only [if_true]
              rw [if_neg (λ h=>h2 (P.le_antisymm _ _ h3.2 (by simpa using h)))];omega)
          have h0:=Q18 (λ y=>P.le y x)
          rw [ih (finSum m (λ y=>if P.le y x then 1 else 0)).toNat (by omega) x (by omega) a s1];omega
        . rw [if_neg h3,if_neg (λ h=>h3 (by
           simp only [ba] at h ⊢;exact ⟨((Q5 P a x).1 h.1).1,((Q5 P x b).1 h.2).1⟩))];rfl)] at hsum
  rw [Q3,Q3,Q37 m _ a (λ x hx=>by simp [hx]),Q37 m _ b (λ x hx=>by simp [hx])] at hsum
  simp only [if_true] at hsum
  rw [Q74];omega
end
end V
theorem OMA.solution:type_of% @OMA.S_mo_373040.main :=
 ⟨λ m P mu hmu=>⟨λ a b hab=>V.Q82 P mu hmu (OMA.S_mo_373040.finSum m (λ y=>if P.le y b then 1 else 0)).toNat b
  (by have:=V.Q18 (λ y=>P.le y b);omega) a hab,
  λ cdim bot top hb ht hlt=>V.gm P mu hmu cdim bot top hb ht hlt⟩,
  λ L k A hA=>⟨λ f=>V.dd L A f,λ s t h=>V.Q76 L A s t h,λ f=>⟨V.Q96 L A f,V.Q97 L A f⟩,
   λ f g h=>V.Q10 L A hA f g h,λ s t=>V.Q2 L A hA s t,λ s t=>V.Q90 L A hA s t,
   λ s h1 h2=>V.os1 L A s h1 h2,λ s h=>V.os2 L A s h⟩,
 ⟨V.Q39,V.Q92,V.Q91,⟨rfl,λ x=>rfl,λ x y=>rfl,λ x y=>rfl,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide,V.Q8 _ _ (by decide),V.Q8 _ _ (by decide),V.Q8 _ _ (by decide),
  V.Q8 _ _ (by decide),V.Q8 _ _ (by decide),V.Q8 _ _ (by decide),V.Q8 _ _ (by decide),V.Q8 _ _ (by decide),
  V.Q8 _ _ (by decide),V.Q8 _ _ (by decide)⟩,rfl,⟨by decide,by decide,by decide⟩,by decide,by decide,
  by decide,by decide,by decide,by decide⟩⟩

import OMAStatements.S_sroiq_cq_entailment
import Mathlib

open OMA.S_sroiq_cq_entailment Turing.ToPartrec Filter
namespace OMA_Helpers

abbrev S := List (Option Bool)
abbrev R := S → S → Prop
abbrev Mdl := R → R
abbrev Rule := List R × R

def path (m : Mdl) : List R → R
  | [] => Eq
  | a :: l => fun x y => ∃ z, m a x z ∧ path m l z y

def ok (m : Mdl) (r : Rule) := ∀ x y, path m r.1 x y → m r.2 x y
def push (a : Option Bool) : R := fun x y => y = a :: x
def pop (a : Option Bool) : R := fun x y => x = a :: y
def base (m : Mdl) := ∀ a x, m (push a) x (a :: x) ∧ m (pop a) (a :: x) x

def F : Filter Mdl where
  sets := {p | ∃ l : List Rule, ∀ m, base m → (∀ r ∈ l, ok id r → ok m r) → m ∈ p}
  univ_sets := ⟨[], by simp⟩
  sets_of_superset := by
    rintro p q ⟨l,h⟩ hp
    exact ⟨l, fun m b e => hp (h m b e)⟩
  inter_sets := by
    rintro p q ⟨l,h⟩ ⟨k,g⟩
    exact ⟨l ++ k, fun m b e => ⟨h m b (fun r hr => e r (by simp [hr])),
      g m b (fun r hr => e r (by simp [hr]))⟩⟩

theorem rule (l : List R) (a : R) (h : ∀ x y, path id l x y → a x y) :
    ∀ᶠ m in F, ∀ x y, path m l x y → m a x y :=
  ⟨[(l,a)], fun m _ e => e (l,a) (by simp) h⟩

theorem basic : ∀ᶠ m in F, base m := ⟨[], fun _ h _ => h⟩

abbrev Gen (a : R) := ∀ᶠ m in F, ∀ ⦃x y⦄, a x y → m a x y

abbrev E := (none : Option Bool)
abbrev Z := some false
abbrev U := some true

def num : ℕ → S → S
  | 0, s => Z :: s
  | n+1, s => U :: num n s

def fr : List ℕ → S → S
  | [], s => E :: s
  | n :: v, s => num n (fr v s)

def liftN (a : R) : R := fun x y => ∃ n s t, x = num n s ∧ y = num n t ∧ a s t
theorem liftSim {a : R} : ∀ᶠ m in F, ∀ n s t, m a s t → m (liftN a) (num n s) (num n t) := by
  filter_upwards [basic, rule [pop Z,a,push Z] (liftN a) (by
    simp only [path, id_eq, pop, push]
    rintro _ _ ⟨s,rfl,t,h,_,rfl,rfl⟩
    exact ⟨0,s,t,rfl,rfl,h⟩),
    rule [pop U,liftN a,push U] (liftN a) (by
      simp only [path, id_eq, pop, push]
      rintro _ _ ⟨_,rfl,_,⟨n,s,t,rfl,rfl,h⟩,_,rfl,rfl⟩
      exact ⟨n+1,s,t,rfl,rfl,h⟩)] with m b p q n s t h
  induction n with
  | zero => exact p _ _ ⟨_,(b Z _).2,_,h,_,(b Z _).1,rfl⟩
  | succ n ih => exact q _ _ ⟨_,(b U _).2,_,ih,_,(b U _).1,rfl⟩

theorem liftNg {a : R} (ha : Gen a) : Gen (liftN a) := by
  filter_upwards [ha,liftSim (a := a)] with m h g
  rintro _ _ ⟨n,s,t,rfl,rfl,e⟩
  exact g n s t (h e)

def pack : List Bool → S → S
  | [], s => E :: s
  | a :: w, s => some a :: pack w s

theorem packed (v : List ℕ) : ∃ w, ∀ s, fr v s = pack w s := by
  induction v with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons n v ih =>
    obtain ⟨w,h⟩ := ih
    induction n with
    | zero => exact ⟨false :: w, fun s => by simp [fr,num,pack,h]⟩
    | succ n ih =>
      obtain ⟨u,g⟩ := ih
      exact ⟨true :: u, fun s => congrArg (List.cons U) (g s)⟩

def ins (a : Bool) : R := fun x y => ∃ w s, x = pack w s ∧ y = pack w (some a :: s)

theorem both {P : Bool → Mdl → Prop} (h : ∀ a, ∀ᶠ m in F, P a m) :
    ∀ᶠ m in F, ∀ a, P a m := by
  filter_upwards [h true,h false] with m t f a
  cases a <;> assumption

theorem insG (a : Bool) : Gen (ins a) := by
  filter_upwards [basic, rule [pop E,push (some a),push E] (ins a) (by
    simp only [path,id_eq,pop,push]
    rintro _ _ ⟨s,rfl,_,rfl,_,rfl,rfl⟩
    exact ⟨[],s,rfl,rfl⟩),
    both (fun b => rule [pop (some b),ins a,push (some b)] (ins a) (by
      simp only [path,id_eq,pop,push]
      rintro _ _ ⟨_,rfl,_,⟨w,s,rfl,rfl⟩,_,rfl,rfl⟩
      exact ⟨b::w,s,rfl,rfl⟩))] with m d p q
  rintro _ _ ⟨w,s,rfl,rfl⟩
  induction w with
  | nil => exact p _ _ ⟨_,(d E _).2,_,(d _ _).1,_,(d E _).1,rfl⟩
  | cons b w ih => exact q b _ _ ⟨_,(d _ _).2,_,ih,_,(d _ _).1,rfl⟩

theorem packInj {v w s t} (h : pack v s = pack w t) : v = w ∧ s = t := by
  induction v generalizing w with
  | nil => cases w <;> simp_all [pack,E]
  | cons a v ih =>
    cases w <;> simp [pack,E] at *
    grind

def dup : R := fun x y => ∃ w s, x = pack w s ∧ y = pack w x

theorem dupG : Gen dup := by
  filter_upwards [basic, both insG, rule [pop E,push E,push E] dup (by
    simp only [path,id_eq,pop,push]
    rintro _ _ ⟨s,rfl,_,rfl,_,rfl,rfl⟩
    exact ⟨[],s,rfl,rfl⟩),
    both (fun b => rule [pop (some b),dup,ins b,push (some b)] dup (by
      simp only [path,id_eq,pop,push]
      rintro _ _ ⟨_,rfl,_,⟨w,s,rfl,rfl⟩,_,⟨u,t,h,rfl⟩,_,rfl,rfl⟩
      obtain ⟨rfl,rfl⟩ := packInj h
      exact ⟨b::w,s,rfl,rfl⟩))] with m d g p q
  rintro _ _ ⟨w,s,rfl,rfl⟩
  induction w with
  | nil => exact p _ _ ⟨_,(d E _).2,_,(d E _).1,_,(d E _).1,rfl⟩
  | cons b w ih =>
    exact q b _ _ ⟨_,(d _ _).2,_,ih,_,g b ⟨w,_,rfl,rfl⟩,_,(d _ _).1,rfl⟩

def erase : R := fun x y => ∃ w, x = pack w y
theorem eraseG : Gen erase := by
  filter_upwards [basic,rule [pop E] erase (by
    simp only [path,id_eq,pop]
    rintro _ _ ⟨_,rfl,rfl⟩
    exact ⟨[],rfl⟩),
    both (fun b => rule [pop (some b),erase] erase (by
      simp only [path,id_eq,pop]
      rintro _ _ ⟨_,rfl,_,⟨w,rfl⟩,rfl⟩
      exact ⟨b::w,rfl⟩))] with m d p q
  rintro _ _ ⟨w,rfl⟩
  induction w with
  | nil => exact p _ _ ⟨_,(d E _).2,rfl⟩
  | cons b w ih => exact q b _ _ ⟨_,(d _ _).2,_,ih,rfl⟩

theorem numInj {n k s t} (h : num n s = num k t) : n = k ∧ s = t := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [num,Z,U]
  | succ n ih =>
    cases k <;> simp [num,Z,U] at *
    grind

def readH : R := fun x y => (∃ s, x = E::s ∧ y = Z::x) ∨ ∃ n s, x = num n s ∧ y = x
theorem readG : Gen readH := by
  filter_upwards [basic,rule [pop E,push E,push Z] readH (by
    simp only [path,id_eq,pop,push]
    rintro _ _ ⟨s,rfl,_,rfl,_,rfl,rfl⟩
    exact .inl ⟨s,rfl,rfl⟩),
    liftNg (a := Eq) (by
      filter_upwards [rule [] Eq (by simp [path])] with m h x y e
      exact h x y e),
    rule [liftN Eq] readH (by
      simp only [path,id_eq]
      rintro _ _ ⟨_,⟨n,s,_,rfl,rfl,rfl⟩,rfl⟩
      exact .inr ⟨n,s,rfl,rfl⟩)] with m b p g q
  rintro _ _ (⟨s,rfl,rfl⟩ | ⟨n,s,rfl,rfl⟩)
  · exact p _ _ ⟨_,(b _ _).2,_,(b _ _).1,_,(b _ _).1,rfl⟩
  · exact q _ _ ⟨_,g ⟨n,s,s,rfl,rfl,rfl⟩,rfl⟩

theorem readI (v : List ℕ) (s : S) : readH (fr v s) (num v.headI (fr v.tail s)) := by
  cases v with
  | nil => exact .inl ⟨s,rfl,rfl⟩
  | cons n v => exact .inr ⟨n,_,rfl,rfl⟩

theorem readD {v s y} (h : readH (fr v s) y) : y = num v.headI (fr v.tail s) := by
  cases v with
  | nil =>
    rcases h with ⟨_,_,rfl⟩ | ⟨n,_,e,_⟩
    · rfl
    · cases n <;> cases e
  | cons n v =>
    rcases h with ⟨_,e,_⟩ | ⟨_,_,_,rfl⟩
    · cases n <;> cases e
    · rfl

def skipN : R := fun x y => ∃ n, x = num n y
theorem skipG : Gen skipN := by
  filter_upwards [basic,rule [pop Z] skipN (by
    simp only [path,id_eq,pop]
    rintro _ _ ⟨_,rfl,rfl⟩
    exact ⟨0,rfl⟩),
    rule [pop U,skipN] skipN (by
      simp only [path,id_eq,pop]
      rintro _ _ ⟨_,rfl,_,⟨n,rfl⟩,rfl⟩
      exact ⟨n+1,rfl⟩)] with m b p q
  rintro _ _ ⟨n,rfl⟩
  induction n with
  | zero => exact p _ _ ⟨_,(b _ _).2,rfl⟩
  | succ n ih => exact q _ _ ⟨_,(b _ _).2,_,ih,rfl⟩

theorem erased {v s t} (h : erase (fr v s) t) : s = t := by
  obtain ⟨w,e⟩ := h
  obtain ⟨u,g⟩ := packed v
  exact (packInj ((g s).symm.trans e)).2

theorem erasedI (v s) : erase (fr v s) s := by
  obtain ⟨w,h⟩ := packed v
  exact ⟨w,h s⟩

def run (f : Code) : R := fun x y => ∀ v s, x = fr v s →
  ∃ w ∈ f.eval v, y = fr w s
abbrev Sim (f : Code) := ∀ᶠ m in F, ∀ v w s, w ∈ f.eval v → m (run f) (fr v s) (fr w s)

theorem tailS : Sim .tail := by
  filter_upwards [readG,skipG,rule [readH,skipN] (run .tail) (by
    rintro _ _ ⟨_,h,_,⟨n,e⟩,rfl⟩ v s rfl
    obtain ⟨_,rfl⟩ := numInj ((readD h).symm.trans e)
    exact ⟨_,Part.mem_some _,rfl⟩)] with m g d p v w s h
  have : w = v.tail := Part.mem_some_iff.mp h
  subst w
  exact p _ _ ⟨_,g (readI v s),_,d ⟨_,rfl⟩,rfl⟩

theorem succS : Sim .succ := by
  filter_upwards [basic,readG,liftNg eraseG,
    rule [readH,liftN erase,liftN (push E),push U] (run .succ) (by
      rintro _ _ ⟨_,h,_,⟨n,a,b,e,rfl,d⟩,_,⟨k,c,t,i,rfl,rfl⟩,_,rfl,rfl⟩ v s rfl
      obtain ⟨rfl,rfl⟩ := numInj ((readD h).symm.trans e)
      obtain rfl := erased d
      obtain ⟨rfl,rfl⟩ := numInj i
      exact ⟨_,Part.mem_some _,rfl⟩),
    liftNg (a := push E) (by
      filter_upwards [basic] with m b x y h
      exact h.symm ▸ (b E x).1)] with m b g d p l v w s h
  have : w = [v.headI.succ] := Part.mem_some_iff.mp h
  subst w
  exact p _ _ ⟨_,g (readI v s),_,d ⟨_,_,_,rfl,rfl,erasedI _ _⟩,
    _,l ⟨_,_,_,rfl,rfl,rfl⟩,_,(b U _).1,rfl⟩

theorem consS {f g} (hf : Sim f) (hg : Sim g) : Sim (.cons f g) := by
  filter_upwards [dupG,hf,hg,readG,liftNg eraseG,liftSim (a := run g),
    rule [dup,run f,readH,liftN erase,liftN (run g)] (run (.cons f g)) (by
      rintro _ _ ⟨_,⟨w,t,e,rfl⟩,_,a,_,b,_,⟨n,i,j,h,rfl,d⟩,_,⟨k,c,u,l,rfl,z⟩,rfl⟩ v s rfl
      obtain ⟨r,o⟩ := packed v
      obtain ⟨rfl,rfl⟩ := packInj ((o s).symm.trans e)
      obtain ⟨p,hp,rfl⟩ := a v (fr v s) (o _).symm
      obtain ⟨rfl,rfl⟩ := numInj ((readD b).symm.trans h)
      have ej := erased d
      subst j
      obtain ⟨rfl,rfl⟩ := numInj l
      obtain ⟨q,hq,rfl⟩ := z v s rfl
      exact ⟨p.headI :: q,Part.mem_bind_iff.mpr ⟨_,hp,Part.mem_bind_iff.mpr
        ⟨_,hq,Part.mem_some _⟩⟩,rfl⟩)] with m d a b i j l p v w s h
  obtain ⟨x,hx,h⟩ := Part.mem_bind_iff.mp h
  obtain ⟨y,hy,h⟩ := Part.mem_bind_iff.mp h
  obtain rfl := Part.mem_some_iff.mp h
  obtain ⟨r,o⟩ := packed v
  exact p _ _ ⟨_,d ⟨r,s,o _,o _⟩,_,a v x _ hx,_,i (readI _ _),
    _,j ⟨_,_,_,rfl,rfl,erasedI _ _⟩,_,l _ _ _ (b v y s hy),rfl⟩

theorem caseS {f g} (hf : Sim f) (hg : Sim g) : Sim (.case f g) := by
  filter_upwards [basic,readG,hf,hg,
    rule [readH,pop Z,run f] (run (.case f g)) (by
      rintro _ _ ⟨_,h,t,e,_,a,rfl⟩ v s rfl
      have ⟨k,b⟩ := numInj (k := 0) ((readD h).symm.trans e)
      subst t
      simp only [Code.case_eval,k]; exact a v.tail s rfl),
    rule [readH,pop U,run g] (run (.case f g)) (by
      rintro _ _ ⟨_,h,t,e,_,a,rfl⟩ v s rfl
      have b : num v.headI (fr v.tail s) = U :: t := (readD h).symm.trans e
      cases k : v.headI with
      | zero => rw [k] at b; cases b
      | succ n =>
        rw [k] at b
        cases b
        simp only [Code.case_eval,k]; exact a (n :: v.tail) s rfl)] with m b r a c p q v w s h
  simp only [Code.case_eval] at h
  have e := r (readI v s)
  cases k : v.headI with
  | zero =>
    rw [k] at e h
    exact p _ _ ⟨_,e,_,(b Z _).2,_,a _ _ _ h,rfl⟩
  | succ n =>
    rw [k] at e h
    exact q _ _ ⟨_,e,_,(b U _).2,_,c (n :: v.tail) _ _ h,rfl⟩

theorem fixS {f} (hf : Sim f) : Sim (.fix f) := by
  filter_upwards [basic,readG,skipG,hf,
    rule [run f,readH,pop Z] (run (.fix f)) (by
      rintro _ _ ⟨_,a,_,h,t,e,rfl⟩ v s rfl
      obtain ⟨w,hw,rfl⟩ := a v s rfl
      have ⟨k,b⟩ := numInj (k := 0) ((readD h).symm.trans e)
      refine ⟨w.tail,?_,b.symm⟩
      rw [Code.fix_eval]
      exact PFun.mem_fix_iff.mpr (.inl ((Part.mem_map_iff _).mpr ⟨_,hw,by simp [k]⟩))),
    rule [run f,readH,pop U,skipN,run (.fix f)] (run (.fix f)) (by
      rintro _ _ ⟨_,a,_,h,t,e,_,⟨n,rfl⟩,_,d,rfl⟩ v s rfl
      obtain ⟨w,hw,rfl⟩ := a v s rfl
      have ⟨k,b⟩ := numInj (k := n+1) ((readD h).symm.trans e)
      obtain ⟨u,hu,rfl⟩ := d w.tail s b.symm
      refine ⟨u,?_,rfl⟩
      rw [Code.fix_eval] at hu ⊢
      exact PFun.mem_fix_iff.mpr (.inr ⟨_,(Part.mem_map_iff _).mpr ⟨_,hw,by simp [k]⟩,hu⟩))]
      with m b r d a p q v w s h
  rw [Code.fix_eval] at h
  refine PFun.fixInduction' (C := fun v => m (run (.fix f)) (fr v s) (fr w s)) h ?_ ?_
  · intro v hv
    obtain ⟨u,hu,e⟩ := (Part.mem_map_iff _).mp hv
    have i := r (readI u s)
    split at e
    · rename_i k
      rw [k] at i
      cases e
      exact p _ _ ⟨_,a v u s hu,_,i,_,(b Z _).2,rfl⟩
    · cases e
  · intro v t _ hv ih
    obtain ⟨u,hu,e⟩ := (Part.mem_map_iff _).mp hv
    have i := r (readI u s)
    split at e
    · cases e
    · rename_i k
      cases e
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero k
      rw [hn] at i
      exact q _ _ ⟨_,a v u s hu,_,i,_,(b U _).2,_,d ⟨n,rfl⟩,_,ih,rfl⟩

theorem sim (f : Code) : Sim f := by
  induction f with
  | zero' =>
    filter_upwards [basic,rule [push Z] (run .zero') (by
      rintro _ _ ⟨_,rfl,rfl⟩ v s rfl
      exact ⟨_,Part.mem_some _,rfl⟩)] with m b p v w s h
    obtain rfl := Part.mem_some_iff.mp h
    exact p _ _ ⟨_,(b Z _).1,rfl⟩
  | succ => exact succS
  | tail => exact tailS
  | cons _ _ a b => exact consS a b
  | case _ _ a b => exact caseS a b
  | fix _ a => exact fixS a
  | comp f g hf hg =>
    filter_upwards [hf,hg,rule [run g,run f] (run (.comp f g)) (by
      rintro _ _ ⟨_,a,_,b,rfl⟩ v s rfl
      obtain ⟨u,hu,rfl⟩ := a v s rfl
      obtain ⟨t,ht,rfl⟩ := b u s rfl
      exact ⟨_,Part.mem_bind_iff.mpr ⟨_,hu,ht⟩,rfl⟩)] with m a b p v w s h
    obtain ⟨u,hu,hw⟩ := Part.mem_bind_iff.mp h
    exact p _ _ ⟨_,b _ _ _ hu,_,a _ _ _ hw,rfl⟩

abbrev Ax := List Role × Role
def node (k i : ℕ) : Node := (k,0,i,false,0,0,1,0)
def nodes : Concept := [(0,0,0,false,0,0,0,0),(0,0,0,false,0,0,0,0),
  node 6 0,node 6 1,node 6 2]

def kb (l : List Ax) : KB := (nodes,l,[],[(1,2),(1,3),(1,4)],[],
  [((3,false),0,0)],[],[])
def ix : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def closed {D} (I : Interp D) (l : List Ax) :=
  ∀ c ∈ l, ∀ x y, evalChain I c.1 x y → evalRole I c.2 x y

theorem model {D} (I : Interp D) (l) : IsModel (kb l) I ↔ closed I l ∧
    (∀ a x, ∃ y, I.rI (ix a) x y) ∧ I.rI 3 (I.iI 0) (I.iI 0) := by
  have t : evalConcept I nodes 1 = Set.univ := by rw [evalConcept]; simp [nodes]
  have e (i : ℕ) (h : i < 3) : evalConcept I nodes (i+2) =
      {x | ∃ y, I.rI i x y} := by
    rw [evalConcept]
    unfold nodes node at t
    interval_cases i <;> simp [nodes,node,evalRole,t]
  have a := e 0 (by decide)
  have b := e 1 (by decide)
  have c := e 2 (by decide)
  norm_num at a b c
  simp only [IsModel,chains,disjointRoles,tbox,cass,rass,eqs,neqs,concepts,kb,closed]
  simp [t,a,b,c,evalRole,Set.subset_def,Option.forall,Bool.forall_bool,ix,and_assoc]

theorem wf (l) : WellFormed (kb l) := by simp [WellFormed,concepts,kb,nodes,node]

def query : List Atom := [.inr ((4,false),0,1)]
theorem holds {D} (I : Interp D) : QueryHolds I query ↔ ∃ x y, I.rI 4 x y := by
  simp [QueryHolds,query,evalRole]
  exact ⟨fun ⟨v,h⟩ => ⟨_,_,h⟩,fun ⟨x,y,h⟩ => ⟨fun i => if i = 0 then x else y,h⟩⟩

noncomputable section
open Classical
def tag (L : List R) (a : R) : Role := (L.idxOf a + 5,false)
def trans (L : List R) (r : Rule) : Ax := (r.1.map (tag L),tag L r.2)
def bridge (L : List R) (a : Option Bool) : List Ax :=
  [([(ix a,false)],tag L (push a)), ([(ix a,true)],tag L (pop a))]
def word (n : ℕ) (r : Role) : List Role :=
  (3,false) :: (0,false) :: (1,false) :: (List.replicate n (2,false) ++ [r])
def prog (L : List R) (l : List Rule) (f : Code) (n : ℕ) :=
  (word n (tag L (run f)),(4,false)) ::
  ([E,Z,U].flatMap (bridge L) ++ l.map (trans L))

theorem transfer {D} (I : Interp D) (L : List R) (u : S → D) (l : List R) (x y : S)
    (h : path (fun a s t => evalRole I (tag L a) (u s) (u t)) l x y) :
    evalChain I (l.map (tag L)) (u x) (u y) := by
  induction l generalizing x with
  | nil => exact congrArg u h
  | cons a l ih =>
    obtain ⟨z,e,h⟩ := h
    exact ⟨_,e,ih z h⟩

theorem ent (L : List R) (l : List Rule) (f : Code)
    (hl : ∀ m, base m → (∀ r ∈ l, ok id r → ok m r) →
      ∀ v w s, w ∈ f.eval v → m (run f) (fr v s) (fr w s))
    (n : ℕ) (h : (f.eval [n]).Dom) : Entails (kb (prog L l f n)) query := by
  intro D I hi
  obtain ⟨c,b,e⟩ := (model I _).mp hi
  choose p hp using b
  let u : S → D := List.foldr p (I.iI 0)
  let m : Mdl := fun a s t => evalRole I (tag L a) (u s) (u t)
  have bm : base m := by
    intro a x
    have j : a ∈ [E,Z,U] := by cases a with
      | none => simp [E]
      | some a => cases a <;> simp [Z,U]
    have g : ∀ r ∈ bridge L a, r ∈ prog L l f n :=
      fun r hr => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,j,hr⟩))
    exact ⟨c _ (g _ (List.mem_cons_self ..)) _ _ ⟨_,hp a (u x),rfl⟩,
      c _ (g _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ _ ⟨_,hp a (u x),rfl⟩⟩
  have hm : ∀ r ∈ l, ok id r → ok m r := by
    intro r hr _ x y hx
    exact c (trans L r) (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_,hr,rfl⟩))) _ _ (transfer I L u _ _ _ hx)
  obtain ⟨w,hw⟩ := Part.dom_iff_mem.mp h
  have z := hl m bm hm [n] w [] hw
  have go (k : ℕ) (s : S) (y : D) (hy : evalRole I (tag L (run f))
      (u ((List.replicate k U) ++ s)) y) :
      evalChain I (List.replicate k (2,false) ++ [tag L (run f)]) (u s) y := by
    induction k generalizing s with
    | zero => exact ⟨_,hy,rfl⟩
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append]
      rw [List.replicate_succ',List.append_assoc] at hy
      exact ⟨_,hp U (u s),ih (U::s) hy⟩
  have eq (k : ℕ) : List.replicate k U ++ [Z,E] = fr [k] [] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.cons_append,ih]; rfl
  apply (holds I).mpr
  refine ⟨I.iI 0,u (fr w []),c _ (List.mem_cons_self ..) _ _
    ⟨_,e,_,hp E _,_,hp Z _,go n [Z,E] _ ?_⟩⟩
  rw [eq]
  exact z

def std (L : List R) : Interp S where
  ne := inferInstance
  cI := fun _ => ∅
  iI := fun _ => []
  rI
    | 0 => push E
    | 1 => push Z
    | 2 => push U
    | 3 => fun x y => x = [] ∧ y = []
    | 4 => fun _ _ => False
    | k+5 => L[k]?.getD Eq

theorem tagged {L : List R} {a : R} (ha : a ∈ L) (x y) :
    evalRole (std L) (tag L a) x y ↔ a x y := by
  change L[L.idxOf a]?.getD Eq x y ↔ _
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ha), List.getElem_idxOf]
  rfl

theorem back {L l : List R} (h : ∀ a ∈ l, a ∈ L) (x y : S)
    (e : evalChain (std L) (l.map (tag L)) x y) : path id l x y := by
  induction l generalizing x with
  | nil => exact e
  | cons a l ih =>
    obtain ⟨z,g,b⟩ := e
    exact ⟨_,(tagged (h a (by simp)) _ _).mp g,ih (fun t ht => h t (by simp [ht])) z b⟩

def labels (l : List Rule) (f : Code) :=
  run f :: ([E,Z,U].flatMap (fun a => [push a,pop a]) ++
    l.flatMap (fun r => r.2 :: r.1))

theorem sound (l : List Rule) (f : Code) (hl : ∀ r ∈ l, ok id r)
    (n : ℕ) (h : Entails (kb (prog (labels l f) l f n)) query) :
    (f.eval [n]).Dom := by
  let L := labels l f
  by_contra hn
  suffices hi : IsModel (kb (prog L l f n)) (std L) by
    obtain ⟨x,y,e⟩ := (holds _).mp (h S (std L) hi)
    exact False.elim e
  apply (model _ _).mpr
  refine ⟨?_,?_,rfl,rfl⟩
  · intro r hr x y e
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨z,⟨_,ez⟩,_,rfl,_,rfl,g⟩ := e
      subst z
      have go (k : ℕ) (s : S)
          (b : evalChain (std L) (List.replicate k (2,false) ++ [tag L (run f)]) s y) :
          run f (List.replicate k U ++ s) y := by
        induction k generalizing s with
        | zero =>
          obtain ⟨_,d,rfl⟩ := b
          exact (tagged (L := L) (a := run f) (List.mem_cons_self ..) _ _).mp d
        | succ k ih =>
          rw [List.replicate_succ,List.cons_append] at b
          obtain ⟨_,rfl,b⟩ := b
          rw [List.replicate_succ',List.append_assoc]
          exact ih _ b
      have eq (k : ℕ) : List.replicate k U ++ [Z,E] = fr [k] [] := by
        induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ,List.cons_append,ih]; rfl
      obtain ⟨w,hw,_⟩ := go n [Z,E] g [n] [] (eq n)
      exact False.elim (hn (Part.dom_iff_mem.mpr ⟨_,hw⟩))
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hr
        have j (t) (ht : t ∈ [push a,pop a]) : t ∈ L :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,ha,ht⟩))
        simp only [bridge,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl
        · obtain ⟨_,g,rfl⟩ := e
          apply (tagged (j (push a) (by simp)) _ _).mpr
          cases a with
          | none => exact g
          | some a => cases a <;> exact g
        · obtain ⟨_,g,rfl⟩ := e
          apply (tagged (j (pop a) (by simp)) _ _).mpr
          cases a with
          | none => exact g
          | some a => cases a <;> exact g
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
        have j (a) (ha : a ∈ t.2 :: t.1) : a ∈ L :=
          List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,ht,ha⟩))
        exact (tagged (j _ (List.mem_cons_self ..)) _ _).mpr
          (hl t ht _ _ (back (l := t.1) (fun a ha => j a (by simp [ha])) x y e))
  · intro a x
    refine ⟨a::x,?_⟩
    cases a with
    | none => rfl
    | some a => cases a <;> rfl

open Computable Encodable

theorem inputC (L l f) : Computable fun n => (kb (prog L l f n),query) := by
  have rep : Computable fun n => List.replicate n ((2,false) : Role) := by
    refine (Computable.nat_rec (h := fun _ p => ((2,false) : Role) :: p.2)
      Computable.id (const ([] : List Role))
      (list_cons.comp (const _) (snd.comp snd)).to₂).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact congrArg (List.cons _) ih
  have w : Computable fun n => word n (tag L (run f)) :=
    list_cons.comp (const _) (list_cons.comp (const _) (list_cons.comp (const _)
      (list_append.comp rep (const _))))
  have g : Computable (prog L l f) := list_cons.comp (w.pair (const _)) (const _)
  exact ((const nodes).pair (g.pair (const _))).pair (const _)

theorem reduce (f : Code) : ∃ L l, ∀ n,
    Entails (kb (prog L l f n)) query ↔ (f.eval [n]).Dom := by
  obtain ⟨k,h⟩ := sim f
  let l := k.filter fun r => decide (ok id r)
  refine ⟨labels l f,l,fun n => ⟨sound l f ?_ n,ent _ l f ?_ n⟩⟩
  · intro r hr
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  · intro m b g
    exact h m b fun r hr e => g r (List.mem_filter.mpr ⟨hr,decide_eq_true e⟩) e

end
end OMA_Helpers

open OMA_Helpers Computable Encodable

theorem OMA.disproof : ¬ (type_of% @OMA.S_sroiq_cq_entailment.main) := by
  classical
  rintro ⟨d,hd,h⟩
  let dec := fun n => (decode (α := Nat.Partrec.Code) n).getD default
  have cd : Computable dec := Computable.decode.option_getD (const _)
  have cp : Partrec (fun n => (dec n).eval 0) :=
    Nat.Partrec.Code.eval_part.comp cd (const _)
  obtain ⟨f,hf⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr cp)
  obtain ⟨L,l,hl⟩ := reduce f
  apply ComputablePred.halting_problem 0
  refine ⟨inferInstance,(hd.comp ((inputC L l f).comp Computable.encode)).of_eq ?_⟩
  intro c
  have e := (h _ query (wf (prog L l f (encode c)))).trans (hl (encode c))
  have a := hf (⟨[encode c],rfl⟩ : List.Vector ℕ 1)
  change f.eval [encode c] = _ <$> (dec (encode c)).eval 0 at a
  rw [a] at e
  apply Bool.eq_iff_iff.mpr
  simpa [dec] using e

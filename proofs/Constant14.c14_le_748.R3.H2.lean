import OMAReductions.R_Constant14_c14_le_748_R3
import Mathlib.SetTheory.ZFC.Basic
/-! Orbit adequacy. Credit: @bigdegenenergy. -/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Constant14 Turing BusyBeaver
open scoped FFL.FirstOrder Matrix
noncomputable section
namespace Orb
abbrev Z := ZFSet.{0}
abbrev F := SetTheorySemisentence
abbrev T := ClosedSemiterm ℒₛₑₜ

def idx {d} : T d → Fin d
 | .bvar i => i
 | .fvar x => x.elim
 | .func x _ => x.elim
@[local simp] theorem ib {d} (i : Fin d) : idx (.bvar i : T d) = i := rfl
theorem bi {d} (t : T d) : Semiterm.bvar (idx t) = t := by
 cases t with
 | bvar => rfl
 | fvar x => exact x.elim
 | func x _ => exact x.elim

def atom {d k} (e : Fin d → Z) (r : Language.Set.Rel k) (v : Fin k → T d) : Prop :=
 match r with
 | .eq => e (idx (v 0)) = e (idx (v 1))
 | .mem => e (idx (v 0)) ∈ e (idx (v 1))
def E {d} (e : Fin d → Z) : F d → Prop
 | .verum => True
 | .falsum => False
 | .rel r v => atom e r v
 | .nrel r v => ¬atom e r v
 | .and p q => E e p ∧ E e q
 | .or p q => E e p ∨ E e q
 | .all p => ∀ x, E (Fin.cons x e) p
 | .exs p => ∃ x, E (Fin.cons x e) p
variable {d : ℕ} (e : Fin d → Z) (p q : F d)
@[local simp] theorem et : E e ⊤ ↔ True := Iff.rfl
@[local simp] theorem ea : E e (p ⋏ q) ↔ E e p ∧ E e q := Iff.rfl
@[local simp] theorem eo : E e (p ⋎ q) ↔ E e p ∨ E e q := Iff.rfl
@[local simp] theorem eu (a : F (d+1)) : E e (∀¹ a) ↔ ∀ x, E (Fin.cons x e) a := Iff.rfl
@[local simp] theorem ex (a : F (d+1)) : E e (∃¹ a) ↔ ∃ x, E (Fin.cons x e) a := Iff.rfl
@[local simp] theorem en : E e (∼p) ↔ ¬E e p := by
 classical
 change E e (Semiformula.neg p) ↔ _
 induction p with
 | verum | falsum | rel | nrel => simp [E, Semiformula.neg]
 | and p q hp hq | or p q hp hq => simp [E, Semiformula.neg, hp, hq] <;> tauto
 | all p hp | exs p hp => simp [E, Semiformula.neg, hp]
@[local simp] theorem ei : E e (p 🡒 q) ↔ (E e p → E e q) := by
 change E e ((∼p) ⋎ q) ↔ _
 simp [or_iff_not_imp_left]
@[local simp] theorem ef : E e (p 🡘 q) ↔ (E e p ↔ E e q) := by simp [LogicalConnective.iff, iff_def]

theorem ve (V : ∀ d, (Fin d → Z) → F d → Prop)
    (h : ∀ d e,
      (¬ V d e ⊥) ∧
      (∀ a, V d e (∼a) ↔ ¬ V d e a) ∧
      (∀ a b, V d e (a ⋎ b) ↔ V d e a ∨ V d e b) ∧
      (∀ a, V d e (∃¹ a) ↔ ∃ x, V (d+1) (Fin.cons x e) a) ∧
      (∀ i j, V d e (.rel Language.Set.Rel.eq ![.bvar i, .bvar j]) ↔ e i = e j) ∧
      (∀ i j, V d e (.rel Language.Set.Rel.mem ![.bvar i, .bvar j]) ↔ e i ∈ e j)) : V d e p ↔ E e p := by
 have nn : ∀ {d} (p : F d), ∼(∼p) = p := by
   intro d p
   change p.neg.neg = p
   induction p <;> simp_all only [Semiformula.neg]
 have ar {d k} (e : Fin d → Z) (r : Language.Set.Rel k) (v : Fin k → T d) : V d e (.rel r v) ↔ atom e r v := by
   cases r <;> have hv : v = ![.bvar (idx (v 0)), .bvar (idx (v 1))] := by funext i; fin_cases i <;> exact (bi _).symm
   · rw [hv]; exact (h _ e).2.2.2.2.1 _ _
   · rw [hv]; exact (h _ e).2.2.2.2.2 _ _
 induction p with
 | falsum => exact iff_false_intro (h _ e).1
 | verum => exact ((h _ e).2.1 ⊥).trans (iff_true_intro (h _ e).1)
 | rel r v => exact ar e r v
 | nrel r v => exact ((h _ e).2.1 (.rel r v)).trans (not_congr (ar e r v))
 | or p q hp hq => exact ((h _ e).2.2.1 p q).trans (or_congr (hp e) (hq e))
 | and p q hp hq =>
   have he : ∼((∼p) ⋎ (∼q)) = p.and q := by
     change (∼(∼p)).and (∼(∼q)) = _
     rw [nn, nn]
   rw [← he]
   simp only [(h _ e).2.1, (h _ e).2.2.1, hp, hq, en, eo]
 | exs p hp => exact ((h _ e).2.2.2.1 p).trans (exists_congr fun x => hp _)
 | all p hp =>
   have he : ∼(∃¹ (∼p)) = p.all := by
     change (∼(∼p)).all = _
     rw [nn]
   rw [← he, (h _ e).2.1, (h _ e).2.2.2.1]
   simp only [en, ex, (h _ _).2.1, hp]
@[local simp] theorem er {d m} (w : Rew ℒₛₑₜ Empty d Empty m) (e : Fin m → Z) (p : F d) :
 E e (w ▹ p) ↔ E (fun i => e (idx (w (.bvar i)))) p := by
 change E e (Semiformula.rewAux w p) ↔ _
 have qe {d m : ℕ} (w : Rew ℒₛₑₜ Empty d Empty m) (e : Fin m → Z) (x : Z) : (fun i => @Fin.cons _ (fun _ => Z) x e (idx (w.q (.bvar i)))) = (Fin.cons x (fun i => e (idx (w (.bvar i)))) : Fin (d+1) → Z) := by
   funext i
   cases i using Fin.cases with
   | zero => rfl
   | succ j =>
     change @Fin.cons _ (fun _ => Z) x e (idx (Rew.bShift (w (.bvar j)))) = e (idx (w (.bvar j)))
     rw [← bi (w (.bvar j))]
     rfl
 induction p generalizing m with
 | verum | falsum => rfl
 | rel r v | nrel r v =>
   cases r <;> simp only [E, Semiformula.rewAux, atom, Function.comp_apply] <;> rw [bi (v 0), bi (v 1)]
 | and p q hp hq | or p q hp hq => simp [E, Semiformula.rewAux, hp, hq]
 | all p hp | exs p hp => simp only [E, Semiformula.rewAux, hp, qe]
@[local simp] theorem isu {d m} (v : Fin d → T m) (i : Fin d) : idx (Rew.subst v (.bvar i)) = idx (v i) := rfl
variable (t u : T d)
@[local simp] theorem ee : E e (Semiformula.Operator.Eq.eq.operator ![t,u]) ↔ e (idx t) = e (idx u) := Iff.rfl
@[local simp] theorem em : E e (Semiformula.Operator.Mem.mem.operator ![t,u]) ↔ e (idx t) ∈ e (idx u) := Iff.rfl
@[local simp] theorem eb (p : F (d+1)) : E e (Semiformula.ballMem t p) ↔ ∀ x ∈ e (idx t), E (Fin.cons x e) p := by
 rw [← bi t]; simp [Semiformula.ballMem, ball]; exact Iff.rfl
@[local simp] theorem ebx (p : F (d+1)) : E e (Semiformula.bexsMem t p) ↔ ∃ x ∈ e (idx t), E (Fin.cons x e) p := by
 rw [← bi t]; rfl
theorem ec {f : Fin d → Z} {p : F d} (h : e = f) : E e p ↔ E f p := h ▸ Iff.rfl
@[local simp] theorem eunique (p : F (d+1)) : E e (∃¹! p) ↔ ∃! x, E (Fin.cons x e) p := by
 simp only [Semiformula.existsUnique, ExistsUnique, ex, ea, eu, ei, er, isu, ee, ib]
 apply exists_congr; intro x
 refine and_congr (ec _ ?_) (forall_congr' fun y => imp_congr (ec _ ?_) Iff.rfl) <;> funext i <;> exact Fin.cases rfl (fun j => rfl) i
@[local simp] theorem n2 (p : F 2) (a b : F (d+1)) : E e (p.nestFormulae ![a,b]) ↔ ∀ y x, E (Fin.cons x e) a → E (Fin.cons y e) b → E ![x,y] p := by
 simp only [Semiformula.nestFormulae, allItr, Matrix.conj, eu, ei, ea, et, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, and_true, er, isu, ib, and_imp]
 apply forall_congr'; intro y
 apply forall_congr'; intro x
 refine imp_congr ?_ (imp_congr ?_ ?_) <;> apply ec <;> funext i
 · exact Fin.cases rfl (fun j => rfl) i
 · exact Fin.cases rfl (fun j => rfl) i
 · fin_cases i <;> rfl
@[local simp] theorem n3 (p : F 3) (a b c : F (d+1)) : E e (p.nestFormulae ![a,b,c]) ↔ ∀ z y x, E (Fin.cons x e) a → E (Fin.cons y e) b → E (Fin.cons z e) c → E ![x,y,z] p := by
 simp only [Semiformula.nestFormulae, allItr, Matrix.conj, eu, ei, ea, et, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, and_true, er, isu, ib, and_imp]
 refine forall_congr' fun z => forall_congr' fun y => forall_congr' fun x => ?_
 refine imp_congr ?_ (imp_congr ?_ (imp_congr ?_ ?_)) <;> apply ec <;> funext i
 · exact Fin.cases rfl (fun j => rfl) i
 · exact Fin.cases rfl (fun j => rfl) i
 · exact Fin.cases rfl (fun j => rfl) i
 · fin_cases i <;> rfl
variable (g : Fin (d+1) → Z)
@[local simp] theorem f0 (p : F 1) : E g (p.nestFormulaeFunc ![]) ↔ E ![g 0] p := by
 simp only [Semiformula.nestFormulaeFunc, allItr, Matrix.conj, ei, et, true_implies, er, isu]
 apply ec; funext i; fin_cases i; rfl
@[local simp] theorem f1 (p : F 2) (a : F (d+1)) : E g (p.nestFormulaeFunc ![a]) ↔ ∀ x, E (Fin.cons x (Fin.tail g)) a → E ![g 0,x] p := by
 simp only [Semiformula.nestFormulaeFunc, allItr, Matrix.conj, eu, ei, ea, et, Matrix.cons_val_zero, and_true, er, isu, ib]
 apply forall_congr'; intro x
 refine imp_congr ?_ ?_ <;> apply ec <;> funext i
 · exact Fin.cases rfl (fun j => rfl) i
 · fin_cases i <;> rfl
@[local simp] theorem f2 (p : F 3) (a b : F (d+1)) : E g (p.nestFormulaeFunc ![a,b]) ↔ ∀ y x, E (Fin.cons x (Fin.tail g)) a → E (Fin.cons y (Fin.tail g)) b → E ![g 0,x,y] p := by
 simp only [Semiformula.nestFormulaeFunc, allItr, Matrix.conj, eu, ei, ea, et, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, and_true, er, isu, ib, and_imp]
 apply forall_congr'; intro y
 apply forall_congr'; intro x
 refine imp_congr ?_ (imp_congr ?_ ?_) <;> apply ec <;> funext i
 · exact Fin.cases rfl (fun j => rfl) i
 · exact Fin.cases rfl (fun j => rfl) i
 · fin_cases i <;> rfl
@[local simp] theorem env1 (a : T d) : (fun i : Fin 1 => e (idx (![a] i))) = ![e (idx a)] := by funext i; fin_cases i; rfl
@[local simp] theorem env2 (a b : T d) : (fun i : Fin 2 => e (idx (![a,b] i))) = ![e (idx a), e (idx b)] := by funext i; fin_cases i <;> rfl
@[local simp] theorem env3 (a b c : T d) : (fun i : Fin 3 => e (idx (![a,b,c] i))) = ![e (idx a), e (idx b), e (idx c)] := by funext i; fin_cases i <;> rfl
@[local simp] theorem tc (x : Z) : @Fin.tail d (fun _ => Z) (Fin.cons x e) = e := by funext i; simp [Fin.tail]
@[local simp] theorem tv (x : Z) : @Fin.tail d (fun _ => Z) (x :> e) = e := by funext i; simp [Fin.tail]
@[local simp] theorem c2 (x : Z) (f : Fin (d+2) → Z) : @Fin.cons _ (fun _ => Z) x f 2 = f 1 := by
 rw [show (2 : Fin (d+2+1)) = (1 : Fin (d+2)).succ by apply Fin.ext; simp, Fin.cons_succ]
@[local simp] theorem c3 (x : Z) (f : Fin (d+3) → Z) : @Fin.cons _ (fun _ => Z) x f 3 = f 2 := by
 rw [show (3 : Fin (d+3+1)) = (2 : Fin (d+3)).succ by apply Fin.ext; change 3 % (d+3+1) = 2 % (d+3) + 1; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)], Fin.cons_succ]
@[local simp] theorem c4 (x : Z) (f : Fin (d+4) → Z) : @Fin.cons _ (fun _ => Z) x f 4 = f 3 := by
 rw [show (4 : Fin (d+4+1)) = (3 : Fin (d+4)).succ by apply Fin.ext; change 4 % (d+4+1) = 3 % (d+4) + 1; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)], Fin.cons_succ]
@[local simp] theorem c5 (x : Z) (f : Fin (d+5) → Z) : @Fin.cons _ (fun _ => Z) x f 5 = f 4 := by
 rw [show (5 : Fin (d+5+1)) = (4 : Fin (d+5)).succ by apply Fin.ext; change 5 % (d+5+1) = 4 % (d+5) + 1; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)], Fin.cons_succ]
open ZFSet
@[local simp] theorem empty (e : Fin 1 → Z) : E e isEmpty ↔ e 0 = ∅ := by simp [isEmpty, ZFSet.eq_empty (e 0)]
@[local simp] theorem es (e : Fin 2 → Z) : E e isSucc ↔ e 0 = insert (e 1) (e 1) := by simp [isSucc, ZFSet.ext_iff, ZFSet.mem_insert_iff]
def N : ℕ → Z
 | 0 => ∅
 | n+1 => insert (N n) (N n)
@[local simp] theorem num (e : Fin 1 → Z) (n : ℕ) : E e (numeral n) ↔ e 0 = N n := by
 induction n generalizing e with
 | zero => exact empty e
 | succ n ih => simp [numeral, ih, succ.dfn, N]
@[local simp] theorem ed (e : Fin 3 → Z) : E e doubleton.dfn ↔ e 0 = {e 1,e 2} := by simp [doubleton.dfn, ZFSet.ext_iff, mem_pair]
@[local simp] theorem esi (e : Fin 2 → Z) : E e singleton.dfn ↔ e 0 = {e 1} := by simp [singleton.dfn]
@[local simp] theorem ep (e : Fin 3 → Z) : E e kpair.dfn ↔ e 0 = pair (e 1) (e 2) := by simp [kpair.dfn, pair]
theorem extZ (x y : Z) : (∀ z : Z, z ∈ x ↔ z ∈ y) ↔ x = y := ZFSet.ext_iff.symm
@[local simp] theorem esu (e : Fin 2 → Z) : E e sUnion.dfn ↔ e 0 = ⋃₀ (e 1) := by simp [sUnion.dfn, ← ZFSet.mem_sUnion, extZ]
@[local simp] theorem epr (e : Fin 3 → Z) : E e prod.dfn ↔ e 0 = prod (e 1) (e 2) := by simp [prod.dfn, ← mem_prod, extZ]
@[local simp] theorem efn (e : Fin 3 → Z) : E e function.dfn ↔ e 0 = funs (e 2) (e 1) := by
 rw [ZFSet.ext_iff]; simp [function.dfn, isSubsetOf, IsFunc, subset_def]
theorem mn (x : Z) (n : ℕ) : x ∈ N n ↔ ∃ k < n, x = N k := by
 induction n with
 | zero => simp [N]
 | succ n ih =>
   simp only [N, mem_insert_iff, ih]
   constructor
   · rintro (h|⟨k,h,r⟩)
     · exact ⟨n,by omega,h⟩
     · exact ⟨k,by omega,r⟩
   · rintro ⟨k,h,rfl⟩
     by_cases hk : k = n
     · exact .inl (congrArg N hk)
     · exact .inr ⟨k,by omega,rfl⟩
@[local simp] theorem ni (a b : ℕ) : N a = N b ↔ a = b := by
 refine ⟨fun h => ?_, congrArg N⟩
 rcases lt_trichotomy a b with l|l|l
 · have m := (mn (N a) b).mpr ⟨a,l,rfl⟩
   rw [h] at m; exact (mem_irrefl _ m).elim
 · exact l
 · have m := (mn (N b) a).mpr ⟨b,l,rfl⟩
   rw [h] at m; exact (mem_irrefl _ m).elim
def W := ZFSet.range N
@[local simp] theorem ew (e : Fin 1 → Z) : E e isω ↔ e 0 = W := by
 rw [ZFSet.ext_iff]
 simp [isω, IsInductive.dfn, succ.dfn, W]
 apply forall_congr'; intro x
 apply iff_congr Iff.rfl
 constructor
 · intro h
   apply mem_range.mp
   apply h (ZFSet.range N) (mem_range_self (f := N) 0)
   intro y hy
   obtain ⟨k,rfl⟩ := mem_range.mp hy
   exact mem_range_self (f := N) (k+1)
 · rintro ⟨k,rfl⟩ I h0 hs
   induction k with
   | zero => exact h0
   | succ k ih => exact hs _ ih

def R (f : Z) := ZFSet.sep (fun y => ∃ x, pair x y ∈ f) (⋃₀ ⋃₀ f)
theorem mr (y f : Z) : y ∈ R f ↔ ∃ x, pair x y ∈ f := by
 rw [R, mem_sep]
 refine ⟨And.right, fun h => ⟨?_,h⟩⟩
 obtain ⟨x,h⟩ := h
 exact mem_sUnion_of_mem (show y ∈ ({x,y} : Z) by simp) (mem_sUnion_of_mem (show ({x,y} : Z) ∈ pair x y by simp [pair]) h)
@[local simp] theorem era (e : Fin 2 → Z) : E e range.dfn ↔ e 0 = R (e 1) := by
 rw [ZFSet.ext_iff]; simp [range.dfn,mr]
def val (f x : Z) := ZFSet.sep (fun z => ∃ y, z ∈ y ∧ pair x y ∈ f) (⋃₀ R f)
@[local simp] theorem ev (e : Fin 3 → Z) : E e value.dfn ↔ e 0 = val (e 1) (e 2) := by
 rw [ZFSet.ext_iff]; simp [value.dfn,val]
theorem get {x y f : Z} (h : ∀ z, pair x z ∈ f ↔ z = y) : val f x = y := by
 apply ZFSet.ext; intro z
 rw [val,mem_sep]
 simp only [h, exists_eq_right, and_iff_right_iff_imp]
 exact fun hz => mem_sUnion_of_mem hz ((mr y f).mpr ⟨x,(h y).mpr rfl⟩)
theorem fv {f X Y x : Z} (h : f ∈ funs X Y) (hx : x ∈ X) : ∀ y, pair x y ∈ f ↔ y = val f x := by
 obtain ⟨y,hy,u⟩ := (mem_funs.mp h).2 x hx
 have a : ∀ z, pair x z ∈ f ↔ z = y := fun z => ⟨u z, fun e => e.symm ▸ hy⟩
 rw [get a]; exact a

theorem interP (i a b : Z) : E ![i,pair a b] sInter.dfn ↔ i = {a} := by
 rw [ZFSet.ext_iff]; simp [sInter.dfn,isNonempty,pair, or_imp, forall_and]
 <;> grind
@[local simp] theorem p1 (i a b : Z) : E ![i,pair a b] kpair.π₁.dfn ↔ i = a := by
 simp [kpair.π₁.dfn,interP]
theorem up (a b : Z) : ⋃₀ pair a b = {a,b} := by
 apply ZFSet.ext; intro z; simp [pair]
@[local simp] theorem p2 (i a b : Z) : E ![i,pair a b] kpair.π₂.dfn ↔ i = b := by
 have A (s : Z) : (∀ z : Z, z ∈ s ↔ z ∈ ({a,b} : Z) ∧ (z ∈ ({a} : Z) → ({a,b} : Z) = {a})) ↔ s = {b} := by
   rw [ZFSet.ext_iff (x := s)]
   have B : ({a,b} : Z) = {a} ↔ b = a := by
     constructor
     · intro h; have : b ∈ ({a,b} : Z) := by simp
       rwa [h,mem_singleton] at this
     · rintro rfl; simp
   simp only [B,mem_pair,mem_singleton]; grind
 simp only [kpair.π₂.dfn, eu, ei, er, isu, env2, ib, Fin.cons_zero, Fin.cons_one, c2,c3,c4,c5, Matrix.cons_val_zero, Matrix.cons_val_one, esu, interP, ef, em, ea, ee, up, forall_eq, A]
 <;> simp [A]

def I := prod (N 2) W
def B := funs I (N 2)
def C (n : ℕ) := prod (N n) (prod I B)
def J : ℤ → Z
 | .ofNat k => pair (N 0) (N k)
 | .negSucc k => pair (N 1) (N k)
@[local simp] theorem ji (i j : ℤ) : J i = J j ↔ i = j := by cases i <;> cases j <;> simp [J]
theorem decI {x : Z} (h : x ∈ I) : ∃ i, x = J i := by
 obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp h
 obtain ⟨k,hk,rfl⟩ := (mn _ _).mp ha
 obtain ⟨l,rfl⟩ := mem_range.mp hb
 interval_cases k
 · exact ⟨.ofNat l,rfl⟩
 · exact ⟨.negSucc l,rfl⟩
@[local simp] theorem jm (i : ℤ) : J i ∈ I := by
 cases i <;> rw [J,I,pair_mem_prod] <;> exact ⟨(mn _ _).mpr ⟨_,by decide,rfl⟩,mem_range_self _⟩
@[local simp] theorem eint (e : Fin 1 → Z) : E e integers ↔ e 0 = I := by simp [integers,I]
@[local simp] theorem ez (e : Fin 1 → Z) : E e integerZero ↔ e 0 = J 0 := by simp [integerZero]; rfl
@[local simp] theorem cfg (e : Fin 1 → Z) (n : ℕ) : E e (configSet n) ↔ e 0 = C n := by simp [configSet,C,B]
@[local simp] theorem js (x : Z) (i : ℤ) : E ![x,J i] integerSucc.dfn ↔ x = J (i+1) := by
 have a := jm i
 cases i with
 | ofNat k =>
   change _ ↔ x = pair (N 0) (insert (N k) (N k))
   simp [integerSucc.dfn, succ.dfn, J] at a ⊢
   <;> simp [a]
 | negSucc k =>
   have h (y : Z) : y ∈ W ↔ ∃ l, N l = y := mem_range
   have r (l : ℕ) : insert (N l) (N l) = N (l+1) := rfl
   cases k <;> simp [integerSucc.dfn, succ.dfn, J] at a ⊢ <;> simp [a,h,r] <;> rfl
@[local simp] theorem jp (j i : ℤ) : E ![J j,J i] integerPred.dfn ↔ j = i-1 := by
 simp [integerPred.dfn]; omega

@[local simp] theorem ins (e : Fin 3 → Z) : E e insert.dfn ↔ e 0 = insert (e 1) (e 2) := by
 have h (x y : Z) : ({x} : Z) ∪ y = insert x y := by apply ZFSet.ext; intro z; simp
 simp [insert.dfn,union.dfn,h]
theorem fs (l : List (F 1)) (hl : ∀ p ∈ l, ∃ a : Z, ∀ e : Fin 1 → Z, E e p ↔ e 0 = a) :
 ∃ f : Z, (∀ e : Fin 1 → Z, E e (finiteSet l) ↔ e 0 = f) ∧ (∀ z : Z, z ∈ f ↔ ∃ p ∈ l, E ![z] p) := by
 induction l with
 | nil => exact ⟨∅,fun e => empty e,by simp⟩
 | cons p l ih =>
   obtain ⟨a,ha⟩ := hl p (by simp)
   obtain ⟨f,hf,m⟩ := ih (fun q h => hl q (by simp [h]))
   exact ⟨insert a f,by simp [finiteSet,hf,ha],by simp [m,ha]⟩
variable {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
abbrev D := ℕ × ℕ × ℕ
def out (q : ℕ) (s : Fin 2) : D := if h : q < n then transitionCode M ⟨q,h⟩ s else (n,s.val,1)
def tr (t : D) := pair (N t.1) (pair (N t.2.1) (N t.2.2))
@[local simp] theorem entry (e : Fin 1 → Z) (a b c d r : ℕ) : E e (transitionEntry a b c d r) ↔ e 0 = pair (pair (N a) (N b)) (tr (c,d,r)) := by
 simp [transitionEntry,setTriple,setPair,tr]
theorem table : ∃ f : Z, (∀ e : Fin 1 → Z, E e (instructionTable M) ↔ e 0 = f) ∧
 ∀ q ≤ n, ∀ s : Fin 2, val f (pair (N q) (N s.val)) = tr (out M q s) := by
 have aux (p : F 1) (hp : p ∈ transitionEntries M) : ∃ a : Z, ∀ e : Fin 1 → Z, E e p ↔ e 0 = a := by
   simp only [transitionEntries,List.mem_append,List.mem_flatten,List.mem_ofFn] at hp
   rcases hp with (⟨l,⟨a,rfl⟩,hs⟩|⟨s,rfl⟩)
   · rw [List.mem_ofFn] at hs
     obtain ⟨s,rfl⟩ := hs
     exact ⟨_,fun e => entry e _ _ _ _ _⟩
   · exact ⟨_,fun e => entry e _ _ _ _ _⟩
 obtain ⟨f,hf,m⟩ := fs _ aux
 refine ⟨f,hf,?_⟩
 intro q hq s
 apply get; intro z
 rw [m]
 simp only [transitionEntries,List.mem_append,List.mem_flatten,List.mem_ofFn]
 constructor
 · rintro ⟨p,(⟨l,⟨a,rfl⟩,hb⟩|⟨b,rfl⟩),h⟩
   · rw [List.mem_ofFn] at hb
     obtain ⟨b,rfl⟩ := hb
     simp only [entry,Matrix.cons_val_zero,pair_inj,ni] at h
     obtain ⟨⟨eq,hs⟩,hz⟩ := h
     subst q
     have es : s = b := Fin.ext hs
     subst s
     rw [out,dif_pos a.isLt] <;> exact hz
   · simp only [entry,Matrix.cons_val_zero,pair_inj,ni] at h
     obtain ⟨⟨eq,hs⟩,hz⟩ := h
     subst q
     have es : s = b := Fin.ext hs
     subst s
     rw [out,dif_neg (lt_irrefl _)] <;> exact hz
 · rintro rfl
   by_cases h : q < n
   · refine ⟨_,.inl ⟨_,⟨⟨q,h⟩,rfl⟩,List.mem_ofFn.mpr ⟨s,rfl⟩⟩,?_⟩
     rw [entry,out,dif_pos h]; rfl
   · have eq : q = n := by omega
     subst q
     refine ⟨_,.inr ⟨s,rfl⟩,?_⟩
     rw [entry,out,dif_neg h]; rfl

theorem bounds (q : ℕ) (s : Fin 2) : (out M q s).1 ≤ n ∧ (out M q s).2.1 < 2 ∧ (out M q s).2.2 ≤ 2 := by
 simp only [out,transitionCode]; split
 · split
   · rename_i a b h
     cases a <;> cases hd : b.dir <;> simp [stateCode,directionCode] <;> omega
   · simp [directionCode]; omega
 · simp; omega
abbrev Tape := ℤ → Fin 2
def tape (t : Tape) := ZFSet.range fun i => pair (J i) (N (t i).val)
theorem mt (t : Tape) (i : ℤ) (y : Z) : pair (J i) y ∈ tape t ↔ y = N (t i).val := by
 simp [tape,pair_inj,eq_comm]
@[local simp] theorem vt (t : Tape) (i : ℤ) : val (tape t) (J i) = N (t i).val := get (mt t i)
@[local simp] theorem bt (t : Tape) : tape t ∈ B := by
 apply mem_funs.mpr
 constructor
 · intro z hz
   obtain ⟨i,rfl⟩ := mem_range.mp hz
   exact pair_mem_prod.mpr ⟨jm i,(mn _ _).mpr ⟨_,(t i).isLt,rfl⟩⟩
 · intro x hx
   obtain ⟨i,rfl⟩ := decI hx
   simp [mt,ExistsUnique]
theorem tapeEq {f : Z} (hf : f ∈ B) (t : Tape) (h : ∀ i, val f (J i) = N (t i).val) : f = tape t := by
 apply ZFSet.ext; intro z
 constructor
 · intro hz
   obtain ⟨x,hx,y,_,rfl⟩ := mem_prod.mp ((mem_funs.mp hf).1 hz)
   obtain ⟨i,rfl⟩ := decI hx
   exact (mt _ _ _).mpr (((fv hf (jm i) _).mp hz).trans (h i))
 · intro hz
   obtain ⟨i,rfl⟩ := mem_range.mp hz
   exact (fv hf (jm i) _).mpr (h i).symm
abbrev K := ℕ × ℤ × Tape
def enc (c : K) := pair (N c.1) (pair (J c.2.1) (tape c.2.2))
@[local simp] theorem cm (q : ℕ) (i : ℤ) (t : Tape) (hq : q ≤ n) : pair (N q) (pair (J i) (tape t)) ∈ C (n+1) := by
 exact pair_mem_prod.mpr ⟨(mn _ _).mpr ⟨q,by omega,rfl⟩,pair_mem_prod.mpr ⟨jm i,bt t⟩⟩
theorem dc {z : Z} (hz : z ∈ C (n+1)) : ∃ c : K, c.1 ≤ n ∧ z = enc c := by
 obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hz
 obtain ⟨q,hq,rfl⟩ := (mn _ _).mp ha
 obtain ⟨x,hx,f,hf,rfl⟩ := mem_prod.mp hb
 obtain ⟨i,rfl⟩ := decI hx
 have v (j : ℤ) : ∃ s : Fin 2, val f (J j) = N s.val := by
   have m := (fv hf (jm j) _).mpr rfl
   obtain ⟨k,hk,r⟩ := (mn _ _).mp (pair_mem_prod.mp ((mem_funs.mp hf).1 m)).2
   exact ⟨⟨k,hk⟩,r⟩
 choose t ht using v
 exact ⟨(q,i,t),Nat.le_of_lt_succ hq,by rw [tapeEq hf t ht]; rfl⟩
theorem inj : Function.Injective enc := by
 rintro ⟨q,i,t⟩ ⟨r,j,u⟩ h
 simp [enc,pair_inj] at h
 obtain ⟨rfl,rfl,h⟩ := h
 have a : t = u := by
   funext k; apply Fin.ext
   simpa using congrArg (fun f => val f (J k)) h
 rw [a]

def tick (c : K) : K :=
 let t := out M c.1 (c.2.2 c.2.1)
 (t.1,c.2.1 + (t.2.2 : ℤ) - 1,Function.update c.2.2 c.2.1 (Fin.ofNat 2 t.2.1))
theorem tickBound (c : K) : (tick M c).1 ≤ n := (bounds M _ _).1
set_option maxHeartbeats 3000000 in
theorem next (q r : ℕ) (i j : ℤ) (t u : Tape) (hq : q ≤ n) (hr : r ≤ n) :
 E ![enc (r,j,u),enc (q,i,t)] (nextConfig (n+1) (instructionTable M)) ↔ (r,j,u) = tick M (q,i,t) := by
 obtain ⟨f,hf,hv⟩ := table M
 have a := cm q i t hq
 have b := cm r j u hr
 have m (x : Z) (P : Z → Prop) : (∀ y ∈ I, P y) ↔ ∀ k, P (J k) := by
   constructor
   · exact fun h k => h _ (jm k)
   · intro h y hy; obtain ⟨k,rfl⟩ := decI hy; exact h k
 simp [nextConfig,enc,hf,hv q hq,a,b,tr,tick,m ∅]
 intro _
 obtain ⟨_,hw,hd⟩ := bounds M q (t i)
 apply and_congr
 · omega
 · have val_eq : (Fin.ofNat 2 (out M q (t i)).2.1).val = (out M q (t i)).2.1 := Nat.mod_eq_of_lt hw
   constructor
   · rintro ⟨e,g⟩
     funext k
     by_cases h : k = i
     · subst k; rw [Function.update_self]; exact Fin.ext (e.trans val_eq.symm)
     · rw [Function.update_of_ne h]; exact Fin.ext (g k h)
   · rintro rfl
     exact ⟨by rw [Function.update_self]; exact val_eq,fun k h => by rw [Function.update_of_ne h]⟩

def G := ZFSet.sep (fun z => ∃ x ∈ C (n+1), ∃ y ∈ C (n+1), z = pair x y ∧ E ![y,x] (nextConfig (n+1) (instructionTable M))) (prod (C (n+1)) (C (n+1)))
theorem mg (z : Z) : z ∈ G M ↔ ∃ x ∈ C (n+1), ∃ y ∈ C (n+1), z = pair x y ∧ E ![y,x] (nextConfig (n+1) (instructionTable M)) := by
 rw [G,mem_sep]
 refine ⟨And.right,fun h => ⟨?_,h⟩⟩
 obtain ⟨x,hx,y,hy,rfl,_⟩ := h
 exact pair_mem_prod.mpr ⟨hx,hy⟩
@[local simp] theorem eg (e : Fin 1 → Z) : E e (nextStep (n+1) (instructionTable M)) ↔ e 0 = G M := by
 rw [ZFSet.ext_iff]; simp [nextStep,mg]
theorem graph (c : K) (hc : c.1 ≤ n) (y : Z) : pair (enc c) y ∈ G M ↔ y = enc (tick M c) := by
 rw [mg]
 constructor
 · rintro ⟨x,hx,z,hz,e,h⟩
   obtain ⟨rfl,rfl⟩ := pair_inj.mp e
   obtain ⟨⟨r,j,u⟩,hr,rfl⟩ := dc hz
   obtain ⟨q,i,t⟩ := c
   exact congrArg enc ((next M q r i j t u hc hr).mp h)
 · rintro rfl
   obtain ⟨q,i,t⟩ := c
   have h := tickBound M (q,i,t)
   exact ⟨_,cm q i t hc,_,cm _ _ _ h,rfl,(next M _ _ _ _ _ _ hc h).mpr rfl⟩
theorem gf : G M ∈ funs (C (n+1)) (C (n+1)) := by
 apply mem_funs.mpr
 refine ⟨fun _ h => (mem_sep.mp h).1,?_⟩
 intro x hx
 obtain ⟨c,hc,rfl⟩ := dc hx
 exact ⟨_,(graph M c hc _).mpr rfl,fun y => (graph M c hc y).mp⟩

def start : K := (0,0,fun _ => 0)
@[local simp] theorem blank (e : Fin 1 → Z) : E e emptyTape ↔ e 0 = tape (fun _ => 0) := by
 simp [emptyTape,-mem_funs]
 constructor
 · rintro ⟨h,r⟩; exact tapeEq h _ (fun i => r _ (jm i))
 · intro h; rw [h]
   refine ⟨bt _,?_⟩
   intro x hx; obtain ⟨i,rfl⟩ := decI hx; simp
@[local simp] theorem initial (e : Fin 1 → Z) : E e initialConfig ↔ e 0 = enc start := by
 simp [initialConfig,enc,start]

def O := ZFSet.range fun k : ℕ => enc ((tick M)^[k] start)
theorem orbitSpec (x : Z) : x ∈ O M ↔ ∀ A : Z, enc start ∈ A → (∀ y ∈ A, val (G M) y ∈ A) → x ∈ A := by
 have v (k : ℕ) : val (G M) (enc ((tick M)^[k] start)) = enc ((tick M)^[k+1] start) := by
   rw [Function.iterate_succ_apply']
   apply get
   apply graph
   cases k with
   | zero => exact Nat.zero_le _
   | succ k => rw [Function.iterate_succ_apply']; exact tickBound _ _
 constructor
 · intro h A a s
   obtain ⟨k,rfl⟩ := mem_range.mp h
   clear h
   induction k with
   | zero => exact a
   | succ k ih => rw [← v]; exact s _ ih
 · intro h
   apply h (O M) (mem_range_self (f := fun k : ℕ => enc ((tick M)^[k] start)) 0)
   intro y hy
   obtain ⟨k,rfl⟩ := mem_range.mp hy
   rw [v]; exact mem_range_self _
@[local simp] theorem nestOne {d : ℕ} (e : Fin d → Z) (p : F 1) (a : F (d+1)) : E e (p.nestFormulae ![a]) ↔ ∀ x, E (Fin.cons x e) a → E ![x] p := by
 simp only [Semiformula.nestFormulae, allItr, Matrix.conj, eu, ei, ea, et, Matrix.cons_val_zero, and_true, er, isu, ib]
 apply forall_congr'; intro x
 refine imp_congr ?_ ?_ <;> apply ec <;> funext i
 · exact Fin.cases rfl (fun j => rfl) i
 · fin_cases i <;> rfl
@[local simp] theorem orbitE (x : Z) : E ![x,G M,enc start] orbit ↔ x = O M := by
 have h : ∃ a b : Z, G M ∈ funs a b := ⟨_,_,gf M⟩
 rw [ZFSet.ext_iff]
 simp [orbit,IsFunction.dfn,orbitSpec,and_imp,-mem_funs] <;> intro _ <;> exact ⟨_,_,gf M⟩

theorem finish (h : E Fin.elim0 (halts M)) : ∃ k : ℕ, ((tick M)^[k] start).1 = n := by
 simp [halts] at h
 obtain ⟨x,_,y,_,h⟩ := h
 obtain ⟨k,hk⟩ := mem_range.mp h
 exact ⟨k,(ni _ _).mp (pair_inj.mp hk).1⟩
end Orb
open Orb
theorem OMA.solution : OMA.R_Constant14_c14_le_748_R3.H2 := by
 intro V h n hn M a
 have b := (Orb.ve _ _ V h).mp a
 obtain ⟨k,hk⟩ := finish M b
 let S := fun c : K =>
      if h : c.1 < n then
        let t := transitionCode M ⟨c.1, h⟩ (c.2.2 c.2.1)
        (t.1, c.2.1 + (t.2.2 : ℤ) - 1, Function.update c.2.2 c.2.1 (Fin.ofNat 2 t.2.1))
      else c
 change ∃ l : ℕ, (S^[l] start).1 = n
 by_contra bad
 have eq (l : ℕ) : (tick M)^[l] start = S^[l] start := by
   induction l with
   | zero => rfl
   | succ l ih =>
     have le : ((tick M)^[l] start).1 ≤ n := by
       cases l with
       | zero => exact Nat.zero_le _
       | succ l => rw [Function.iterate_succ_apply']; exact tickBound _ _
     rw [ih] at le
     have lt := lt_of_le_of_ne le (fun e => bad ⟨l,e⟩)
     rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
     have same (c : K) (hc : c.1 < n) : tick M c = S c := by simp [S,tick,out,hc]
     exact same _ lt
 rw [eq] at hk
 exact bad ⟨k,hk⟩

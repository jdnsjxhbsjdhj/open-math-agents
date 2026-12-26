import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Erdős 151, four-clique-free variant: threshold-14 reduction closing order `n = 74`

Unconditional closure of order `n = 74` for `Erdos151.H n = 14`, reducing
`Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2`
(orders `67 ≤ n ≤ 74`) to two strictly simpler residual hypotheses:
- `H1`: the single boundary order `n = 73`;
- `H2`: the 6 smaller orders `67 ≤ n ≤ 72`.

At `n = 74`, the threshold-14 pivot-charge master inequality eliminates every `(c, d)` except
two exceptional centers: `(c = 9, d = 13, budget ≤ 7)` and `(c = 9, d = 12, budget ≤ 3)`.
Both are unconditionally eliminated in `Erdos151Order74`:
- `Center74_d13` (`d = 13`): eliminated by the core-helper tournament inequality on low-cost
  helpers, together with pure-subset gain and shared-neighbor escape.
- `Center74_d12` (`d = 12`): eliminated via `no_three_compatible_with_double` (forcing `|Y| ≤ 2`
  and all 3 extras pure), the two-compatible 4-vertex exchange (`|Y| = 2`), and the bare-only
  core-single / extra-single / 5-vertex helper tournament (`|Y| ≤ 1`).

Mathematical credits:
- Augmented pivot-charge + rank-inequality + non-8-regular core method, `exists_selected_host`,
  `outsider_deficit`, `rebate`, and pure-extra switching due to `@Exten298` (PR 20460 / 46596).
- Core self-contained Lean 4 graph, incidence-rank, 8-vertex link-form, small-Ramsey, and
  pivot-loss modules adapted from `@volcase`'s formalization of `R3.H3.lean` and the parent
  threshold-14 reduction PR #330173.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

section
namespace Erdos151Threshold14
private def Free {V : Type} (E : V → V → Prop) (l : List V) : Prop :=
  (∀ a∈l,∀ b∈l,E a b → ∃ z,E a z∧E b z) ∧
  (∀ a∈l,∀ b∈l,∀ c∈l,E a b → E a c → ¬ E b c)
private def Eligible {V : Type} (E : V → V → Prop) (l : List V) (x : V) : Prop :=
  (∀ a∈l,E x a → ∃ z,E x z∧E a z) ∧
  (∀ a∈l,∀ b∈l,E x a → E x b → ¬ E a b)
private theorem freeCons {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a) {l : List V} {x : V}
    (base : Free E l) (eligible : Eligible E l x) : Free E (x :: l) := by
  constructor
  · intro a ha b hb edge
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact False.elim (irr _ edge)
    · exact eligible.1 _ inB edge
    · obtain ⟨z,hb,ha'⟩ := eligible.1 _ inA (symm edge)
      exact ⟨z,ha',hb⟩
    · exact base.1 a inA b inB edge
  · intro a ha b hb c hc ab ac bc
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB <;>
      rcases List.mem_cons.mp hc with rfl | inC
    · exact irr _ ab
    · exact irr _ ab
    · exact irr _ ac
    · exact eligible.2 b inB c inC ab ac bc
    · exact irr _ bc
    · exact eligible.2 a inA c inC (symm ab) bc ac
    · exact eligible.2 a inA b inB (symm ac) (symm bc) ab
    · exact base.2 a inA b inB c inC ab ac bc
private theorem eligibleCons {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a) {l : List V} {x y : V}
    (ok : Eligible E l x) (pair : E x y → ∃ z,E x z∧E y z)
    (tri : ∀ a∈l,E x y → E x a → ¬ E y a) : Eligible E (y :: l) x := by
  constructor
  · intro a ha; rcases List.mem_cons.mp ha with rfl | ha
    · exact pair
    · exact ok.1 a ha
  · intro a ha b hb xa xb ab
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact irr _ ab
    · exact tri b inB xa xb ab
    · exact tri a inA xb xa (symm ab)
    · exact ok.2 a inA b inB xa xb ab
private theorem regularForcesBare {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a) (r : List V) (u v w : V)
    (cap : ∀ l,l.Nodup → Free E l → l.length ≤ r.length+2)
    (distinct : (v :: u :: w :: r).Nodup) (base : Free E r)
    (uOK : Eligible E r u) (vOK : Eligible E r v) (wOK : Eligible E r w)
    (uw : ¬ E u w) (vw : ¬ E v w) (exactU : ∀ a∈r,¬ E u a) :
    E v u∧¬ ∃ z,E v z∧E u z := by
  classical
  apply Classical.byContradiction
  intro nonbare
  have witnessed : E v u → ∃ z,E v z∧E u z := by
    intro h; apply Classical.byContradiction; exact fun hn => nonbare ⟨h,hn⟩
  have addW := freeCons (E := E) symm irr base wOK;have u1 := eligibleCons (E := E) symm irr uOK (fun e => False.elim (uw e)) (fun _ _ e => False.elim (uw e))
  have v1 := eligibleCons (E := E) symm irr vOK (fun e => False.elim (vw e)) (fun _ _ e => False.elim (vw e))
  have v2 := eligibleCons (E := E) symm irr v1 witnessed (by
    intro a ha _ _; rcases List.mem_cons.mp ha with rfl | ha
    · exact uw
    · exact exactU _ ha)
  have h := cap _ distinct (freeCons (E := E) symm irr (freeCons (E := E) symm irr addW u1) v2);simp at h
private theorem appendIndependent {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a) (r w : List V)
    (base : Free E r) (ok : ∀ x∈w,Eligible E r x)
    (indep : ∀ x∈w,∀ y∈w,¬ E x y) : Free E (w++r) := by
  induction w with
  | nil => exact base
  | cons x w ih =>
    have tail := ih (fun a ha => ok a (by simp [ha])) (fun a ha b hb => indep a (by simp [ha]) b (by simp [hb]));have xOK := ok x (by simp);have ne : ∀ a∈w,¬ E x a := fun a ha => indep x (by simp) a (by simp [ha])
    apply freeCons (E := E) symm irr tail
    constructor
    · intro a ha edge; rcases List.mem_append.mp ha with inW | inR
      · exact False.elim (ne a inW edge)
      · exact xOK.1 a inR edge
    · intro a ha b hb xa xb ab
      rcases List.mem_append.mp ha with inW | inR
      · exact ne a inW xa
      rcases List.mem_append.mp hb with inW | inR'
      · exact ne b inW xb
      · exact xOK.2 a inR b inR' xa xb ab
private theorem independentFree {V : Type} {E : V → V → Prop} {r : List V}
    (indep : ∀ a∈r,∀ b∈r,¬ E a b) : Free E r := by
  constructor
  · intro a ha b hb ab; exact False.elim (indep a ha b hb ab)
  · intro a ha b hb _ _ ab; exact False.elim (indep a ha b hb ab)
private theorem independentForcesBare {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a) (r : List V) (x : V)
    (nd : r.Nodup) (out : x∉r) (indep : ∀ a∈r,∀ b∈r,¬ E a b)
    (cap : ∀ l,l.Nodup → Free E l → l.length ≤ r.length) :
    ∃ a∈r,E x a∧¬ ∃ z,E x z∧E a z := by
  classical
  apply Classical.byContradiction
  intro none
  have eligible : Eligible E r x := by
    constructor
    · intro a ha edge; apply Classical.byContradiction
      exact fun h => none ⟨a,ha,edge,h⟩
    · intro a ha b hb _ _; exact indep a ha b hb
  have h := cap (x :: r) (List.nodup_cons.mpr ⟨out,nd⟩)
    (freeCons (E := E) symm irr (independentFree indep) eligible)
  simp only [List.length_cons] at h; omega
private structure Center where
  coreDegree : Nat
  ambientDegree : Nat
  linkEdges : Nat
private def allowance14 (d : Nat) : Nat :=
  if d=9 then 121 else if d=10 then 97 else if d=11 then 74 else if d=12 then 50 else 26
private def Exceptional74 (n : Nat) (p : Center) : Prop :=
  n=74∧p.coreDegree=9∧(p.ambientDegree=12∨p.ambientDegree=13)∧14 ≤ p.linkEdges
private theorem centerBound14 {n : Nat} (p : Center) (order : n=74)
    (coreMin : 8 ≤ p.coreDegree) (sub : p.coreDegree ≤ p.ambientDegree)
    (maxDeg : p.ambientDegree ≤ 13) (eight : p.coreDegree=8 → p.linkEdges ≤ 12)
    (pivot : 9 ≤ p.ambientDegree → 2*p.linkEdges+7*p.coreDegree+4*(n-1-p.ambientDegree) ≤ 24*p.ambientDegree+allowance14 p.ambientDegree)
    (excluded : ¬ Exceptional74 n p) :
    2*p.linkEdges ≤ 3*p.coreDegree∧(2*p.linkEdges=3*p.coreDegree → p.coreDegree=8) := by
  rcases p with ⟨c,d,e⟩
  simp only [Exceptional74] at *
  by_cases hc : c=8
  · have := eight hc; omega
  · have hd : d=9∨d=10∨d=11∨d=12∨d=13 := by omega
    have budget := pivot (by omega)
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [allowance14] at budget <;> omega
private theorem centerContradiction (centers : List Center)
    (rank : (centers.map (fun p => 3*p.coreDegree)).sum ≤ (centers.map (fun p => 2*p.linkEdges)).sum)
    (someOther : ∃ p∈centers,p.coreDegree≠8)
    (localBound : ∀ p∈centers,2*p.linkEdges ≤ 3*p.coreDegree ∧
      (2*p.linkEdges=3*p.coreDegree → p.coreDegree=8)) : False := by
  have sumBound : ∀ l : List Center,(∀ p∈l,2*p.linkEdges ≤ 3*p.coreDegree) →
      (l.map (fun p => 2*p.linkEdges)).sum ≤ (l.map (fun p => 3*p.coreDegree)).sum := by
    intro l h
    induction l with
    | nil => simp
    | cons x xs ih =>
      have head := h x (by simp);have tail := ih (fun p hp => h p (by simp [hp]));simp only [List.map_cons,List.sum_cons]; omega
  induction centers with
  | nil => simp at someOther
  | cons x xs ih =>
    obtain ⟨p,hp,hne⟩ := someOther;have head := localBound x (by simp);have tail := fun p (hp : p∈xs) => localBound p (by simp [hp]);simp only [List.map_cons,List.sum_cons] at rank
    rcases List.mem_cons.mp hp with rfl | hp
    · have hsum := sumBound xs (fun v hv => (tail v hv).1)
      have strict : 2*p.linkEdges < 3*p.coreDegree := by
        have := head.2; omega
      omega
    · apply ih (by omega) ⟨p,hp,hne⟩ tail
end Erdos151Threshold14
end
section
namespace Erdos151GraphRows
private def Bare {V : Type} (E : V → V → Prop) (w x : V) : Prop :=
  E w x∧¬ ∃ z,E w z∧E x z
end Erdos151GraphRows
end
section
namespace Erdos151PivotLoss
noncomputable section
open Erdos151Threshold14
open Erdos151GraphRows (Bare)
variable {V : Type} {E : V → V → Prop}
private def total (xs : List V) (f : V → Nat) : Nat := (xs.map f).sum
@[simp] private theorem total_nil (f : V → Nat) : total [] f=0 := rfl
@[simp] private theorem total_cons (x : V) (xs : List V) (f : V → Nat) :
    total (x :: xs) f=f x+total xs f := rfl
private theorem total_le {xs : List V} {f g : V → Nat} (h : ∀ x∈xs,f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))
private theorem total_add (xs : List V) (f g : V → Nat) :
    total xs (fun x => f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons,ih]; omega
private theorem total_const (xs : List V) (n : Nat) : total xs (fun _ => n)=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
private theorem total_swap {W : Type} (xs : List V) (ys : List W) (f : V → W → Nat) :
    total xs (fun x => total ys (f x))=total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons,ih,total_add]
private noncomputable def select (xs : List V) (p : V → Prop) : List V := by
  classical exact xs.filter (fun x => decide (p x))
@[simp] private theorem mem_select {xs : List V} {p : V → Prop} {x : V} :
    x∈select xs p↔x∈xs∧p x := by classical simp [select]
private theorem total_select (xs : List V) (p : V → Prop) (f : V → Nat)
    (zero : ∀ x∈xs,¬ p x → f x=0) : total xs f=total (select xs p) f := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    have ht := ih (fun a ha => zero a (by simp [ha]))
    by_cases h : p x
    · simpa [select,h] using congrArg (f x+·) ht
    · simpa [select,h,zero x (by simp) h] using ht
private def nbrs (E : V → V → Prop) (S : List V) (x : V) := select S (E x)
private def cost (E : V → V → Prop) (S : List V) (x : V) : Nat :=
  let ns := nbrs E S x
  ns.length+(select ns (Bare E x)).length
private def Clear (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  (∀ a∈ns,a≠s → ¬ Bare E x a) ∧
  (∀ a∈ns,a≠s → ∀ b∈ns,b≠s → ¬ E a b)
private def Exact (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  Bare E x s∧∀ a∈ns,a=s
private def Strong (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  Bare E x s∨∀ a∈ns,a≠s → E s a
private noncomputable def weight (E : V → V → Prop) (ns : List V) (x s : V) : Nat := by
  classical
  exact if s∈ns∧Clear E ns x s then if Exact E ns x s then 4 else if Strong E ns x s then 2 else 1 else 0
private def charge (E : V → V → Prop) (S : List V) (x s : V) :=
  weight E (nbrs E S x) x s
private theorem positive_iff (ns : List V) (x s : V) :
    0 < weight E ns x s↔s∈ns∧Clear E ns x s := by
  classical
  unfold weight
  split <;> rename_i h
  · simp only [h]; split <;> first | decide | split <;> decide
  · simp [h]
private theorem eligible_of_clear {S : List V} {x s : V} (cl : Clear E (nbrs E S x) x s) :
    Eligible E (select S (·≠s)) x := by
  classical
  constructor
  · intro a ha edge
    obtain ⟨inside,ne⟩ := mem_select.mp ha
    exact Classical.byContradiction (fun no =>
      cl.1 a (mem_select.mpr ⟨inside,edge⟩) ne ⟨edge,no⟩)
  · intro a ha b hb ea eb
    obtain ⟨ma,na⟩ := mem_select.mp ha;obtain ⟨mb,nb⟩ := mem_select.mp hb;exact cl.2 a (mem_select.mpr ⟨ma,ea⟩) na b (mem_select.mpr ⟨mb,eb⟩) nb
private theorem obstruction_of_ineligible {S : List V} {x : V} (bad : ¬ Eligible E S x) :
    (∃ a∈nbrs E S x,Bare E x a)∨(∃ a∈nbrs E S x,∃ b∈nbrs E S x,E a b) := by
  classical
  apply Classical.byContradiction
  intro none
  apply bad
  constructor
  · intro a ha edge
    exact Classical.byContradiction (fun no =>
      none (.inl ⟨a,mem_select.mpr ⟨ha,edge⟩,edge,no⟩))
  · intro a ha b hb ea eb ab
    exact none (.inr ⟨a,mem_select.mpr ⟨ha,ea⟩,b,mem_select.mpr ⟨hb,eb⟩,ab⟩)
private theorem row_obstruction (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup) (out : x∉S)
    (cap : ∀ l,l.Nodup → Free E l → l.length ≤ S.length) :
    (∃ a∈nbrs E S x,Bare E x a)∨(∃ a∈nbrs E S x,∃ b∈nbrs E S x,E a b) := by
  apply obstruction_of_ineligible
  intro ok
  have h := cap _ (List.nodup_cons.mpr ⟨out,nd⟩) (freeCons (E := E) symm irr safe ok);simp at h
private theorem small_row (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a)
    (ns : List V) (x : V) (nd : ns.Nodup)
    (tri : ∀ a∈ns,∀ b∈ns,∀ c∈ns,E a b → E a c → ¬ E b c)
    (bad : (∃ a∈ns,Bare E x a)∨(∃ a∈ns,∃ b∈ns,E a b)) :
    2*(4 - (ns.length+(select ns (Bare E x)).length)) ≤ total ns (weight E ns x) := by
  classical
  by_cases high : 4 ≤ ns.length+(select ns (Bare E x)).length
  · have : 4 - (ns.length+(select ns (Bare E x)).length)=0 := by omega
    simp [this]
  obtain _ | ⟨a,tail⟩ := ns
  · simp at bad
  obtain _ | ⟨b,tail⟩ := tail
  · have bare : Bare E x a := by simpa [irr] using bad
    simp [select,weight,Clear,Exact,bare]
  obtain _ | ⟨c,tail⟩ := tail
  · have ne : a≠b := by simpa using nd
    have rev : E b a↔E a b := ⟨symm,symm⟩
    by_cases ba : Bare E x a <;> by_cases bb : Bare E x b <;> by_cases ab : E a b <;>
      simp_all [select,weight,Clear,Exact,Strong,Ne.symm ne]
  obtain _ | ⟨d,tail⟩ := tail
  · have nab : a≠b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have nac : a≠c := fun h => (List.nodup_cons.mp nd).1 (by simp [h]);have nbc : b≠c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [h]);have rab : E b a↔E a b := ⟨symm,symm⟩
    have rac : E c a↔E a c := ⟨symm,symm⟩;have rbc : E c b↔E b c := ⟨symm,symm⟩;have noTri := tri a (by simp) b (by simp) c (by simp)
    have none : ¬ Bare E x a∧¬ Bare E x b∧¬ Bare E x c := by
      by_cases ha : Bare E x a <;> by_cases hb : Bare E x b <;> by_cases hc : Bare E x c <;>
        simp_all [select]
    obtain ⟨ba,bb,bc⟩ := none
    by_cases ab : E a b <;> by_cases ac : E a c <;> by_cases ed : E b c <;>
      simp_all [select,weight,Clear,Strong,Exact,Ne.symm nab,Ne.symm nac,Ne.symm nbc]
  · simp at high; omega
private theorem deficit_of_obstruction (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup)
    (bad : (∃ a∈nbrs E S x,Bare E x a)∨(∃ a∈nbrs E S x,∃ b∈nbrs E S x,E a b)) :
    2*(4 - cost E S x) ≤ total S (charge E S x) := by
  classical
  have hn : (nbrs E S x).Nodup := nd.sublist List.filter_sublist
  have ht := small_row (E := E) symm irr (nbrs E S x) x hn (fun a ha b hb c hc => safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1) bad
  rw [total_select S (E x) _ (by
    intro a _ na
    have : a∉nbrs E S x := fun h => na (mem_select.mp h).2;simp [charge,weight,this])]
  exact ht
private theorem row_deficit (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup) (out : x∉S)
    (cap : ∀ l,l.Nodup → Free E l → l.length ≤ S.length) :
    2*(4 - cost E S x) ≤ total S (charge E S x) :=
  deficit_of_obstruction (E := E) symm irr safe nd (row_obstruction (E := E) symm irr safe nd out cap)
private structure Neighborhood (E : V → V → Prop) (S X : List V) (capacity : Nat := S.length) : Prop where
  symm : ∀ {a b},E a b → E b a
  irr : ∀ a,¬ E a a
  four : ∀ {s x y b},E s x → E s y → E s b → E x y → E x b → ¬ E y b
  distinct : S.Nodup
  distinctOutside : X.Nodup
  exterior : ∀ x∈X,x∉S
  safe : Free E S
  cap : ∀ l,l.Nodup → Free E l → l.length ≤ capacity
private theorem free_of_common_center {v : V} {S : List V}
    (symm : ∀ {a b},E a b → E b a)
    (four : ∀ {s x y b},E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (spokes : ∀ a∈S,E a v) : Free E S := by
  exact ⟨fun a ha b hb _ => ⟨v,spokes a ha,spokes b hb⟩,fun a ha b hb c hc => four (symm (spokes a ha)) (symm (spokes b hb)) (symm (spokes c hc))⟩
private theorem Neighborhood.degree_le_cap {S X world : List V} {k : Nat}
    (G : Neighborhood E S X k) (distinct : world.Nodup) (s : V) :
    (nbrs E world s).length ≤ k :=
  G.cap _ (distinct.sublist List.filter_sublist) (free_of_common_center (E := E) G.symm G.four (fun _ hx => G.symm (mem_select.mp hx).2))
private theorem neighborhood_under_no_fourteen {v : V} {S X : List V}
    (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a)
    (four : ∀ {s x y b},E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (world : (v :: (S++X)).Nodup) (spokes : ∀ a∈S,E a v)
    (no : ¬ ∃ L : List V,L.Nodup∧L.length=14∧Free E L) : Neighborhood E S X 13 := by
  have partition := List.nodup_append.mp (List.nodup_cons.mp world).2;have safe := free_of_common_center (E := E) symm four spokes
  refine ⟨symm,irr,four,partition.1,partition.2.1,fun x hx hs => partition.2.2 x hs x hx rfl,safe,?_⟩
  intro L nd free
  apply Nat.le_of_not_gt; intro large
  let T := L.take 14;have sub {x : V} (h : x∈T) : x∈L := List.mem_of_mem_take h;have len : T.length=14 := by simp [T,List.length_take,Nat.min_eq_left (show 14 ≤ L.length by omega)]
  exact no ⟨T,nd.sublist (List.take_sublist ..),len,fun a ha b hb => free.1 a (sub ha) b (sub hb),fun a ha b hb c hc => free.2 a (sub ha) b (sub hb) c (sub hc)⟩
private theorem neighborhood_of_no_fourteen {v : V} {S X : List V}
    (symm : ∀ {a b},E a b → E b a) (irr : ∀ a,¬ E a a)
    (four : ∀ {s x y b},E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (world : (v :: (S++X)).Nodup) (thirteen : S.length=13) (spokes : ∀ a∈S,E a v)
    (no : ¬ ∃ L : List V,L.Nodup∧L.length=14∧Free E L) : Neighborhood E S X := by
  rw [thirteen];exact neighborhood_under_no_fourteen (E := E) symm irr four world spokes no
private def Full (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x∈X,Exact E (nbrs E S x) x s
private def Active (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x∈X,0 < charge E S x s
private def Pure (E : V → V → Prop) (s : V) := ∀ x,E x s → Bare E x s
private theorem select_omit_length {S : List V} (nd : S.Nodup) {s : V} (hs : s∈S) :
    (select S (·≠s)).length+1=S.length := by
  classical
  have same : select S (·≠s)=S.erase s := by
    rw [nd.erase_eq_filter]; unfold select;apply List.filter_congr; intro x _; by_cases h : x=s <;> simp [h]
  have nonempty := List.length_pos_of_mem hs;rw [same,List.length_erase_of_mem hs]; omega
private theorem participant_pair {S X : List V} (G : Neighborhood E S X) {s x y : V}
    (hs : s∈S) (hx : x∈X) (hy : y∈X) (ne : x≠y)
    (px : 0 < charge E S x s) (py : 0 < charge E S y s) :
    E x y∧¬ Strong E (nbrs E S x) x s := by
  classical
  obtain ⟨xs,cx⟩ := (positive_iff (E := E) _ _ _).mp px;obtain ⟨ys,cy⟩ := (positive_iff (E := E) _ _ _).mp py;have ex := (mem_select.mp xs).2;have ey := (mem_select.mp ys).2;let kept := select S (·≠s)
  have has {a : V} (h : a∈kept) : a∈S∧a≠s := mem_select.mp h;have safe : Free E kept := ⟨fun a ha b hb => G.safe.1 a (has ha).1 b (has hb).1,fun a ha b hb c hc => G.safe.2 a (has ha).1 b (has hb).1 c (has hc).1⟩
  have nd : kept.Nodup := G.distinct.sublist List.filter_sublist;have fresh {w : V} (hw : w∈X) : w∉kept := fun h => G.exterior w hw (has h).1
  have nd2 : (x :: y :: kept).Nodup := List.nodup_cons.mpr ⟨by simp [ne,fresh hx],List.nodup_cons.mpr ⟨fresh hy,nd⟩⟩
  have impossible (noTri : ∀ a∈kept,E x y → E x a → ¬ E y a) : False := by
    have yok := freeCons (E := E) G.symm G.irr safe (eligible_of_clear cy);have xok := eligibleCons (E := E) G.symm G.irr (eligible_of_clear cx) (fun _ => ⟨s,ex,ey⟩) noTri
    have bound := G.cap _ nd2 (freeCons (E := E) G.symm G.irr yok xok);have len := select_omit_length G.distinct hs;change kept.length+1=S.length at len;simp only [List.length_cons] at bound; omega
  constructor
  · exact Classical.byContradiction (fun no => impossible (fun _ _ e => False.elim (no e)))
  · intro strong
    apply impossible
    intro a ha xy xa ya
    rcases strong with bare | joined
    · exact bare.2 ⟨y,xy,G.symm ey⟩
    · have sa := joined a (mem_select.mpr ⟨(has ha).1,xa⟩) (has ha).2
      exact G.four (G.symm ex) (G.symm ey) sa xy xa ya
private theorem weight_le (ns : List V) (x s : V) :
    weight E ns x s ≤ 4∧(¬ Exact E ns x s → weight E ns x s ≤ 2) ∧
    (¬ Strong E ns x s → weight E ns x s ≤ 1) := by
  classical
  have h : Exact E ns x s → Strong E ns x s := fun ex => .inl ex.1;unfold weight
  split <;> (first | split <;> (first | split | skip) | skip) <;> simp_all
private theorem pivot_caps {S X : List V} (G : Neighborhood E S X) {s : V} (hs : s∈S) :
    let load := total X (fun x => charge E S x s)
    load ≤ 4∧(¬ Full E S X s → load ≤ 2)∧(¬ Active E S X s → load=0) := by
  classical
  let part := select X (fun x => 0 < charge E S x s);have elem {x : V} (h : x∈part) : x∈X∧0 < charge E S x s := mem_select.mp h;have distinct : part.Nodup := G.distinctOutside.sublist List.filter_sublist
  have adjacent {x y : V} (hx : x∈part) (hy : y∈part) (ne : x≠y) :=
    participant_pair G hs (elem hx).1 (elem hy).1 ne (elem hx).2 (elem hy).2
  have spoke {x : V} (hx : x∈part) : E s x := G.symm
    (mem_select.mp ((positive_iff (E := E) _ _ _).mp (elem hx).2).1).2
  have eq := total_select X (fun x => 0 < charge E S x s) (fun x => charge E S x s)
    (fun _ _ hn => by omega)
  change _=total part _ at eq;dsimp only; rw [eq]
  cases h : part with
  | nil => simp
  | cons x tail =>
    have hx : x∈part := by simp [h]
    have active : Active E S X s := ⟨x,(elem hx).1,(elem hx).2⟩
    cases ht : tail with
    | nil =>
      have lim := weight_le (E := E) (nbrs E S x) x s;simpa [active,charge] using And.intro lim.1 (fun (no : ¬ Full E S X s) => lim.2.1 (fun ex => no ⟨x,(elem hx).1,ex⟩))
    | cons y rest =>
      have hy : y∈part := by simp [h,ht]
      have nd : (x :: y :: rest).Nodup := by simpa [h,ht] using distinct
      have xy : x≠y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      cases hr : rest with
      | nil =>
        have wx := (weight_le (E := E) (nbrs E S x) x s).2.2 (adjacent hx hy xy).2;have wy := (weight_le (E := E) (nbrs E S y) y s).2.2 (adjacent hy hx xy.symm).2;simp [charge,active]; omega
      | cons z more =>
        have hz : z∈part := by simp [h,ht,hr]
        have xz : x≠z := fun e => (List.nodup_cons.mp nd).1 (by simp [hr,e]);have yz : y≠z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [hr,e])
        exact False.elim (G.four (spoke hx) (spoke hy) (spoke hz) (adjacent hx hy xy).1 (adjacent hx hz xz).1 (adjacent hy hz yz).1)
private def flag (p : Prop) : Nat := by classical exact if p then 1 else 0
@[simp] private theorem total_append (xs ys : List V) (f : V → Nat) :
    total (xs++ys) f=total xs f+total ys f := by simp [total,List.sum_append]
private theorem total_scale (xs : List V) (k : Nat) (f : V → Nat) :
    total xs (fun x => k*f x)=k*total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]
private theorem total_flag (xs : List V) (p : V → Prop) :
    total xs (fun x => flag (p x))=(select xs p).length := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih => by_cases h : p x <;> simp [select,flag,h,Nat.add_comm] at ih ⊢ <;> exact ih
private theorem select_mono {xs : List V} {p q : V → Prop} (incl : ∀ x,p x → q x) :
    (select xs p).length ≤ (select xs q).length := by
  rw [← total_flag,← total_flag];apply total_le
  intro x _; classical
  by_cases h : p x
  · simp [flag,h,incl x h]
  · simp [flag,h]
private theorem cost_counts (S : List V) (x : V) :
    cost E S x=total S (fun s => flag (E x s))+total S (fun s => flag (Bare E x s)) := by
  classical
  rw [total_flag,total_flag];change (select S (E x)).length+(select (select S (E x)) (Bare E x)).length=(select S (E x)).length+(select S (Bare E x)).length;apply congrArg ((select S (E x)).length+·)
  unfold select; rw [List.filter_filter]; apply congrArg List.length; apply List.filter_congr
  intro s _; by_cases h : Bare E x s <;> first | simp [h,h.1] | simp [h]
private theorem transpose_counts {R : V → V → Prop} (symm : ∀ {x y},R x y → R y x)
    (S X : List V) :
    total X (fun x => total S (fun s => flag (R x s))) =
      total S (fun s => (select X (R s)).length) := by
  rw [total_swap];apply Nat.le_antisymm
  all_goals
    apply total_le; intro s _
    rw [← total_flag];apply total_le; intro x _;have h : R x s↔R s x := ⟨symm,symm⟩;rw [h]
private theorem total_cost_by_anchor (symm : ∀ {x y},E x y → E y x) (S X : List V) :
    total X (cost E S)=total S (fun s => (nbrs E X s).length) +
      total S (fun s => (select X (Bare E s)).length) := by
  have per : cost E S=fun x => total S (fun s => flag (E x s))+total S (fun s => flag (Bare E x s)) := funext (cost_counts S)
  rw [per,total_add,transpose_counts (R := E) symm,
    transpose_counts (R := Bare E) (fun h => ⟨symm h.1,fun ⟨z,ey,ex⟩ => h.2 ⟨z,ex,ey⟩⟩)]
  rfl
private theorem exterior_degree13 {v s : V} (S X : List V) (spoke : E s v)
    (degree : (nbrs E (v :: (S++X)) s).length ≤ 13) :
    (nbrs E X s).length+(nbrs E S s).length ≤ 12 := by
  classical
  simp [nbrs,select,spoke] at degree;dsimp [nbrs,select]; omega
private def nonbareDegree (E : V → V → Prop) (world : List V) (s : V) : Nat :=
  (select world (fun y => E s y∧¬ Bare E s y)).length
private theorem bare_exterior_add_nonbare {v s : V} (S X : List V) :
    (select X (Bare E s)).length+nonbareDegree E (v :: (S++X)) s ≤
      (nbrs E (v :: (S++X)) s).length := by
  classical
  let world := v :: (S++X)
  have splitEdge : total world (fun y => flag (Bare E s y)+flag (E s y∧¬ Bare E s y)) ≤
      total world (fun y => flag (E s y)) := by
    apply total_le; intro y _
    by_cases b : Bare E s y
    · simp [flag,b,b.1]
    · simp [flag,b]
  rw [total_add,total_flag,total_flag,total_flag] at splitEdge
  have small : (select X (Bare E s)).length ≤ (select world (Bare E s)).length := by
    dsimp [world,select]; by_cases h : Bare E s v <;> simp [h]; omega
  change (select X (Bare E s)).length+(select world _).length ≤ (select world (E s)).length;omega
private theorem core_bare13 {v s : V} (S X : List V)
    (degree : (nbrs E (v :: (S++X)) s).length ≤ 13)
    (nonbare : 8 ≤ (select (v :: (S++X)) (fun y => E s y∧¬ Bare E s y)).length) :
    (select X (Bare E s)).length ≤ 5 := by
  have bound := bare_exterior_add_nonbare (E := E) (v := v) (s := s) S X;change 8 ≤ nonbareDegree E (v :: (S++X)) s at nonbare;omega
private def degreeGap13 (E : V → V → Prop) (world : List V) (p : V) : Nat :=
  13 - (nbrs E world p).length
private def excess (E : V → V → Prop) (S X : List V) := total X (fun x => cost E S x - 4)
private def nonexact (E : V → V → Prop) (S X A : List V) :=
  (select A (fun a => ¬ Full E S X a)).length
private def inactive (E : V → V → Prop) (S X P : List V) :=
  (select P (fun p => ¬ Active E S X p)).length
end
end Erdos151PivotLoss
end
section
namespace Erdos151MarkerExchange
open Erdos151Threshold14
open Erdos151GraphRows (Bare)
open Erdos151PivotLoss
noncomputable section
variable {V : Type} {E : V → V → Prop}
private def rep (E : V → V → Prop) (S X : List V) (s : V) : V := by
  classical
  exact if f : Full E S X s then Classical.choose f else if a : Active E S X s then Classical.choose a else s
private theorem exact_rep {S X : List V} {s : V} (f : Full E S X s) :
    rep E S X s∈X∧Exact E (nbrs E S (rep E S X s)) (rep E S X s) s := by
  classical
  simpa [rep,f] using Classical.choose_spec f
private theorem exact_clear {S : List V} {s x : V} (hs : s∈S)
    (ex : Exact E (nbrs E S x) x s) : 0 < charge E S x s := by
  apply (positive_iff _ _ _).mpr
  exact ⟨mem_select.mpr ⟨hs,ex.1.1⟩,fun a ha ne => False.elim (ne (ex.2 _ ha)),fun a ha ne => False.elim (ne (ex.2 _ ha))⟩
private theorem active_rep {S X : List V} {s : V} (hs : s∈S) (a : Active E S X s) :
    rep E S X s∈X∧0 < charge E S (rep E S X s) s := by
  classical
  by_cases h : Full E S X s
  · obtain ⟨out,ex⟩ := exact_rep h
    exact ⟨out,exact_clear hs ex⟩
  · simpa [rep,h,a] using Classical.choose_spec a
private def Reaches (E : V → V → Prop) (S X : List V) (marker s : V) : Prop :=
  Full E S X s∧Bare E marker (rep E S X s)
private theorem total_split (xs : List V) (p : V → Prop) (f : V → Nat) :
    total (select xs p) f+total (select xs (fun x => ¬ p x)) f=total xs f := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih => by_cases h : p x <;> simp [select,h] at*<;> omega
private theorem length_split (xs : List V) (p : V → Prop) :
    (select xs p).length+(select xs (fun x => ¬ p x)).length=xs.length := by
  simpa [total_const] using total_split xs p (fun _ => 1)
private theorem one_card {xs : List V} (nd : xs.Nodup) (y : V) :
    (select xs (fun x => x=y)).length ≤ 1 := by
  classical
  have same : select xs (fun x => x=y)=xs.filter (· == y) := by
    unfold select; apply List.filter_congr; intro x _; by_cases h : x=y <;> simp [h]
  rw [same,← List.count_eq_length_filter];exact (List.nodup_iff_count.mp nd) y
private theorem total_mem {xs : List V} {x : V} (mem : x∈xs) (f : V → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · simp
    · have := ih h; simp only [total_cons]; omega
private theorem flag_mem {xs : List V} {x : V} {p : V → Prop} (hx : x∈xs) (yes : p x) :
    1 ≤ total xs (fun y => flag (p y)) := by
  simpa [flag,yes] using total_mem hx (fun y => flag (p y))
private theorem of_short {xs : List V} (len : xs.length ≤ 1) {a b : V} (ha : a∈xs) (hb : b∈xs) :
    a=b := by
  cases xs with
  | nil => simp at ha
  | cons c tail =>
    cases tail with
    | nil => simp_all
    | cons d more => simp at len
private theorem bare_symm (symm : ∀ {a b},E a b → E b a) {a b : V}
    (h : Bare E a b) : Bare E b a := ⟨symm h.1,fun ⟨z,bz,az⟩ => h.2 ⟨z,az,bz⟩⟩
private theorem low_cost_eligible {S : List V} {w : V} (irr : ∀ a,¬ E a a)
    (low : cost E S w ≤ 1) : Eligible E S w := by
  classical
  let ns := nbrs E S w;change ns.length+(select ns (Bare E w)).length ≤ 1 at low
  constructor
  · intro a ha wa
    apply Classical.byContradiction
    intro no
    have h₁ : a∈ns := mem_select.mpr ⟨ha,wa⟩;have h₂ : a∈select ns (Bare E w) := mem_select.mpr ⟨h₁,wa,no⟩;have := List.length_pos_of_mem h₁; have := List.length_pos_of_mem h₂; omega
  · intro a ha b hb wa wb
    have eq := of_short (xs := ns) (by omega) (mem_select.mpr ⟨ha,wa⟩) (mem_select.mpr ⟨hb,wb⟩);rw [eq]; exact irr b
private theorem regular_after_drops {S D : List V} {w : V} (irr : ∀ a,¬ E a a)
    (dS : S.Nodup) (dD : D.Nodup) (sub : ∀ a∈D,a∈S) (bare : ∀ a∈D,Bare E w a)
    (small : cost E S w ≤ 2*D.length+1) :
    let R := select S (fun a => a∉D)
    R.length+D.length=S.length∧Eligible E R w := by
  classical
  let K := select S (fun a => a∈D);let R := select S (fun a => a∉D);have ndK : K.Nodup := dS.sublist List.filter_sublist
  have perm : K.Perm D := (List.perm_ext_iff_of_nodup ndK dD).mpr (fun a => by
    constructor
    · exact fun h => (mem_select.mp h).2
    · exact fun h => mem_select.mpr ⟨sub a h,h⟩)
  have lens := length_split S (fun a => a∈D);change K.length+R.length=S.length at lens;have klen := perm.length_eq
  refine ⟨by change R.length+D.length=S.length; omega,low_cost_eligible irr ?_⟩
  let edge := fun a => flag (E w a);let heavy := fun a => flag (Bare E w a)
  have same (f : V → Nat) (h : ∀ a∈K,1 ≤ f a) : D.length ≤ total K f := by
    have t := total_le h; simpa [total_const,klen] using t
  have edges := same edge (fun a ha => by simp [edge,flag,(bare a (mem_select.mp ha).2).1])
  have bares := same heavy (fun a ha => by simp [heavy,flag,bare a (mem_select.mp ha).2])
  have e := total_split S (fun a => a∈D) edge;have b := total_split S (fun a => a∈D) heavy;change total K edge+total R edge=total S edge at e;change total K heavy+total R heavy=total S heavy at b
  rw [cost_counts] at small ⊢;change total S edge+total S heavy ≤ _ at small;change total R edge+total R heavy ≤ 1;omega
private theorem eligible_subset {S R : List V} {x : V} (ok : Eligible E S x)
    (sub : ∀ b∈R,b∈S) : Eligible E R x :=
  ⟨fun a ha => ok.1 a (sub a ha),fun a ha b hb => ok.2 a (sub a ha) b (sub b hb)⟩
private theorem free_subset {S R : List V} (safe : Free E S) (sub : ∀ b∈R,b∈S) :
    Free E R := ⟨fun a ha b hb => safe.1 a (sub a ha) b (sub b hb),fun a ha b hb c hc => safe.2 a (sub a ha) b (sub b hb) c (sub c hc)⟩
private theorem miss_requires_heavy {S X : List V} (G : Neighborhood E S X) {p a w : V}
    (hp : p∈S) (ha : a∈S) (ne : p≠a) (pure : Pure E p)
    (act : Active E S X p) (full : Full E S X a) (hw : w∈X)
    (wp : Bare E w p) (wa : Bare E w a)
    (miss : ¬ Reaches E S X (rep E S X p) a) : 6 ≤ cost E S w := by
  classical
  apply Nat.le_of_not_gt
  intro light
  let D := [p,a];let R := select S (fun s => s∉D);let u := rep E S X a;let t := rep E S X p;have dD : D.Nodup := by simp [D,ne]
  have sub : ∀ s∈D,s∈S := by simp [D,hp,ha]
  have bs : ∀ s∈D,Bare E w s := by simp [D,wp,wa]
  obtain ⟨len,wOK⟩ := regular_after_drops G.irr G.distinct dD sub bs (by simp [D]; omega);change R.length+2=S.length at len;change Eligible E R w at wOK
  have inside {s : V} (h : s∈R) : s∈S∧s≠p∧s≠a := by
    simpa [R,D] using h
  have Rnd : R.Nodup := G.distinct.sublist List.filter_sublist;obtain ⟨hu,ex⟩ := exact_rep full;obtain ⟨ht,positive⟩ := active_rep hp act;obtain ⟨tp,clear⟩ := (positive_iff (E := E) _ _ _).mp positive;change u∈X at hu
  change t∈X at ht;change Clear E (nbrs E S t) t p at clear;have bt : Bare E t p := pure t (mem_select.mp tp).2;have uOnly {b : V} (hb : b∈S) (ub : E u b) : b=a := ex.2 b (mem_select.mpr ⟨hb,ub⟩)
  have tu : t≠u := fun eq => ne (uOnly hp (eq▸bt.1));have uw : u≠w := fun eq => ne (uOnly hp (eq▸wp.1))
  have tw : t≠w := by
    intro eq
    have ta : E t a := eq▸wa.1;exact clear.1 a (mem_select.mpr ⟨ha,ta⟩) ne.symm (eq▸wa)
  have fresh {x : V} (hx : x∈X) : x∉R := fun h => G.exterior x hx (inside h).1
  have nd : (t :: u :: w :: R).Nodup := by
    simp [Rnd,tu,uw,tw,fresh ht,fresh hu,fresh hw]
  have uIso : ∀ s∈R,¬ E u s := fun s h e => (inside h).2.2 (uOnly (inside h).1 e);have uOK : Eligible E R u := ⟨fun s h e => False.elim (uIso s h e),fun s h _ _ e => False.elim (uIso s h e)⟩
  have tOK : Eligible E R t := eligible_subset (eligible_of_clear clear) (fun s h => mem_select.mpr ⟨(inside h).1,(inside h).2.1⟩)
  have forced := regularForcesBare (E := E) G.symm G.irr R u t w (fun l nd fr => len▸G.cap l nd fr) nd (free_subset G.safe (fun _ h => (inside h).1)) uOK tOK wOK (fun e => wa.2 ⟨u,G.symm e,G.symm ex.1.1⟩)
    (fun e => wp.2 ⟨t,G.symm e,G.symm bt.1⟩) uIso
  exact miss ⟨full,forced⟩
private theorem total_eq {xs : List V} {f g : V → Nat} (eq : ∀ x∈xs,f x=g x) :
    total xs f=total xs g :=
  Nat.le_antisymm (total_le (fun x hx => Nat.le_of_eq (eq x hx))) (total_le (fun x hx => Nat.le_of_eq (eq x hx).symm))
private def hits (E : V → V → Prop) (w : V) (L : List V) :=
  total L (fun a => flag (Bare E w a))
private theorem weighted_hits {A P : List V} (w : V) :
    2*(hits E w A+hits E w P) ≤ cost E (A++P) w := by
  classical
  have sub := total_le (xs := A++P) (f := fun a => flag (Bare E w a))
    (g := fun a => flag (E w a)) (fun a _ => by
      by_cases b : Bare E w a
      · simp [flag,b,b.1]
      · simp [flag,b])
  rw [cost_counts];change 2*(total A _+total P _) ≤ _;rw [← total_append];omega
end
end Erdos151MarkerExchange
end
section
namespace Erdos151TwelvePivots
open Erdos151Threshold14 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {S X : List V}
private def Single (E : V → V → Prop) (S : List V) (x s : V) : Prop :=
  s∈nbrs E S x∧∀ t∈nbrs E S x,t=s
private def points (E : V → V → Prop) (S : List V) (x s : V) : Nat := by
  classical exact if Single E S x s then 4 else charge E S x s
private def Double (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x∈X,∃ y∈X,x≠y∧Single E S x s∧Single E S y s
private theorem Single.strong {x s : V} (h : Single E S x s) : Strong E (nbrs E S x) x s :=
  Or.inr (fun a ha ne => False.elim (ne (h.2 a ha)))
private theorem points_bounds {x s : V} :
    points E S x s ≤ 4∧(¬ Single E S x s → points E S x s ≤ 2) ∧
      (¬ Strong E (nbrs E S x) x s → points E S x s ≤ 1) := by
  classical
  have old := weight_le (E := E) (nbrs E S x) x s
  by_cases h : Single E S x s
  · simp [points,h,h.strong]
  · by_cases mem : s∈nbrs E S x
    · have no : ¬ Exact E (nbrs E S x) x s := fun ex => h ⟨mem,ex.2⟩
      simp only [points,if_neg h,charge];exact ⟨old.1,fun _ => old.2.1 no,old.2.2⟩
    · simp [points,h,charge,weight,mem]
private theorem positive_info {x s : V} (pos : 0 < points E S x s) :
    s∈nbrs E S x∧Clear E (nbrs E S x) x s := by
  classical
  by_cases h : Single E S x s
  · exact ⟨h.1,fun a ha ne => False.elim (ne (h.2 a ha)),
      fun a ha ne => False.elim (ne (h.2 a ha))⟩
  · exact (positive_iff (E := E) _ _ _).mp (by simpa [points,h,charge] using pos)
private theorem charged_row (G : Neighborhood E S X 13) {x : V} (hit : ∃ s∈S,E x s) :
    2*(4 - cost E S x) ≤ total S (points E S x)+2*flag (Eligible E S x) := by
  classical
  have upgraded := total_le (xs := S) (f := charge E S x) (g := points E S x) (by
    intro s _; by_cases h : Single E S x s
    · simpa only [points,if_pos h,charge] using (weight_le (E := E) (nbrs E S x) x s).1
    · simp [points,h])
  by_cases ok : Eligible E S x
  · let N := nbrs E S x
    obtain ⟨s,hs,edge⟩ := hit;have mem : s∈N := mem_select.mpr ⟨hs,edge⟩;have size : N.length ≤ cost E S x := Nat.le_add_right ..
    have count : N.length ≤ total S (points E S x) := by
      have per (t : V) (ht : t∈S) : flag (E x t) ≤ points E S x t := by
        by_cases xt : E x t
        · have tm : t∈N := mem_select.mpr ⟨ht,xt⟩
          have clear : Clear E N x t := ⟨fun a ha _ b => b.2 (ok.1 a (mem_select.mp ha).1 b.1),fun a ha _ b hb _ => ok.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 (mem_select.mp ha).2 (mem_select.mp hb).2⟩
          have pos := (positive_iff (E := E) N x t).mpr ⟨tm,clear⟩
          by_cases single : Single E S x t
          · simp [flag,xt,points,single]
          · simp only [flag,if_pos xt,points,if_neg single,charge]
            change 1 ≤ weight E N x t;omega
        · simp [flag,xt]
      change (select S (E x)).length ≤ total S (points E S x);simpa only [total_flag] using total_le (xs := S) per
    by_cases one : N.length ≤ 1
    · have single : Single E S x s := ⟨mem,fun t ht => of_short one ht mem⟩
      have bound := total_mem hs (points E S x);have eq : points E S x s=4 := by simp [points,single]
      have pos := List.length_pos_of_mem mem;rw [eq] at bound;simp only [flag,if_pos ok]; omega
    · simp only [flag,if_pos ok]; omega
  · have pay := deficit_of_obstruction (E := E) G.symm G.irr G.safe G.distinct (obstruction_of_ineligible ok)
    omega
private def PairOK (E : V → V → Prop) (S : List V) (s x y : V) : Prop :=
  Strong E (nbrs E S x) x s∨Strong E (nbrs E S y) y s∨¬ E x y
private theorem no_three (G : Neighborhood E S X 13) (twelve : S.length=12)
    {s x y z : V} (hs : s∈S) (hx : x∈X) (hy : y∈X) (hz : z∈X)
    (px : 0 < points E S x s) (py : 0 < points E S y s) (pz : 0 < points E S z s)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (pairXY : PairOK E S s x y) (pairXZ : PairOK E S s x z) (pairYZ : PairOK E S s y z) : False := by
  classical
  let R := select S (·≠s);have spoke {a : V} (pa : 0 < points E S a s) : E a s := (mem_select.mp (positive_info pa).1).2
  have ok {a : V} (pa : 0 < points E S a s) : Eligible E R a := eligible_of_clear (positive_info pa).2
  have common {a b : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s) :
      E a b → ∃ t,E a t∧E b t := fun _ => ⟨s,spoke pa,spoke pb⟩
  have strongTriangle {a b t : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s)
      (strong : Strong E (nbrs E S a) a s) (ht : t∈R) (ab : E a b) (at' : E a t) (bt : E b t) : False := by
    rcases strong with bare | joined
    · exact bare.2 ⟨b,ab,G.symm (spoke pb)⟩
    · obtain ⟨ts,ne⟩ := mem_select.mp ht
      exact G.four (G.symm (spoke pa)) (G.symm (spoke pb)) (joined t (mem_select.mpr ⟨ts,at'⟩) ne) ab at' bt
  have mix {a b : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s) (h : PairOK E S s a b) :
      ∀ t∈R,E a b → E a t → ¬ E b t := by
    intro t ht ab ea eb; rcases h with sa | sb | no
    · exact strongTriangle pa pb sa ht ab ea eb
    · exact strongTriangle pb pa sb ht (G.symm ab) eb ea
    · exact no ab
  have safeR : Free E R := ⟨fun a ha b hb => G.safe.1 a (mem_select.mp ha).1 b (mem_select.mp hb).1,fun a ha b hb c hc => G.safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1⟩
  have safeZ := freeCons (E := E) G.symm G.irr safeR (ok pz);have yOK := eligibleCons (E := E) G.symm G.irr (ok py) (common py pz) (mix py pz pairYZ)
  have xOK := eligibleCons (E := E) G.symm G.irr (ok px) (common px pz) (mix px pz pairXZ)
  have xAll := eligibleCons (E := E) G.symm G.irr xOK (common px py) (by
    intro t ht ab at' bt
    rcases List.mem_cons.mp ht with rfl | h
    · exact G.four (G.symm (spoke px)) (G.symm (spoke py)) (G.symm (spoke pz)) ab at' bt
    · exact mix px py pairXY t h ab at' bt)
  have safe := freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr safeZ yOK) xAll;have ndR : R.Nodup := G.distinct.sublist List.filter_sublist
  have out {a : V} (ha : a∈X) : a∉R := fun h => G.exterior a ha (mem_select.mp h).1;have nd : (x :: y :: z :: R).Nodup := by simp [xy,xz,yz,out hx,out hy,out hz,ndR]
  have limit := G.cap _ nd safe;have len := select_omit_length G.distinct hs;change R.length+1=S.length at len;simp only [List.length_cons] at limit; omega
private theorem at_most_two {L : List V} (nd : L.Nodup)
    (h : ∀ a∈L,∀ b∈L,∀ c∈L,a≠b → a≠c → b≠c → False) : L.length ≤ 2 := by
  match L with
  | a :: b :: c :: tail =>
    have ab : a≠b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq]);have ac : a≠c := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have bc : b≠c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq]);exact False.elim (h a (by simp) b (by simp) c (by simp) ab ac bc)
  | [] | [_] | [_,_] => simp
private theorem ramsey_six {L : List V} (nd : L.Nodup)
    (tri : ∀ a∈L,∀ b∈L,∀ c∈L,E a b → E a c → ¬ E b c)
    (ind : ∀ a∈L,∀ b∈L,∀ c∈L,a≠b → a≠c → b≠c → ¬ E a b → ¬ E a c → ¬ E b c → False) :
    L.length ≤ 5 := by
  classical
  cases L with
  | nil => simp
  | cons a tail =>
    have dt := (List.nodup_cons.mp nd).2;have ha : a∈a :: tail := by simp
    have inside {b : V} (hb : b∈tail) : b∈a :: tail := List.mem_cons_of_mem _ hb;have ne {b : V} (hb : b∈tail) : a≠b := fun eq => (List.nodup_cons.mp nd).1 (eq▸hb);let N := select tail (E a)
    let M := select tail (fun b => ¬ E a b);have near {b : V} (hb : b∈N) := mem_select.mp hb;have far {b : V} (hb : b∈M) := mem_select.mp hb
    have noEdge {b c : V} (hb : b∈N) (hc : c∈N) := tri a ha b (inside (near hb).1)
      c (inside (near hc).1) (near hb).2 (near hc).2
    have nle := at_most_two (L := N) (dt.sublist List.filter_sublist) (fun b hb c hc d hd bc bd cd => ind b (inside (near hb).1) c (inside (near hc).1) d (inside (near hd).1) bc bd cd (noEdge hb hc) (noEdge hb hd) (noEdge hc hd))
    have edge {b c : V} (hb : b∈M) (hc : c∈M) (bc : b≠c) : E b c := by
      apply Classical.byContradiction; intro no
      exact ind a ha b (inside (far hb).1) c (inside (far hc).1) (ne (far hb).1) (ne (far hc).1) bc (far hb).2 (far hc).2 no
    have mle := at_most_two (L := M) (dt.sublist List.filter_sublist) (fun b hb c hc d hd bc bd cd => tri b (inside (far hb).1) c (inside (far hc).1) d (inside (far hd).1) (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
    have sum := length_split tail (E a);change N.length+M.length=tail.length at sum;simp only [List.length_cons]; omega
private theorem pivot_capacity (G : Neighborhood E S X 13) (twelve : S.length=12) {s : V} (hs : s∈S) :
    let load := total X (fun x => points E S x s)
    load ≤ 8∧(¬ Double E S X s → load ≤ 6) := by
  classical
  let f := fun x => points E S x s;let D := select X (fun x => 0 < f x);have norm : total X f=total D f := total_select X _ f (fun _ _ h => by omega)
  have info {a : V} (ha : a∈D) : a∈X∧0 < points E S a s := mem_select.mp ha;have nd : D.Nodup := G.distinctOutside.sublist List.filter_sublist
  have forbid {a b c : V} (ha : a∈D) (hb : b∈D) (hc : c∈D) :=
    no_three G twelve hs (info ha).1 (info hb).1 (info hc).1 (info ha).2 (info hb).2 (info hc).2
  have spoke {a : V} (ha : a∈D) : E s a := G.symm (mem_select.mp (positive_info (info ha).2).1).2
  have tri {a b c : V} (ha : a∈D) (hb : b∈D) (hc : c∈D) :=
    G.four (spoke ha) (spoke hb) (spoke hc)
  change total X f ≤ 8∧(¬ Double E S X s → total X f ≤ 6);rw [norm];have cap4 (a : V) : f a ≤ 4 := points_bounds.1
  by_cases small : D.length ≤ 2
  · have upper := total_le (xs := D) (fun a _ => cap4 a)
    rw [total_const] at upper
    refine ⟨by omega,?_⟩
    intro no
    cases hd : D with
    | nil => simp
    | cons a tail =>
      cases ht : tail with
      | nil => simpa using Nat.le_trans (cap4 a) (by decide : 4 ≤ 6)
      | cons b rest =>
        have eq : rest=[] := by
          have len : rest.length=0 := by simp only [hd,ht,List.length_cons] at small; omega
          exact List.length_eq_zero_iff.mp len
        subst rest;have ha : a∈D := by simp [hd]
        have hb : b∈D := by simp [hd,ht]
        have ab : a≠b := by simpa [hd,ht] using nd
        have low : f a ≤ 2∨f b ≤ 2 := by
          by_cases sa : Single E S a s
          · exact .inr (points_bounds.2.1 (fun sb => no ⟨a,(info ha).1,b,(info hb).1,ab,sa,sb⟩))
          · exact .inl (points_bounds.2.1 sa)
        have := cap4 a; have := cap4 b;simp only [total_cons,total_nil,Nat.add_zero]; omega
  have bound : total D f ≤ 6 := by
    by_cases someStrong : ∃ a∈D,Strong E (nbrs E S a) a s
    · obtain ⟨a,ha,strong⟩ := someStrong
      let R := select D (·≠a);have inR {b : V} (hb : b∈R) : b∈D∧b≠a := mem_select.mp hb;have ndR : R.Nodup := nd.sublist List.filter_sublist
      have edge {b c : V} (hb : b∈R) (hc : c∈R) (bc : b≠c) : E b c := by
        apply Classical.byContradiction; intro no
        exact forbid ha (inR hb).1 (inR hc).1 (inR hb).2.symm (inR hc).2.symm bc (.inl strong) (.inl strong) (.inr (.inr no))
      have rsize := at_most_two ndR (fun b hb c hc d hd bc bd cd =>
        tri (inR hb).1 (inR hc).1 (inR hd).1 (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
      have rl := select_omit_length nd ha;change R.length+1=D.length at rl
      have weak {b : V} (hb : b∈R) : ¬ Strong E (nbrs E S b) b s := by
        intro strongB
        have len := select_omit_length ndR hb
        obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil (l := select R (·≠b)) (by
          intro empty; rw [empty] at len; simp only [List.length_nil] at len; omega)
        obtain ⟨cR,cb⟩ := mem_select.mp hc;exact forbid ha (inR hb).1 (inR cR).1 (inR hb).2.symm (inR cR).2.symm cb.symm (.inl strong) (.inl strong) (.inl strongB)
      have estimate (b : V) (hb : b∈D) : f b ≤ 1+3*flag (b=a) := by
        by_cases eq : b=a
        · simpa [flag,eq] using cap4 a
        · simpa [flag,eq] using points_bounds.2.2 (weak (mem_select.mpr ⟨hb,eq⟩))
      have sum := total_le (xs := D) estimate;rw [total_add,total_const,total_scale,total_flag] at sum;have single := one_card nd a;omega
    · have size := ramsey_six (E := E) nd (fun _ ha _ hb _ hc => tri ha hb hc)
        (fun _ ha _ hb _ hc ab ac bc nab nac nbc =>
          forbid ha hb hc ab ac bc (.inr (.inr nab)) (.inr (.inr nac)) (.inr (.inr nbc)))
      have sum := total_le (xs := D) (f := f) (g := fun _ => 1) (fun a ha => points_bounds.2.2 (fun h => someStrong ⟨a,ha,h⟩));rw [total_const] at sum;omega
  exact ⟨by omega,fun _ => bound⟩
private def compatible (E : V → V → Prop) (S X : List V) := select X (Eligible E S)
private theorem compatible_adjacent (G : Neighborhood E S X 13) (twelve : S.length=12)
    {x y : V} (hx : x∈compatible E S X) (hy : y∈compatible E S X) (ne : x≠y) : E x y := by
  apply Classical.byContradiction; intro no
  obtain ⟨xX,okX⟩ := mem_select.mp hx;obtain ⟨yX,okY⟩ := mem_select.mp hy;have safeY := freeCons (E := E) G.symm G.irr G.safe okY
  have ok := eligibleCons (E := E) G.symm G.irr okX (fun e => False.elim (no e)) (fun _ _ e => False.elim (no e));have nd : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
  have cap := G.cap _ nd (freeCons (E := E) G.symm G.irr safeY ok);simp [twelve] at cap
private theorem compatible_at_most_three (G : Neighborhood E S X 13) (twelve : S.length=12) :
    (compatible E S X).length ≤ 3 := by
  let W := compatible E S X;have nd : W.Nodup := G.distinctOutside.sublist List.filter_sublist;change W.length ≤ 3
  cases eq : W with
  | nil => simp
  | cons a tail =>
    have d : (a :: tail).Nodup := eq▸nd;have ha : a∈W := by simp [eq]
    have mem {b : V} (h : b∈tail) : b∈W := by simp [eq,h]
    have edge {b : V} (h : b∈tail) : E a b :=
      compatible_adjacent G twelve ha (mem h) (fun same => (List.nodup_cons.mp d).1 (same▸h))
    have lim := at_most_two (List.nodup_cons.mp d).2 (fun b hb c hc e he bc be ce =>
      G.four (edge hb) (edge hc) (edge he) (compatible_adjacent G twelve (mem hb) (mem hc) bc) (compatible_adjacent G twelve (mem hb) (mem he) be) (compatible_adjacent G twelve (mem hc) (mem he) ce))
    simp only [List.length_cons]; omega
end
end Erdos151TwelvePivots
end
section
namespace Erdos151SmallRamsey
open Erdos151PivotLoss Erdos151MarkerExchange
variable {V : Type} {E : V → V → Prop}
private def Hom (R : V → V → Prop) (L : List V) :=
  ∀ a∈L,∀ b∈L,a≠b → R a b
private def Cap (R : V → V → Prop) (L : List V) (k : Nat) :=
  ∀ T : List V,T⊆L → T.Nodup → Hom R T → T.length ≤ k
private abbrev Opp (E : V → V → Prop) := fun a b => ¬ E a b
private def Ramsey (E : V → V → Prop) (c i k : Nat) :=
  ∀ L : List V,L.Nodup → Cap E L c → Cap (fun a b => ¬ E a b) L i → L.length ≤ k
private theorem Cap.restrict {R : V → V → Prop} {K L : List V} {k : Nat}
    (cap : Cap R L k) (sub : K⊆L) : Cap R K k :=
  fun T h => cap T (fun _ hx => sub (h hx))
private theorem homCons {R : V → V → Prop} (sym : ∀ {a b},R a b → R b a)
    {x : V} {T : List V} (h : Hom R T) (all : ∀ a∈T,R x a) : Hom R (x :: T) := by
  intro a ha b hb ne
  rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
  · exact False.elim (ne rfl)
  · exact all _ hb'
  · exact sym (all _ ha')
  · exact h _ ha' _ hb' ne
private theorem capNear {R : V → V → Prop} (sym : ∀ {a b},R a b → R b a)
    {x : V} {L : List V} {k : Nat} (nd : (x :: L).Nodup) (cap : Cap R (x :: L) (k+1)) :
    Cap R (select L (R x)) k := by
  intro T sub dist h
  have inc : T⊆L := fun _ ht => (mem_select.mp (sub ht)).1;have xout : x∉T := fun hx => (List.nodup_cons.mp nd).1 (inc hx)
  have bound := cap (x :: T) (List.cons_subset_cons _ inc) (List.nodup_cons.mpr ⟨xout,dist⟩) (homCons sym h (fun _ ht => (mem_select.mp (sub ht)).2));simpa using bound
private theorem opposite_of_one {R : V → V → Prop} (sym : ∀ {a b},R a b → R b a)
    {L : List V} (cap : Cap R L 1) : Hom (Opp R) L := by
  intro a ha b hb ne edge
  have sub : [a,b]⊆L := by simp [ha,hb]
  have pair : Hom R [a,b] := homCons sym (fun x hx y hy h => by simp_all)
    (fun x hx => by simp only [List.mem_singleton] at hx; exact hx▸edge)
  have lim := cap [a,b] sub (by simp [ne]) pair;simp at lim
private theorem clique_one (sym : ∀ {a b},E a b → E b a) (i : Nat) : Ramsey E 1 i i :=
  fun L nd c p => p L (fun _ h => h) nd (opposite_of_one sym c)
private theorem independent_one (sym : ∀ {a b},E a b → E b a) (c : Nat) : Ramsey E c 1 c := by
  intro L nd p i
  apply p L (fun _ h => h) nd
  have h := opposite_of_one (R := Opp E) (fun q r => q (sym r)) i;exact fun a ha b hb ne => Classical.byContradiction (h a ha b hb ne)
private theorem degree_bounds (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    {L : List V} (nd : L.Nodup) (pc : Cap E L (c+1)) (pi' : Cap (Opp E) L (i+1))
    {x : V} (hx : x∈L) :
    (nbrs E L x).length ≤ A∧L.length ≤ (nbrs E L x).length+B+1 := by
  classical
  let T := L.erase x;have perm : L.Perm (x :: T) := List.perm_cons_erase hx;have nd' : (x :: T).Nodup := perm.nodup_iff.mp nd;have sub : (x :: T)⊆L := fun _ h => perm.mem_iff.mpr h
  have near := capNear (R := E) sym nd' (pc.restrict sub);have far := capNear (R := Opp E) (fun q r => q (sym r)) nd' (pi'.restrict sub)
  have into {P : V → Prop} : select T P⊆L :=
    fun _ h => sub (List.mem_cons_of_mem _ (mem_select.mp h).1)
  have b1 := adj _ ((List.nodup_cons.mp nd').2.sublist List.filter_sublist) near (pi'.restrict into);have b2 := miss _ ((List.nodup_cons.mp nd').2.sublist List.filter_sublist) (pc.restrict into) far
  have count : (nbrs E L x).length=(select T (E x)).length := by
    simpa [nbrs,select,irr x] using (perm.filter (fun y => decide (E x y))).length_eq
  have part := length_split (V := V) T (fun y => E x y);have size := perm.length_eq;change (select T (fun y => ¬ E x y)).length ≤ B at b2;simp only [List.length_cons] at size;change (select T (E x)).length ≤ A at b1
  rw [count]
  refine ⟨b1,?_⟩
  calc
    L.length=T.length+1 := size
    _=((select T (E x)).length+(select T (fun y => ¬ E x y)).length)+1 := congrArg (·+1) part.symm
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left b2 _) 1
private theorem recurrence (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B) :
    Ramsey E (c+1) (i+1) (A+B+1) := by
  intro L nd p q
  cases L with
  | nil => simp
  | cons x T =>
    have h := degree_bounds (E := E) sym irr adj miss nd p q (List.mem_cons_self (a := x) (l := T));omega
private theorem even_sum (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x) (L : List V) :
    ∃ k,total L (fun y => (nbrs E L y).length)=2*k := by
  classical
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons x T ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+(nbrs E T x).length,?_⟩
    have rows := total_eq (xs := T) (f := fun y => (nbrs E (x :: T) y).length)
      (g := fun y => (nbrs E T y).length+flag (E x y)) (by
        intro y _
        by_cases e : E x y
        · simp [nbrs,select,flag,e,sym e]
        · have back : ¬ E y x := fun yx => e (sym yx)
          simp [nbrs,select,flag,e,back])
    rw [total_cons,rows,total_add,h,total_flag];have self : (nbrs E (x :: T) x).length=(nbrs E T x).length := by simp [nbrs,select,irr x]
    rw [self]; change _+(2*k+(nbrs E T x).length)=_; omega
private theorem parity_nine (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    (sum : A+B+1=9) (odd : A % 2=1) : Ramsey E (c+1) (i+1) 8 := by
  intro L nd p q
  have lim := recurrence (E := E) sym irr adj miss L nd p q;apply Classical.byContradiction; intro large;have nine : L.length=9 := by omega
  have degrees := total_eq (xs := L) (f := fun y => (nbrs E L y).length) (g := fun _ => A) (by
    intro x hx
    have h := degree_bounds (E := E) sym irr adj miss nd p q hx;omega)
  obtain ⟨k,hk⟩ := even_sum (E := E) sym irr L;rw [total_const,nine,hk] at degrees;omega
private theorem ramsey22 (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x) : Ramsey E 2 2 5 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 2) (independent_one (E := E) sym 2)
private theorem ramsey23 (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x) : Ramsey E 2 3 8 :=
  parity_nine (E := E) sym irr (clique_one (E := E) sym 3) (ramsey22 (E := E) sym irr) rfl rfl
private theorem ramsey32 (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x) : Ramsey E 3 2 8 :=
  parity_nine (E := E) sym irr (ramsey22 (E := E) sym irr) (independent_one (E := E) sym 3) rfl rfl
private theorem ramsey33 (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x) : Ramsey E 3 3 17 :=
  recurrence (E := E) sym irr (ramsey23 (E := E) sym irr) (ramsey32 (E := E) sym irr)
private theorem cap_of_triangle_free {L : List V}
    (tri : ∀ a∈L,∀ b∈L,∀ c∈L,E a b → E a c → ¬ E b c) : Cap E L 2 := by
  intro T sub nd h
  exact Erdos151TwelvePivots.at_most_two nd (fun a ha b hb c hc ab ac bc =>
    tri a (sub ha) b (sub hb) c (sub hc) (h a ha b hb ab) (h a ha c hc ac) (h b hb c hc bc))
private theorem cap_of_four_free (four : ∀ {a b c d},E a b → E a c → E a d → E b c → E b d → ¬ E c d)
    (L : List V) : Cap E L 3 := by
  intro T _ nd h
  cases T with
  | nil => simp
  | cons a T =>
    have inT {x : V} (hx : x∈T) := List.mem_cons_of_mem a hx
    have spoke {x : V} (hx : x∈T) := h a (by simp) x (inT hx)
      (fun eq => (List.nodup_cons.mp nd).1 (eq▸hx))
    have bound := Erdos151TwelvePivots.at_most_two (List.nodup_cons.mp nd).2 (fun b hb c hc d hd bc bd cd =>
      four (spoke hb) (spoke hc) (spoke hd) (h b (inT hb) c (inT hc) bc) (h b (inT hb) d (inT hd) bd) (h c (inT hc) d (inT hd) cd))
    simp only [List.length_cons]; omega
private theorem ramsey24 (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x) : Ramsey E 2 4 13 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 4) (ramsey23 (E := E) sym irr)
private theorem ramsey34 (sym : ∀ {a b},E a b → E b a) (irr : ∀ x,¬ E x x) : Ramsey E 3 4 31 :=
  recurrence (E := E) sym irr (ramsey24 (E := E) sym irr) (ramsey33 (E := E) sym irr)
end Erdos151SmallRamsey
end
section
namespace Erdos151OutsiderPivots14
open Erdos151Threshold14 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151TwelvePivots Erdos151SmallRamsey
noncomputable section
variable {V : Type} {E : V → V → Prop} {S X : List V}
private theorem append_free {T R : List V} (sym : ∀ {x y},E x y → E y x)
    (base : Free E R) (added : Free E T) (one : ∀ x∈T,Eligible E R x)
    (mix : ∀ x∈T,∀ y∈T,∀ t∈R,E x y → E x t → ¬ E y t) : Free E (T++R) := by
  constructor
  · intro a ha b hb ab
    rcases List.mem_append.mp ha with aT | aR <;> rcases List.mem_append.mp hb with bT | bR
    · exact added.1 a aT b bT ab
    · exact (one a aT).1 b bR ab
    · obtain ⟨z,bz,az⟩ := (one b bT).1 a aR (sym ab)
      exact ⟨z,az,bz⟩
    · exact base.1 a aR b bR ab
  · intro a ha b hb c hc ab ac bc
    rcases List.mem_append.mp ha with aT | aR <;> rcases List.mem_append.mp hb with bT | bR <;>
      rcases List.mem_append.mp hc with cT | cR
    · exact added.2 a aT b bT c cT ab ac bc
    · exact mix a aT b bT c cR ab ac bc
    · exact mix a aT c cT b bR ac ab (sym bc)
    · exact (one a aT).2 b bR c cR ab ac bc
    · exact mix b bT c cT a aR bc (sym ab) (sym ac)
    · exact (one b bT).2 a aR c cR (sym ab) bc ac
    · exact (one c cT).2 a aR b bR (sym ac) (sym bc) ab
    · exact base.2 a aR b bR c cR ab ac bc
private theorem pivot_swap_bound (G : Neighborhood E S X 13) {s : V} (hs : s∈S) {K : List V}
    (sub : K⊆X) (nd : K.Nodup) (pos : ∀ x∈K,0 < points E S x s)
    (pairs : ∀ x∈K,∀ y∈K,E x y → Strong E (nbrs E S x) x s∨Strong E (nbrs E S y) y s) :
    K.length+S.length ≤ 14 := by
  let R := select S (·≠s);have spoke {x : V} (hx : x∈K) : E x s := (mem_select.mp (positive_info (pos x hx)).1).2
  have strongTri {x y t : V} (hx : x∈K) (hy : y∈K) (ht : t∈R)
      (strong : Strong E (nbrs E S x) x s) (xy : E x y) (xt : E x t) (yt : E y t) : False := by
    rcases strong with bare | joined
    · exact bare.2 ⟨y,xy,G.symm (spoke hy)⟩
    · obtain ⟨ts,ne⟩ := mem_select.mp ht
      exact G.four (G.symm (spoke hx)) (G.symm (spoke hy)) (joined t (mem_select.mpr ⟨ts,xt⟩) ne) xy xt yt
  have safeR : Free E R := ⟨fun a ha b hb => G.safe.1 a (mem_select.mp ha).1 b (mem_select.mp hb).1,fun a ha b hb c hc => G.safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1⟩
  have safe := append_free (E := E) G.symm safeR (free_of_common_center (E := E) G.symm G.four (fun _ h => spoke h)) (fun x hx => eligible_of_clear (positive_info (pos x hx)).2) (by
      intro x hx y hy t ht xy xt yt
      rcases pairs x hx y hy xy with st | st
      · exact strongTri hx hy ht st xy xt yt
      · exact strongTri hy hx ht st (G.symm xy) yt xt)
  have dist : (K++R).Nodup := List.nodup_append.mpr ⟨nd,G.distinct.sublist List.filter_sublist,fun _ hx _ ht eq => G.exterior _ (sub hx) (eq▸(mem_select.mp ht).1)⟩;have bound := G.cap (K++R) dist safe
  have size := select_omit_length G.distinct hs;change R.length+1=S.length at size;rw [List.length_append] at bound;omega
private theorem pivot_load (G : Neighborhood E S X 13) {s : V} (hs : s∈S) :
    total X (fun x => points E S x s) ≤ 4*(14 - S.length) := by
  classical
  let f := fun x => points E S x s;let D := select X (fun x => 0 < f x);let strong := fun x => Strong E (nbrs E S x) x s;let A := select D strong;let W := select D (fun x => ¬ strong x)
  have inD {x : V} (mem : x∈D) : x∈X∧0 < f x := mem_select.mp mem;have aD {x : V} (mem : x∈A) : x∈D := (mem_select.mp mem).1;have wD {x : V} (mem : x∈W) : x∈D := (mem_select.mp mem).1
  have dw : D.Nodup := G.distinctOutside.sublist List.filter_sublist;have wa : A.Nodup := dw.sublist List.filter_sublist;have ww : W.Nodup := dw.sublist List.filter_sublist
  have spoke {x : V} (mem : x∈W) : E x s := (mem_select.mp (positive_info (inD (wD mem)).2).1).2;have safeW := free_of_common_center (E := E) G.symm G.four (fun x (h : x∈W) => spoke h);have weakCap := G.cap W ww safeW
  have tri := cap_of_triangle_free safeW.2
  have exchange (J : List V) (sub : J⊆W) (nd : J.Nodup) (h : Hom (fun a b => ¬ E a b) J) :
      A.length+J.length+S.length ≤ 14 := by
    have inside {x : V} (hx : x∈A++J) : x∈D := (List.mem_append.mp hx).elim aD (fun j => wD (sub j))
    have dist : (A++J).Nodup := List.nodup_append.mpr ⟨wa,nd,fun x hx y hy eq =>
      (mem_select.mp (sub hy)).2 (eq▸(mem_select.mp hx).2)⟩
    have cap := pivot_swap_bound G hs (fun _ hx => (inD (inside hx)).1) dist (fun _ hx => (inD (inside hx)).2) (by
      intro x hx y hy xy
      rcases List.mem_append.mp hx with ax | jx
      · exact .inl (mem_select.mp ax).2
      rcases List.mem_append.mp hy with ay | jy
      · exact .inr (mem_select.mp ay).2
      exact False.elim (h x jx y jy (fun eq => G.irr y (eq▸xy)) xy))
    simpa only [List.length_append] using cap
  let r := 14 - S.length - A.length;have base := exchange [] (by simp) (by simp) (by simp [Hom]);simp only [List.length_nil,Nat.add_zero] at base
  have cap : Cap (fun a b => ¬ E a b) W r := by
    intro T sub nd h
    have lim := exchange T sub nd h;dsimp [r]; omega
  have weak : W.length ≤ 4*r := by
    by_cases zero : r=0
    · cases val : W with
      | nil => simp
      | cons x T =>
        have work := cap [x] (by simp [val]) (by simp) (by simp [Hom]);simp [zero] at work
    by_cases one : r=1
    · have lim := independent_one (E := E) G.symm 2 W ww tri (one▸cap)
      omega
    by_cases two : r=2
    · have lim := ramsey22 (E := E) G.symm G.irr W ww tri (two▸cap)
      omega
    by_cases three : r=3
    · have lim := ramsey23 (E := E) G.symm G.irr W ww tri (three▸cap)
      omega
    omega
  have aLoad := total_le (xs := A) (f := f) (g := fun _ => 4)
    (fun _ _ => (points_bounds (E := E) (S := S)).1)
  have wLoad := total_le (xs := W) (f := f) (g := fun _ => 1)
    (fun _ h => (points_bounds (E := E) (S := S)).2.2 (mem_select.mp h).2)
  rw [total_const] at aLoad wLoad;have split := total_split D strong f;have onlyPos := total_select X (fun x => 0 < f x) f (fun x _ hx => by omega)
  change total A f+total W f=total D f at split;change total X f=total D f at onlyPos;change total X f ≤ _;dsimp [r] at weak;omega
private theorem compatible_cap (G : Neighborhood E S X 13) :
    Cap (fun a b => ¬ E a b) (compatible E S X) (13 - S.length) := by
  intro T sub nd h
  have into {x : V} (hx : x∈T) : x∈X∧Eligible E S x := mem_select.mp (sub hx)
  have safe := appendIndependent (E := E) G.symm G.irr S T G.safe (fun _ hx => (into hx).2) (by
    intro x hx y hy xy
    exact h x hx y hy (fun eq => G.irr y (eq▸xy)) xy)
  have dist : (T++S).Nodup := List.nodup_append.mpr ⟨nd,G.distinct,fun _ hx _ hy eq => G.exterior _ (into hx).1 (eq▸hy)⟩;have lim := G.cap _ dist safe;rw [List.length_append] at lim; omega
private theorem compatible_sizes (G : Neighborhood E S X 13) :
    (S.length=9 → (compatible E S X).length ≤ 31) ∧
    (S.length=10 → (compatible E S X).length ≤ 17) ∧
    (S.length=11 → (compatible E S X).length ≤ 8) ∧
    (S.length=13 → (compatible E S X).length=0) := by
  let Y := compatible E S X;have nd : Y.Nodup := G.distinctOutside.sublist List.filter_sublist;have c := cap_of_four_free (E := E) G.four Y;have i : Cap (fun a b => ¬ E a b) Y (13 - S.length) := compatible_cap G
  refine ⟨fun d => ramsey34 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey33 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey32 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),?_⟩
  intro d
  change Y.length=0
  cases val : Y with
  | nil => rfl
  | cons x T =>
    have lim := i [x] (by simp [val]) (by simp) (by simp [Hom]);simp [d] at lim
private theorem point_of_eligible {x s : V} (h : Eligible E S x) (mem : s∈S) (xs : E x s) :
    0 < points E S x s := by
  classical
  by_cases single : Single E S x s
  · simp [points,single]
  · have clear : Clear E (nbrs E S x) x s :=
      ⟨fun a ha _ b => b.2 (h.1 a (mem_select.mp ha).1 b.1),fun a ha _ b hb _ => h.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 (mem_select.mp ha).2 (mem_select.mp hb).2⟩
    simpa only [points,if_neg single,charge] using
      (positive_iff (E := E) (nbrs E S x) x s).mpr ⟨mem_select.mpr ⟨mem,xs⟩,clear⟩
private theorem no_double_at_nonsingle (G : Neighborhood E S X 13) (d : S.length=12)
    {x s : V} (hx : x∈X) (hs : s∈S) (p : 0 < points E S x s) (ns : ¬ Single E S x s) :
    ¬ Double E S X s := by
  classical
  rintro ⟨a,ha,b,hb,ab,sa,sb⟩
  have xa : x≠a := fun eq => ns (eq▸sa);have xb : x≠b := fun eq => ns (eq▸sb)
  have lim := pivot_swap_bound G hs (K := [x,a,b]) (by simp [hx,ha,hb]) (by simp [xa,xb,ab]) (by
    intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact p
    · simp [points,sa]
    · simp [points,sb]) (by
    intro u hu w hw edge
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu hw
    rcases hu with rfl | rfl | rfl
    · rcases hw with rfl | rfl | rfl
      · exact False.elim (G.irr _ edge)
      · exact .inr sa.strong
      · exact .inr sb.strong
    · exact .inl sa.strong
    · exact .inl sb.strong)
  simp [d] at lim
private theorem rebate_at_twelve (G : Neighborhood E S X 13) (d : S.length=12)
    (large : 3 ≤ (compatible E S X).length) : ∃ s∈S,¬ Double E S X s := by
  classical
  let Y := compatible E S X;have nd : Y.Nodup := G.distinctOutside.sublist List.filter_sublist
  have common {x y z : V} (hx : x∈Y) (hy : y∈Y) (xz : E x z) (yz : E y z) (ne : x≠y) :
      ∃ t∈S,E x t∧E y t := by
    apply Classical.byContradiction; intro miss
    obtain ⟨xX,xOK⟩ := mem_select.mp hx;obtain ⟨yX,yOK⟩ := mem_select.mp hy;have joint := eligibleCons (E := E) G.symm G.irr xOK (fun _ => ⟨z,xz,yz⟩) (fun t ht _ xt yt => miss ⟨t,ht,xt,yt⟩)
    have dist : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
    have lim := G.cap _ dist (freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr G.safe yOK) joint);simp [d] at lim
  change 3 ≤ Y.length at large
  match ey : Y with
  | x :: y :: z :: T =>
    have dist : (x :: y :: z :: T).Nodup := ey▸nd;have hx : x∈Y := by simp [ey]
    have hy : y∈Y := by simp [ey]
    have hz : z∈Y := by simp [ey]
    have xy : x≠y := fun eq => (List.nodup_cons.mp dist).1 (by simp [eq]);have xz : x≠z := fun eq => (List.nodup_cons.mp dist).1 (by simp [eq])
    have yz : y≠z := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp dist).2).1 (by simp [eq]);have e1 := compatible_adjacent G d hx hy xy;have e2 := compatible_adjacent G d hx hz xz
    have e3 := compatible_adjacent G d hy hz yz;obtain ⟨s,hs,xs,ys⟩ := common (x := x) (y := y) (by simp) (by simp) e2 e3 xy;obtain ⟨t,ht,xt,zt⟩ := common (x := x) (y := z) (by simp) (by simp) e1 (G.symm e3) xz
    have diff : t≠s := fun eq => G.four e1 e2 xs e3 ys (eq▸zt);obtain ⟨xX,xOK⟩ := mem_select.mp hx
    exact ⟨s,hs,no_double_at_nonsingle G d xX hs (point_of_eligible xOK hs xs) (fun one => diff (one.2 t (mem_select.mpr ⟨ht,xt⟩)))⟩
  | [] | [_] | [_,_] => simp at large
private theorem twelve_total (G : Neighborhood E S X 13) (d : S.length=12) :
    total S (fun s => total X (fun x => points E S x s))+2*(compatible E S X).length ≤ 100 := by
  classical
  let load := fun s => total X (fun x => points E S x s);have size := compatible_at_most_three G d
  by_cases small : (compatible E S X).length ≤ 2
  · have lim := total_le (xs := S) (f := load) (g := fun _ => 8) (fun s hs => (pivot_capacity G d hs).1)
    rw [total_const,d] at lim;change total S load+_ ≤ _;omega
  · obtain ⟨s,hs,save⟩ := rebate_at_twelve G d (by omega)
    have lim := total_le (xs := S) (f := fun t => load t+2*flag (t=s)) (g := fun _ => 8) (by
      intro t ht
      by_cases eq : t=s
      · subst t
        have saved : load s ≤ 6 := (pivot_capacity G d hs).2 save;simp [flag]; omega
      · simpa [flag,eq] using (pivot_capacity G d ht).1)
    rw [total_add,total_scale,total_flag,total_const,d] at lim;have one := List.length_pos_of_mem (mem_select.mpr ⟨hs,rfl⟩ : s∈select S (fun t => t=s));change total S load+_ ≤ _;omega
private theorem outsider_deficit14 (G : Neighborhood E S X 13) (lo : 9 ≤ S.length) (hi : S.length ≤ 13)
    (hit : ∀ x∈X,∃ s∈S,E x s) :
    total X (fun x => 4 - cost E S x) ≤ allowance14 S.length := by
  have rows := total_le (xs := X) (fun x hx => charged_row G (hit x hx));rw [total_scale,total_add,total_scale,total_flag,total_swap X S] at rows
  change 2*total X (fun x => 4 - cost E S x) ≤ total S (fun s => total X (fun x => points E S x s))+2*(compatible E S X).length at rows;have pivots := total_le (xs := S) (fun s hs => pivot_load G (s := s) hs)
  rw [total_const] at pivots;have sz := compatible_sizes G
  rcases (show S.length=9∨S.length=10∨S.length=11∨S.length=12∨S.length=13 by omega)
    with d | d | d | d | d
  · have good := sz.1 d
    simp only [d] at pivots ⊢;change _ ≤ 121; omega
  · have good := sz.2.1 d
    simp only [d] at pivots ⊢;change _ ≤ 97; omega
  · have good := sz.2.2.1 d
    simp only [d] at pivots ⊢;change _ ≤ 74; omega
  · have joint := twelve_total G d
    rw [d]; change _ ≤ 50; omega
  · have good := sz.2.2.2 d
    simp only [d] at pivots ⊢;change _ ≤ 26; omega
end
end Erdos151OutsiderPivots14
end

section
/- Unconditional exclusion of both order-74 exceptional centers at threshold 14:
   1. Center74_d13: core degree 9, ambient degree 13, 4 extras, 60 outsiders, link >= 14.
      Budget 2*gap + 5*impure + excess + nonexact_A + 2*inactive_P <= 7, closed via
      the core-helper tournament inequality + pure-subset gain + shared-neighbor escape.
   2. Center74_d12: core degree 9, ambient degree 12, 3 extras, 61 outsiders, link >= 14.
      Closed via noThreeCompat (forcing |Y| <= 2 and all 3 extras pure),
      the two-compatible exchange (eliminating |Y| = 2), and the bare-only core-single /
      extra-single / 5-vertex helper tournament (eliminating |Y| <= 1). -/
namespace Erdos151Order74
open Erdos151Threshold14 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151TwelvePivots Erdos151SmallRamsey Erdos151OutsiderPivots14
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {A P S X : List V}
open List (mem_cons not_mem_nil mem_append mem_map mem_flatMap nodup_append nodup_cons
  length_cons length_nil length_append length_map length_flatMap length_filter_le
  length_pos_of_mem perm_ext_iff_of_nodup filter_congr filter_filter filter_eq_self)
private theorem ms {α : Type} {L : List α} {P : α → Prop} {x : α} :
    x∈select L P ↔ x∈L ∧ P x := mem_select
private theorem mL {α : Type} {A B : List α} {x : α} (h : x∈A) : x∈A++B := List.mem_append_left _ h
private theorem mR {α : Type} {A B : List α} {x : α} (h : x∈B) : x∈A++B := List.mem_append_right _ h
private theorem ndF {α : Type} {L : List α} (h : L.Nodup) {P : α → Prop} :
    (select L P).Nodup := h.sublist List.filter_sublist
private theorem len1 {α : Type} {L : List α} (h : L.length = 1) : ∃ a, L = [a] := by
  cases L with | nil => simp at h | cons a t => cases t with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at h
private theorem len2 {α : Type} {L : List α} (h : L.length = 2) : ∃ a b, L = [a, b] := by
  cases L with | nil => simp at h | cons a t => cases t with | nil => simp at h | cons b u => cases u with | nil => exact ⟨a, b, rfl⟩ | cons _ _ => simp at h
private theorem byC {p : Prop} : (¬ p → False) → p := Classical.byContradiction
private theorem fE {p : Prop} : False → p := False.elim
/- ### Part 1: Shared helper lemmas -/
private theorem quad_drop {a b : Nat} (h : b ≤ a) :
    a*(a - 1) ≤ b*(b - 1)+(2*a - 1)*(a - b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h;simp only [Nat.add_sub_cancel_left]
  cases d with
  | zero => simp
  | succ d =>
    cases b with
    | zero =>
      simp only [Nat.zero_add,Nat.zero_mul,Nat.zero_sub,Nat.add_sub_cancel];have h1 : d ≤ 2*(d+1) - 1 := by omega
      have h2 := Nat.mul_le_mul_right (d+1) h1;rw [Nat.mul_comm] at h2;exact h2
    | succ b =>
      have h1 : (b+1+(d+1))*(b+1+(d+1) - 1)=(b+1)*b+(2*b+d+2)*(d+1) := by
        have : b+1+(d+1) - 1=b+d+1 := by omega
        rw [this];have eq1 : (b+1+(d+1))*(b+d+1)=(b+1)*(b+d+1)+(d+1)*(b+d+1) := Nat.add_mul ..
        have eq2 : (b+1)*(b+d+1)=(b+1)*b+(b+1)*(d+1) := by
          rw [show b+d+1=b+(d+1) by omega,Nat.mul_add]
        rw [eq1,eq2,Nat.add_assoc]
        congr 1
        rw [Nat.mul_comm (d+1) (b+d+1),← Nat.add_mul]
        congr 1;omega
      have h2 : 2*b+d+2 ≤ 2*(b+1+(d+1)) - 1 := by omega
      have h3 := Nat.mul_le_mul_right (d+1) h2;rw [show b+1 - 1=b by omega];omega
private theorem pairCntDisj {L : List V} (nd : L.Nodup) {R : V → V → Prop}
    (hR : ∀ a∈L,∀ b∈L,a≠b → R a b∨R b a) :
    L.length*(L.length - 1) ≤ 2*total L (fun a => (select L (fun b => a≠b∧R a b)).length) := by
  classical
  let f := fun a b => flag (a≠b∧R a b)
  have per (a : V) (ha : a∈L) : (select L (fun b => a≠b)).length ≤ total L (fun b => f a b)+total L (fun b => f b a) := by
    rw [← total_flag,← total_add];apply total_le;intro b hb
    by_cases eq : a=b
    · simp [flag,eq]
    · rcases hR a ha b hb eq with h | h
      · simp [f,flag,eq,h]
      · simp [f,flag,eq,Ne.symm eq,h]
  have sum1 := total_le (xs := L) per;rw [total_add,total_swap L L (fun a b => f b a)] at sum1
  have lhs_eq : total L (fun a => (select L (fun b => a≠b)).length)=L.length*(L.length - 1) := by
    have hrow (a : V) (ha : a∈L) : (select L (fun b => a≠b)).length=L.length - 1 := by
      have om := select_omit_length nd ha
      have eqL : select L (fun b => a≠b)=select L (·≠a) := by
        unfold select;apply filter_congr;intro x _
        by_cases h : x=a <;> simp [h,Ne.symm]
      rw [eqL];omega
    rw [total_eq hrow,total_const]
  have rhs_eq : total L (fun a => total L (f a))=total L (fun a => (select L (fun b => a≠b∧R a b)).length) := total_eq (fun a _ => total_flag L (fun b => a≠b∧R a b));rw [lhs_eq,rhs_eq] at sum1;omega
private theorem ndFlatMap {α β : Type} {L : List α} {f : α → List β}
    (ndL : L.Nodup) (hEach : ∀ a∈L,(f a).Nodup)
    (hDisj : ∀ a∈L,∀ b∈L,a≠b → ∀ x∈f a,x∉f b) :
    (L.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨hEach,?_⟩
  exact (List.nodup_iff_pairwise_ne.mp ndL).imp_of_mem fun {a b} ha hb ne x hx1 hx2 =>
    hDisj a ha b hb ne x hx1 hx2
private theorem bareNbr12 (G : Neighborhood E S X 13)
    {v u a : V} (world : (v :: (S++X)).Nodup) (extV : ∀ x∈X,¬ E v x)
    (uOnly : ∀ s∈S,E u s → s=a) (coreSpoke : ¬ Bare E a v)
    {B : List V} (ndB : B.Nodup) (subB : ∀ z∈B,z∈S++X)
    (bareB : ∀ z∈B,Bare E u z) : B.length ≤ 12 := by
  classical
  apply Nat.le_of_not_gt;intro big
  let N := B.take 13;have ndN : N.Nodup := ndB.sublist (List.take_sublist ..)
  have lenN : N.length=13 := by
    simp [N,List.length_take,Nat.min_eq_left (show 13 ≤ B.length by omega)]
  have vOut : v∉N := fun hv => (nodup_cons.1 world).1 (subB v (List.mem_of_mem_take hv))
  have indN : ∀ x∈N,∀ y∈N,¬ E x y := fun x hx y hy xy =>
    (bareB x (List.mem_of_mem_take hx)).2 ⟨y,(bareB y (List.mem_of_mem_take hy)).1,xy⟩
  obtain ⟨z,hz,zv⟩ := independentForcesBare (E := E) G.symm G.irr N v ndN vOut indN (fun l ld fr => lenN▸G.cap l ld fr);have zB : z∈B := List.mem_of_mem_take hz
  have zS : z∈S := by
    rcases mem_append.1 (subB z zB) with hs | hx
    · exact hs
    · exact fE (extV z hx zv.1)
  have eqA : z=a := uOnly z zS (bareB z zB).1;exact coreSpoke (bare_symm G.symm (eqA▸zv))
private theorem singleBare11 (G : Neighborhood E S X 13)
    {v u a : V} (world : (v :: (S++X)).Nodup) (worldCovers : ∀ z,z∈v :: (S++X))
    (extV : ∀ x∈X,¬ E v x) (ha : a∈S) (ua : E u a)
    (uOnly : ∀ s∈S,E u s → s=a) (coreSpoke : ¬ Bare E a v) :
    (select X (Bare E u)).length ≤ 11 := by
  classical
  by_cases bua : Bare E u a
  · let B := a :: select X (Bare E u)
    have aNotX : a∉select X (Bare E u) := fun h => G.exterior a (ms.1 h).1 ha;have ndB : B.Nodup := nodup_cons.2 ⟨aNotX,(ndF G.distinctOutside)⟩
    have subB : ∀ z∈B,z∈S++X := by
      intro z hz;rcases mem_cons.mp hz with rfl | h
      · exact mL ha
      · exact mR (ms.1 h).1
    have bareB : ∀ z∈B,Bare E u z := by
      intro z hz;rcases mem_cons.mp hz with rfl | h
      · exact bua
      · exact (ms.1 h).2
    have h12 := bareNbr12 G world extV uOnly coreSpoke ndB subB bareB;simp only [B,length_cons] at h12;omega
  · have ex : ∃ z,E u z∧E a z := byC (fun h => bua ⟨ua,h⟩)
    obtain ⟨z,uz,az⟩ := ex;have za : z≠a := fun eq => G.irr a (eq▸az);have notBareUZ : ¬ Bare E u z := fun b => b.2 ⟨a,ua,G.symm az⟩;have aNotSel : a∉select X (Bare E u) := fun h => G.exterior a (ms.1 h).1 ha
    have zNotSel : z∉select X (Bare E u) := fun h => notBareUZ (ms.1 h).2;let L := a :: z :: select X (Bare E u)
    have ndL : L.Nodup := nodup_cons.2 ⟨by simp [za.symm,aNotSel],nodup_cons.2 ⟨zNotSel,(ndF G.distinctOutside)⟩⟩
    have subN : L⊆nbrs E (v :: (S++X)) u := by
      intro w hw
      simp only [L,mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact ms.2 ⟨worldCovers _,ua⟩
      · exact ms.2 ⟨worldCovers _,uz⟩
      · exact ms.2 ⟨worldCovers _,(ms.1 hw).2.1⟩
    have deg := G.degree_le_cap world u;have hle := ndL.length_le_of_subset subN;simp only [L,length_cons] at hle;omega
private theorem singleExt12 (G : Neighborhood E S X 13)
    {v u a : V} (world : (v :: (S++X)).Nodup) (ha : a∈S) (ua : E u a) :
    (nbrs E X u).length ≤ 12 := by
  classical
  have aNotX : a∉nbrs E X u := fun h => G.exterior a (ms.1 h).1 ha;let L := a :: nbrs E X u;have ndL : L.Nodup := nodup_cons.2 ⟨aNotX,(ndF G.distinctOutside)⟩
  have subN : L⊆nbrs E (v :: (S++X)) u := by
    intro w hw;rcases mem_cons.mp hw with rfl | hw
    · exact ms.2 ⟨List.mem_cons_of_mem _ (mL ha),ua⟩
    · exact ms.2 ⟨List.mem_cons_of_mem _ (mR (ms.1 hw).1),(ms.1 hw).2⟩
  have deg := G.degree_le_cap world u;have hle := ndL.length_le_of_subset subN;simp only [L,length_cons] at hle;omega
private theorem pureIsoGen (G : Neighborhood E S X 13) {v p b : V}
    (spokes : ∀ s∈S,E s v) (hp : p∈S) (hb : b∈S) (pure : Pure E p) : ¬ E p b :=
  fun e => (pure v (G.symm (spokes p hp))).2 ⟨b,G.symm (spokes b hb),e⟩
private def missingCap (g : Nat) : Nat :=
  if g=0 then 0 else if g=1 then 2 else if g=2 then 5 else 8
private theorem pureMiss (G : Neighborhood E S X 13)
    {v p : V} (world : (v :: (S++X)).Nodup) (spokes : ∀ s∈S,E s v)
    (hp : p∈S) (pure : Pure E p) (ndA : A.Nodup) (subA : ∀ a∈A,a∈S)
    (coreSpoke : ∀ a∈A,¬ Bare E a v)
    (gSmall : degreeGap13 E (v :: (S++X)) p ≤ 3) :
    (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length ≤ missingCap (degreeGap13 E (v :: (S++X)) p) := by
  classical
  let worldL := v :: (S++X);let N := nbrs E worldL p;let M := select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a);let g := degreeGap13 E worldL p;have ndN : N.Nodup := (ndF world);have ndM : M.Nodup := (ndF ndA)
  have degLe : N.length ≤ 13 := G.degree_le_cap world p
  have indN : ∀ x∈N,∀ y∈N,¬ E x y := fun x hx y hy xy =>
    (pure x (G.symm (ms.1 hx).2)).2 ⟨y,xy,(ms.1 hy).2⟩
  have capOpp : Cap (Opp E) M g := by
    intro T subT ndT homT
    have disj : ∀ a∈T,a∉N := fun a ha hN =>
      pureIsoGen G spokes hp (subA a (ms.1 (subT ha)).1) pure (ms.1 hN).2
    have ndTN : (T++N).Nodup := nodup_append.2 ⟨ndT,ndN,fun a ha _ hN eq => disj a ha (eq▸hN)⟩
    have okT : ∀ a∈T,Eligible E N a := by
      intro a ha
      obtain ⟨aA,aMiss⟩ := ms.1 (subT ha)
      refine ⟨?_,fun x hx y hy _ _ => indN x hx y hy⟩
      intro w hw aw
      obtain ⟨wW,pw⟩ := ms.1 hw;apply byC;intro no;have bareAW : Bare E a w := ⟨aw,no⟩
      rcases mem_cons.mp wW with rfl | wSX
      · exact coreSpoke a aA bareAW
      · rcases mem_append.1 wSX with wS | wX
        · exact pureIsoGen G spokes hp wS pure pw
        · exact aMiss ⟨w,wX,pure w (G.symm pw),bare_symm G.symm bareAW⟩
    have indT : ∀ a∈T,∀ b∈T,¬ E a b := fun a ha b hb ab =>
      homT a ha b hb (fun eq => G.irr b (eq▸ab)) ab
    have freeTN := appendIndependent (E := E) G.symm G.irr N T (independentFree indN) okT indT;have lim := G.cap _ ndTN freeTN;rw [length_append] at lim;dsimp only [g,degreeGap13,N,worldL] at degLe lim ⊢;omega
  have triM : Cap E M 2 := cap_of_triangle_free (fun a ha b hb c hc =>
    G.safe.2 a (subA a (ms.1 ha).1) b (subA b (ms.1 hb).1) c (subA c (ms.1 hc).1))
  change M.length ≤ missingCap g;have gLe3 : g ≤ 3 := gSmall
  rcases (show g=0∨g=1∨g=2∨g=3 by omega) with hg | hg | hg | hg
  · rw [hg];simp only [missingCap,↓reduceIte]
    cases eqM : M with
    | nil => simp
    | cons a rest =>
      have lim := capOpp [a] (by simp [eqM]) (by simp) (by simp [Hom]);simp only [length_cons,length_nil] at lim;omega
  · rw [hg];simp only [missingCap,show (1 : Nat)≠0 by decide,↓reduceIte]
    exact independent_one (E := E) G.symm 2 M ndM triM (hg▸capOpp)
  · rw [hg];simp only [missingCap,show (2 : Nat)≠0 by decide,show (2 : Nat)≠1 by decide,↓reduceIte]
    exact ramsey22 (E := E) G.symm G.irr M ndM triM (hg▸capOpp)
  · rw [hg];simp only [missingCap,show (3 : Nat)≠0 by decide,show (3 : Nat)≠1 by decide,
      show (3 : Nat)≠2 by decide,↓reduceIte]
    exact ramsey23 (E := E) G.symm G.irr M ndM triM (hg▸capOpp)
private theorem missCapLe2 (g : Nat) (h : g ≤ 2) :
    missingCap g ≤ 2*g+flag (g=2) := by
  rcases (show g=0∨g=1∨g=2 by omega) with rfl | rfl | rfl <;> simp [missingCap,flag]
private theorem two_sq_sum_ge (x y : Nat) :
    (x+y)*(x+y - 2) ≤ 2*(x*(x - 1)+y*(y - 1)) := by
  have aux (a b : Nat) (h : b ≤ a) : (a+b)*(a+b - 2) ≤ 2*(a*(a - 1)+b*(b - 1)) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    cases b with
    | zero =>
      cases d with
      | zero => simp
      | succ d =>
        have h1 : d+1 - 2 ≤ d := by omega
        have h2 := Nat.mul_le_mul_left (d+1) h1;simpa using (show (d+1)*(d+1 - 2) ≤ 2*((d+1)*d) by omega)
    | succ b =>
      have e1 : (b+1+d+(b+1))*(b+1+d+(b+1) - 2)=(2*b+d+2)*(2*b+d) := by congr 1 <;> omega
      have e2 : 2*((b+1+d)*(b+1+d - 1)+(b+1)*(b+1 - 1))=2*((b+1+d)*(b+d)+(b+1)*b) := by
        rw [show b+1+d - 1=b+d by omega,show b+1 - 1=b by omega]
      rw [e1,e2];have eq : 2*((b+1+d)*(b+d)+(b+1)*b)=(2*b+d+2)*(2*b+d)+d*d := by ring
      omega
  rcases Nat.le_total y x with h | h
  · exact aux x y h
  · rw [Nat.add_comm x y,Nat.add_comm (x*(x - 1))];exact aux y x h
private theorem arith_d13_g3 : ∀ k0 g1 g2 g3 : Fin 10,
    8 ≤ k0.val → g1.val+g2.val+g3.val ≤ 3 →
    let k1 := k0.val - missingCap g1.val;let k2 := k0.val - missingCap g2.val;let k3 := k0.val - missingCap g3.val
    22*k0.val < 2*(k0.val+k1+k2+k3)+k0.val*(k0.val - 1)+k1*(k1 - 1)+k2*(k2 - 1)+k3*(k3 - 1) := by decide
private def dblMin (m r : Nat) : Nat :=
  2*m+(if m ≥ r+1 then r+(m - r)*(m - r - 1) else 0)
private theorem arith_d12_y0_pd3 : ∀ k : Fin 10,∀ d1 d2 d3 : Fin 2,
    8 ≤ k.val → d1.val+d2.val+d3.val ≤ 1 →
    22*k.val < k.val*(k.val - 1)+dblMin (k.val - d1.val) 2+dblMin (k.val - d2.val) 2+dblMin (k.val - d3.val) 2 := by decide
private theorem arith_d12_y1_pd3 : ∀ k : Fin 10,∀ d1 d2 d3 : Fin 3,
    6 ≤ k.val → d1.val+d2.val+d3.val ≤ 2 →
    2*(d1.val+d2.val+d3.val)+(16 - 2*k.val) ≤ 4 →
    22*k.val < k.val*(k.val - 1)+k.val+dblMin (k.val - d1.val) 1+dblMin (k.val - d2.val) 1+dblMin (k.val - d3.val) 1 := by decide
private theorem arith_d12_y1_pd1_p12 : ∀ k : Fin 10,∀ r1 r2 bU2 : Fin 2,∀ eU2 : Fin 5,
    8 ≤ k.val → k.val+eU2.val ≤ 11 →
    let s2 := 3*k.val - 10 - r1.val - r2.val - bU2.val;let s2pp := 3*k.val - 11 - r1.val - r2.val - eU2.val
    88*k.val < 4*(k.val*(k.val - 1))+4*(k.val+bU2.val)+4*(2*k.val+1+(k.val - 1)*(k.val - 2))+4*(k.val+r1.val)+4*(k.val+r2.val)+s2*(s2 - 2)+s2pp*(s2pp - 2) := by decide
private theorem arith_d12_y1_pd2_p11 : ∀ k : Fin 10,∀ d1 d2 d3 r3 : Fin 2,
    7 ≤ k.val → d1.val+d2.val+d3.val ≤ 1 → (k.val=7 → d1.val+d2.val+d3.val=0) →
    let a1 := k.val - d1.val;let a2 := k.val - d2.val;let a3 := k.val - d3.val;let s2 := a3+k.val - r3.val - 9;let s2pp := a3+k.val - r3.val - 10
    44*k.val < 2*(k.val*(k.val - 1))+2*k.val+2*dblMin a1 1+2*dblMin a2 1+2*(a3+r3.val)+s2*(s2 - 1)+s2pp*(s2pp - 1) := by decide
/- ### Part 2: Order 74,ambient degree 13 (Center74_d13) -/
private structure Center74_d13 (E : V → V → Prop) (v : V) (A P X : List V) : Prop where
  graph : Neighborhood E (A++P) X
  world : (v :: ((A++P)++X)).Nodup
  worldCovers : ∀ z,z∈v :: ((A++P)++X)
  nine : A.length=9
  fourP : P.length=4
  outside : X.length=60
  spokes : ∀ a∈A++P,E a v
  extV : ∀ x∈X,¬ E v x
  degree : ∀ a∈A++P,(nbrs E (v :: ((A++P)++X)) a).length ≤ 13
  coreNonbare : ∀ a∈A,8 ≤ nonbareDegree E (v :: ((A++P)++X)) a
  coreLink : 28 ≤ total A (fun a => (nbrs E (A++P) a).length)
  coreSpoke : ∀ a∈A,¬ Bare E a v
  kinds : ∀ p∈P,Pure E p∨5 ≤ nonbareDegree E (v :: ((A++P)++X)) p
private theorem graph13_of_d13 (C : Center74_d13 E v A P X) : Neighborhood E (A++P) X 13 := by
  have slen : (A++P).length=13 := by simp [C.nine,C.fourP]
  exact slen▸C.graph
private theorem budget_74_d13 (C : Center74_d13 E v A P X) :
    let S := A++P;let world := v :: (S++X)
    2*total S (degreeGap13 E world)+5*(select P (fun p => ¬ Pure E p)).length+excess E S X+nonexact E S X A+2*inactive E S X P ≤ 7 := by
  classical
  let S := A++P;let world := v :: (S++X);let gap := degreeGap13 E world;have slen : S.length=13 := by simp [S,C.nine,C.fourP]
  have ord (s : V) (hs : s∈S) : (nbrs E X s).length+(nbrs E S s).length+gap s ≤ 12 := by
    have d : (nbrs E world s).length ≤ 13 := C.degree s hs
    have eqW : (nbrs E world s).length=1+(nbrs E S s).length+(nbrs E X s).length := by
      simp [world,nbrs,select,C.spokes s hs];omega
    dsimp only [gap,degreeGap13];omega
  have bareA (a : V) (ha : a∈A) : (select X (Bare E a)).length+gap a ≤ 5 := by
    have b : (select X (Bare E a)).length+nonbareDegree E world a ≤ (nbrs E world a).length := bare_exterior_add_nonbare (E := E) (v := v) (s := a) S X;have nb : 8 ≤ nonbareDegree E world a := C.coreNonbare a ha
    have d : (nbrs E world a).length ≤ 13 := C.degree a (mL ha);dsimp only [gap,degreeGap13];omega
  have bareP (p : V) (hp : p∈P) : (select X (Bare E p)).length+gap p+5*flag (¬ Pure E p) ≤ 12+(nbrs E S p).length := by
    have hs : p∈S := mR hp;have d : (nbrs E world p).length ≤ 13 := C.degree p hs
    by_cases hpure : Pure E p
    · have o := ord p hs
      have bm := select_mono (xs := X) (p := Bare E p) (q := E p) (fun _ h => h.1);change (select X (Bare E p)).length ≤ (nbrs E X p).length at bm;simp only [flag,hpure,not_true_eq_false,↓reduceIte];omega
    · have nb : 5 ≤ nonbareDegree E world p := (C.kinds p hp).resolve_left hpure
      have b : (select X (Bare E p)).length+nonbareDegree E world p ≤ (nbrs E world p).length := bare_exterior_add_nonbare (E := E) (v := v) (s := p) S X
      by_cases bpv : Bare E p v
      · have splitB : (select X (Bare E p)).length+1 ≤ (select world (Bare E p)).length := by
          simp [world,select,bpv]
        have splitEdge : total world (fun y => flag (Bare E p y)+flag (E p y∧¬ Bare E p y)) ≤ total world (fun y => flag (E p y)) := by
          apply total_le;intro y _
          by_cases h : Bare E p y
          · simp [flag,h,h.1]
          · by_cases e : E p y <;> simp [flag,h,e]
        rw [total_add,total_flag,total_flag,total_flag] at splitEdge;change (select world (Bare E p)).length+nonbareDegree E world p ≤ (nbrs E world p).length at splitEdge
        simp only [flag,hpure,not_false_eq_true,↓reduceIte,gap,degreeGap13];omega
      · have ex : ∃ z,E p z∧E v z := byC (fun h => bpv ⟨C.spokes p hs,h⟩)
        obtain ⟨z,pz,vz⟩ := ex
        have zS : z∈S := by
          rcases mem_cons.mp (C.worldCovers z) with eq | hSX
          · exact fE (C.graph.irr z (eq▸vz))
          · rcases mem_append.1 hSX with hS | hX
            · exact hS
            · exact fE (C.extV z hX vz)
        have posS : 1 ≤ (nbrs E S p).length := length_pos_of_mem (ms.2 ⟨zS,pz⟩);simp only [flag,hpure,not_false_eq_true,↓reduceIte,gap,degreeGap13];omega
  have oSum := total_le (xs := S) (g := fun _ => 12) ord;rw [total_add,total_add,total_const,slen] at oSum;have aSum := total_le (xs := A) (g := fun _ => 5) bareA;rw [total_add,total_const,C.nine] at aSum
  have pSum := total_le (xs := P) bareP;rw [total_add,total_add,total_scale,total_flag,total_add,total_const,C.fourP] at pSum
  have splitDegS : total S (fun s => (nbrs E S s).length)=total A (fun s => (nbrs E S s).length)+total P (fun s => (nbrs E S s).length) := total_append A P _
  have splitGap : total S gap=total A gap+total P gap := total_append A P gap;have calcCost := total_cost_by_anchor (E := E) C.graph.symm S X
  change _=total S (fun s => (nbrs E X s).length)+total (A++P) (fun s => (select X (Bare E s)).length) at calcCost;rw [total_append A P (fun s => (select X (Bare E s)).length)] at calcCost
  have cl : 28 ≤ total A (fun a => (nbrs E S a).length) := C.coreLink
  have upper : total X (cost E S)+2*total S gap+5*(select P (fun p => ¬ Pure E p)).length ≤ 221 := by
    omega
  let load := fun s => total X (fun x => charge E S x s)
  have capA (a : V) (ha : a∈A) : load a+2*flag (¬ Full E S X a) ≤ 4 := by
    obtain ⟨small,smaller,_⟩ := pivot_caps C.graph (mL ha)
    by_cases h : Full E S X a
    · simpa [flag,h,load,S] using small
    · have t := smaller h;simp [flag,h,load,S] at *;omega
  have capP (p : V) (hp : p∈P) : load p+4*flag (¬ Active E S X p) ≤ 4 := by
    obtain ⟨small,_,zero⟩ := pivot_caps C.graph (mR hp)
    by_cases h : Active E S X p
    · simpa [flag,h,load,S] using small
    · have t : load p=0 := zero h;simp [flag,h,t]
  have ca := total_le (xs := A) (g := fun _ => 4) capA;have cp := total_le (xs := P) (g := fun _ => 4) capP;rw [total_add,total_scale,total_flag,total_const,C.nine] at ca
  rw [total_add,total_scale,total_flag,total_const,C.fourP] at cp
  have row (x : V) (hx : x∈X) : 8+2*(cost E S x - 4) ≤ 2*cost E S x+total S (charge E S x) := by
    have h := row_deficit (E := E) C.graph.symm C.graph.irr C.graph.safe C.graph.distinct (C.graph.exterior _ hx) C.graph.cap;change 2*(4 - cost E S x) ≤ total S (charge E S x) at h;omega
  have allRows := total_le (xs := X) row;rw [total_add,total_add,total_const,C.outside,total_scale,total_scale,total_swap] at allRows;change _ ≤ _+total (A++P) load at allRows;rw [total_append] at allRows
  change 2*total S gap+5*(select P (fun p => ¬ Pure E p)).length+excess E S X+nonexact E S X A+2*inactive E S X P ≤ 7;unfold excess nonexact inactive;omega
private theorem tourn13Step (C : Center74_d13 E v A P X)
    {r a1 a2 w1 w2 : V} (hr : r∈P) (ha1 : a1∈A) (ha2 : a2∈A) (neA : a1≠a2)
    (f1 : Full E (A++P) X a1) (f2 : Full E (A++P) X a2)
    (indepU : ¬ E (rep E (A++P) X a1) (rep E (A++P) X a2))
    (hw1 : w1∈X) (hw2 : w2∈X)
    (b1r : Bare E w1 r) (b1a : Bare E w1 a1) (c1 : cost E (A++P) w1 ≤ 5)
    (b2r : Bare E w2 r) (b2a : Bare E w2 a2) (c2 : cost E (A++P) w2 ≤ 5) :
    Bare E (rep E (A++P) X a1) w2∨Bare E (rep E (A++P) X a2) w1 := by
  classical
  let S := A++P;let u1 := rep E S X a1;let u2 := rep E S X a2;let D := [r,a1,a2];let R := select S (fun s => s∉D);let W := [u1,u2,w1,w2]
  have ra1 : r≠a1 := ((nodup_append.1 C.graph.distinct).2.2 a1 ha1 r hr).symm;have ra2 : r≠a2 := ((nodup_append.1 C.graph.distinct).2.2 a2 ha2 r hr).symm;have ndD : D.Nodup := by simp [D,ra1,ra2,neA]
  have subDS : ∀ s∈D,s∈S := by
    intro s hs;simp only [D,mem_cons,not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact mR hr
    · exact mL ha1
    · exact mL ha2
  have lenR : R.length+3=S.length := by
    let K := select S (fun s => s∈D);have ndK : K.Nodup := (ndF C.graph.distinct)
    have perm : K.Perm D := (perm_ext_iff_of_nodup ndK ndD).mpr (fun s =>
      ⟨fun h => (ms.1 h).2,fun h => ms.2 ⟨subDS s h,h⟩⟩)
    have sp := length_split S (fun s => s∈D);have kl := perm.length_eq;change K.length+R.length=S.length at sp;simp only [D,length_cons,length_nil] at kl;omega
  obtain ⟨hu1X,ex1⟩ := exact_rep f1;obtain ⟨hu2X,ex2⟩ := exact_rep f2;have u1Only {s : V} (hs : s∈S) (e : E u1 s) : s=a1 := ex1.2 s (ms.2 ⟨hs,e⟩)
  have u2Only {s : V} (hs : s∈S) (e : E u2 s) : s=a2 := ex2.2 s (ms.2 ⟨hs,e⟩);have u1u2 : u1≠u2 := fun eq => neA (u1Only (mL ha2) (eq▸ex2.1.1)).symm;have u1w1 : u1≠w1 := fun eq => ra1 (u1Only (mR hr) (eq▸b1r.1))
  have u1w2 : u1≠w2 := fun eq => ra1 (u1Only (mR hr) (eq▸b2r.1));have u2w1 : u2≠w1 := fun eq => ra2 (u2Only (mR hr) (eq▸b1r.1));have u2w2 : u2≠w2 := fun eq => ra2 (u2Only (mR hr) (eq▸b2r.1))
  have w1w2 : w1≠w2 := by
    intro eq
    have b1a2 : Bare E w1 a2 := eq▸b2a;have wh : 2*(hits E w1 A+hits E w1 P) ≤ cost E S w1 := weighted_hits (E := E) (A := A) (P := P) w1
    have hA : 2 ≤ hits E w1 A := by
      have ha_sub : [a1,a2]⊆select A (Bare E w1) := by
        intro s hs;simp only [mem_cons,not_mem_nil,or_false] at hs
        rcases hs with rfl | rfl
        · exact ms.2 ⟨ha1,b1a⟩
        · exact ms.2 ⟨ha2,b1a2⟩
      have hlen := (show [a1,a2].Nodup by simp [neA]).length_le_of_subset ha_sub
      rw [← total_flag] at hlen;exact hlen
    have hP : 1 ≤ hits E w1 P := flag_mem hr b1r;have c1' : cost E S w1 ≤ 5 := c1;omega
  have inR {s : V} (hs : s∈R) : s∈S∧s≠r∧s≠a1∧s≠a2 := by
    simpa [R,D] using hs
  have u1Iso {s : V} (hs : s∈R) : ¬ E u1 s := fun e => (inR hs).2.2.1 (u1Only (inR hs).1 e);have u2Iso {s : V} (hs : s∈R) : ¬ E u2 s := fun e => (inR hs).2.2.2 (u2Only (inR hs).1 e)
  have w1OK : Eligible E R w1 := by
    have ⟨_,ok⟩ := regular_after_drops (w := w1) C.graph.irr C.graph.distinct (show [r,a1].Nodup by simp [ra1]) (fun x hx => by simp at hx;rcases hx with rfl | rfl;exact mR hr;exact mL ha1)
      (fun x hx => by simp at hx;rcases hx with rfl | rfl;exact b1r;exact b1a) (by simp;omega)
    exact eligible_subset ok (fun s hs => ms.2 ⟨(inR hs).1,by simp [(inR hs).2.1,(inR hs).2.2.1]⟩)
  have w2OK : Eligible E R w2 := by
    have ⟨_,ok⟩ := regular_after_drops (w := w2) C.graph.irr C.graph.distinct (show [r,a2].Nodup by simp [ra2]) (fun x hx => by simp at hx;rcases hx with rfl | rfl;exact mR hr;exact mL ha2)
      (fun x hx => by simp at hx;rcases hx with rfl | rfl;exact b2r;exact b2a) (by simp;omega)
    exact eligible_subset ok (fun s hs => ms.2 ⟨(inR hs).1,by simp [(inR hs).2.1,(inR hs).2.2.2]⟩)
  have noW1W2 : ¬ E w1 w2 := fun e => b1r.2 ⟨w2,e,C.graph.symm b2r.1⟩;have noU1W1 : ¬ E u1 w1 := fun e => b1a.2 ⟨u1,C.graph.symm e,C.graph.symm ex1.1.1⟩
  have noU2W2 : ¬ E u2 w2 := fun e => b2a.2 ⟨u2,C.graph.symm e,C.graph.symm ex2.1.1⟩;apply byC;intro neither;push Not at neither;obtain ⟨nb12,nb21⟩ := neither
  have freeW : Free E W := by
    constructor
    · intro x hx y hy xy
      simp only [W,mem_cons,not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact fE (C.graph.irr _ xy)
      · exact fE (indepU xy)
      · exact fE (noU1W1 xy)
      · exact byC (fun h => nb12 ⟨xy,h⟩)
      · exact fE (indepU (C.graph.symm xy))
      · exact fE (C.graph.irr _ xy)
      · exact byC (fun h => nb21 ⟨xy,h⟩)
      · exact fE (noU2W2 xy)
      · exact fE (noU1W1 (C.graph.symm xy))
      · exact byC (fun h => nb21 ⟨C.graph.symm xy,fun ⟨z,e1,e2⟩ => h ⟨z,e2,e1⟩⟩)
      · exact fE (C.graph.irr _ xy)
      · exact fE (noW1W2 xy)
      · exact byC (fun h => nb12 ⟨C.graph.symm xy,fun ⟨z,e1,e2⟩ => h ⟨z,e2,e1⟩⟩)
      · exact fE (noU2W2 (C.graph.symm xy))
      · exact fE (noW1W2 (C.graph.symm xy))
      · exact fE (C.graph.irr _ xy)
    · intro x hx y hy z hz xy xz yz
      simp only [W,mem_cons,not_mem_nil,or_false] at hx hy hz
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl <;>
        first
        | exact C.graph.irr _ xy | exact C.graph.irr _ xz | exact C.graph.irr _ yz
        | exact indepU xy | exact indepU xz | exact indepU yz
        | exact indepU (C.graph.symm xy) | exact indepU (C.graph.symm xz) | exact indepU (C.graph.symm yz)
        | exact noW1W2 xy | exact noW1W2 xz | exact noW1W2 yz
        | exact noW1W2 (C.graph.symm xy) | exact noW1W2 (C.graph.symm xz) | exact noW1W2 (C.graph.symm yz)
  have okW : ∀ x∈W,Eligible E R x := by
    intro x hx;simp only [W,mem_cons,not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨fun s hs e => fE (u1Iso hs e),fun s hs _ _ e => fE (u1Iso hs e)⟩
    · exact ⟨fun s hs e => fE (u2Iso hs e),fun s hs _ _ e => fE (u2Iso hs e)⟩
    · exact w1OK
    · exact w2OK
  have mix : ∀ x∈W,∀ y∈W,∀ t∈R,E x y → E x t → ¬ E y t := by
    intro x hx y hy t ht xy xt yt
    simp only [W,mem_cons,not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl
    · exact u1Iso ht xt
    · exact u2Iso ht xt
    · rcases hy with rfl | rfl | rfl | rfl
      · exact u1Iso ht yt
      · exact u2Iso ht yt
      · exact C.graph.irr _ xy
      · exact noW1W2 xy
    · rcases hy with rfl | rfl | rfl | rfl
      · exact u1Iso ht yt
      · exact u2Iso ht yt
      · exact noW1W2 (C.graph.symm xy)
      · exact C.graph.irr _ xy
  have freeWR := append_free (E := E) C.graph.symm (free_subset C.graph.safe (fun _ h => (inR h).1)) freeW okW mix;have ndR : R.Nodup := (ndF C.graph.distinct)
  have fresh {x : V} (hx : x∈X) : x∉R := fun h => C.graph.exterior x hx (inR h).1
  have ndWR : (W++R).Nodup := nodup_append.2 ⟨by simp [W,u1u2,u1w1,u1w2,u2w1,u2w2,w1w2],ndR,fun x hx y hy eq => by
      simp only [W,mem_cons,not_mem_nil,or_false] at hx;subst eq
      rcases hx with rfl | rfl | rfl | rfl
      · exact fresh hu1X hy
      · exact fresh hu2X hy
      · exact fresh hw1 hy
      · exact fresh hw2 hy⟩
  have lim : (W++R).length ≤ S.length := C.graph.cap _ ndWR freeWR;simp only [W,length_append,length_cons,length_nil] at lim;omega
private theorem tournament_74_d13 (C : Center74_d13 E v A P X)
    {p0 : V} (hp0P : p0∈P) (hp0Pure : Pure E p0) (hp0Act : Active E (A++P) X p0) :
    let S := A++P;let H := select X (fun x => 6 ≤ cost E S x);let P_pure := select P (Pure E);let P_act := select P_pure (Active E S X)
    let A0 := select A (fun a => Full E S X a∧(∃ w∈X,Bare E w p0∧Bare E w a)∧(∀ w∈H,Bare E w p0 → ¬ Bare E w a))
    let Ar := fun r => select A0 (fun a => (∃ w∈X,Bare E w r∧Bare E w a)∧(∀ w∈H,Bare E w r → ¬ Bare E w a))
    2*total P_act (fun p => (Ar p).length)+total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) ≤ 22*A0.length ∧
    9 ≤ A0.length+nonexact E S X A+(select A (fun a => ¬ ∃ w∈X,Bare E w p0∧Bare E w a)).length+total (select H (fun w => Bare E w p0)) (fun w => hits E w A) ∧
    (∀ r∈P_pure,A0.length ≤ (Ar r).length+(select A (fun a => ¬ ∃ w∈X,Bare E w r∧Bare E w a)).length+total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)) ∧
    total (select H (fun w => Bare E w p0)) (fun w => hits E w A)+total (select P_pure (·≠p0)) (fun r =>
        total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)) ≤ excess E S X := by
  classical
  let S := A++P;let H := select X (fun x => 6 ≤ cost E S x);let P_pure := select P (Pure E);let P_act := select P_pure (Active E S X)
  let A0 := select A (fun a => Full E S X a∧(∃ w∈X,Bare E w p0∧Bare E w a)∧(∀ w∈H,Bare E w p0 → ¬ Bare E w a))
  let Ar := fun r => select A0 (fun a => (∃ w∈X,Bare E w r∧Bare E w a)∧(∀ w∈H,Bare E w r → ¬ Bare E w a));have ndA : A.Nodup := (nodup_append.1 C.graph.distinct).1
  have ndP : P.Nodup := (nodup_append.1 C.graph.distinct).2.1;have ndA0 : A0.Nodup := (ndF ndA);have ndPp : P_pure.Nodup := (ndF ndP);have ndPa : P_act.Nodup := (ndF ndPp)
  have disjAP : ∀ a∈A,∀ p∈P,a≠p := (nodup_append.1 C.graph.distinct).2.2
  have hasLow {r a : V} (ha : a∈Ar r) : ∃ w∈X,Bare E w r∧Bare E w a∧cost E S w ≤ 5 := by
    obtain ⟨_,⟨w,hwX,bwr,bwa⟩,noH⟩ := ms.1 ha
    refine ⟨w,hwX,bwr,bwa,Nat.le_of_not_gt (fun hi => noH w (ms.2 ⟨hwX,hi⟩) bwr bwa)⟩
  have helper_hits_two {w r a : V} (hr : r∈P) (ha : a∈A) (bwr : Bare E w r) (bwa : Bare E w a) (cw : cost E S w ≤ 5) : ∀ s∈S,Bare E w s → s=r∨s=a := by
    intro s hs bws
    apply byC;intro neither
    push Not at neither;have ra : r≠a := (disjAP a ha r hr).symm;have nd3 : [r,a,s].Nodup := by simp [ra,neither.1.symm,neither.2.symm]
    have sub3 : [r,a,s]⊆select S (Bare E w) := by
      intro t ht;simp only [mem_cons,not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ms.2 ⟨mR hr,bwr⟩
      · exact ms.2 ⟨mL ha,bwa⟩
      · exact ms.2 ⟨hs,bws⟩
    have h3 := nd3.length_le_of_subset sub3;have wh : 2*(hits E w A+hits E w P) ≤ cost E S w := weighted_hits (E := E) (A := A) (P := P) w
    have eqS : (select S (Bare E w)).length=hits E w A+hits E w P := by
      rw [← total_flag,show S=A++P from rfl,total_append];rfl
    simp only [length_cons,length_nil] at h3;omega
  have reaches0 {a : V} (ha : a∈A0) : Reaches E S X (rep E S X p0) a := by
    obtain ⟨aA,fA,⟨w,hwX,bwp,bwa⟩,noH⟩ := ms.1 ha;have cw : cost E S w ≤ 5 := Nat.le_of_not_gt (fun hi => noH w (ms.2 ⟨hwX,hi⟩) bwp bwa);apply byC;intro miss
    have hi : 6 ≤ cost E S w := miss_requires_heavy C.graph (mR hp0P) (mL aA) (disjAP a aA p0 hp0P).symm hp0Pure hp0Act fA hwX bwp bwa miss;omega
  have indepA0 {a1 a2 : V} (h1 : a1∈A0) (h2 : a2∈A0) : ¬ E (rep E S X a1) (rep E S X a2) := fun e => (reaches0 h1).2.2 ⟨rep E S X a2,(reaches0 h2).2.1,e⟩
  have reachesP {p a : V} (hp : p∈P_act) (ha : a∈Ar p) : Bare E (rep E S X a) (rep E S X p) := by
    obtain ⟨hpP,hpPure⟩ := ms.1 (ms.1 hp).1;have hpAct : Active E S X p := (ms.1 hp).2;obtain ⟨ha0,_⟩ := ms.1 ha;obtain ⟨aA,fA,_,_⟩ := ms.1 ha0;obtain ⟨w,hwX,bwp,bwa,cw⟩ := hasLow ha
    have rc : Reaches E S X (rep E S X p) a := by
      apply byC;intro miss
      have hi : 6 ≤ cost E S w := miss_requires_heavy C.graph (mR hpP) (mL aA) (disjAP a aA p hpP).symm hpPure hpAct fA hwX bwp bwa miss;omega
    exact bare_symm C.graph.symm rc.2
  let hW : V → V → V := fun r b =>
    if h : ∃ w∈X,Bare E w r∧Bare E w b∧cost E S w ≤ 5 then Classical.choose h else v
  have hW_spec {r b : V} (hb : b∈Ar r) : hW r b∈X∧Bare E (hW r b) r∧Bare E (hW r b) b∧cost E S (hW r b) ≤ 5 := by
    have ex := hasLow hb;simpa [hW,ex] using Classical.choose_spec ex
  have tourney : 2*total P_act (fun p => (Ar p).length)+total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) ≤ 22*A0.length := by
    have perA (a : V) (ha : a∈A0) : (select P_act (fun p => a∈Ar p)).length+total P_pure (fun r => (select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).length) ≤ 11 := by
      obtain ⟨aA,fA,_,_⟩ := ms.1 ha;obtain ⟨uX,exA⟩ := exact_rep fA
      have le11 := singleBare11 (graph13_of_d13 C) C.world C.worldCovers C.extV (mL aA) exA.1.1 (fun s hs e => exA.2 s (ms.2 ⟨hs,e⟩)) (C.coreSpoke a aA)
      let L1 := (select P_act (fun p => a∈Ar p)).map (rep E S X);let L2 := P_pure.flatMap (fun r => (select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).map (hW r))
      have repP_only {p : V} (hp : p∈P_act) : rep E S X p∈X∧Bare E (rep E S X p) p∧∀ s∈S,Bare E (rep E S X p) s → s=p := by
        obtain ⟨hpP,hpPure⟩ := ms.1 (ms.1 hp).1;obtain ⟨rx,pos⟩ := active_rep (mR hpP) (ms.1 hp).2;obtain ⟨edge,cl⟩ := (positive_iff (E := E) _ _ _).mp pos
        exact ⟨rx,hpPure _ (ms.1 edge).2,fun s hs bws =>
          byC (fun ne => cl.1 s (ms.2 ⟨hs,bws.1⟩) ne bws)⟩
      have ndL1 : L1.Nodup := by
        refine List.Nodup.map_on ?_ ((ndF ndPa))
        intro p1 hp1 p2 hp2 eq
        have p1A := (ms.1 hp1).1;have p2A := (ms.1 hp2).1;have p2P := (ms.1 (ms.1 p2A).1).1;exact ((repP_only p1A).2.2 p2 (mR p2P) (eq▸(repP_only p2A).2.1)).symm
      have ndL2 : L2.Nodup := by
        have hpair : ∀ r∈P_pure,((select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).map (hW r)).Nodup := by
          intro r hr
          have hrP := (ms.1 hr).1
          refine List.Nodup.map_on ?_ (((ndF ndA0)).sublist List.filter_sublist)
          intro b1 hb1 b2 hb2 eq
          have b1Ar := (ms.1 hb1).1;have b2Ar := (ms.1 hb2).1;have b1A := (ms.1 (ms.1 b1Ar).1).1;have b2A := (ms.1 (ms.1 b2Ar).1).1;have sp1 := hW_spec b1Ar;have sp2 := hW_spec b2Ar
          rcases helper_hits_two hrP b1A sp1.2.1 sp1.2.2.1 sp1.2.2.2 b2 (mL b2A) (eq▸sp2.2.2.1) with h | h
          · exact fE (disjAP b2 b2A r hrP h)
          · exact h.symm
        refine ndFlatMap ndPp hpair ?_
        intro r1 hr1 r2 hr2 neR x hx1 hx2
        obtain ⟨b1,hb1,rfl⟩ := mem_map.1 hx1;obtain ⟨b2,hb2,eq⟩ := mem_map.1 hx2;have sp1 := hW_spec (ms.1 hb1).1;have sp2 := hW_spec (ms.1 hb2).1;have b1A := (ms.1 (ms.1 (ms.1 hb1).1).1).1;have r1P := (ms.1 hr1).1
        have r2P := (ms.1 hr2).1
        rcases helper_hits_two r1P b1A sp1.2.1 sp1.2.2.1 sp1.2.2.2 r2 (mR r2P) (eq▸sp2.2.1) with h | h
        · exact neR h.symm
        · exact disjAP b1 b1A r2 r2P h.symm
      have disj12 : ∀ x∈L1,∀ y∈L2,x≠y := by
        intro x hx y hy eq;subst y
        obtain ⟨p,hp,rfl⟩ := mem_map.1 hx;obtain ⟨r,hr,hy2⟩ := mem_flatMap.1 hy;obtain ⟨b,hb,heq⟩ := mem_map.1 hy2;have sp := hW_spec (ms.1 hb).1;have bA := (ms.1 (ms.1 (ms.1 hb).1).1).1
        have pP := (ms.1 (ms.1 (ms.1 hp).1).1).1;have eqb := (repP_only (ms.1 hp).1).2.2 b (mL bA) (heq▸sp.2.2.1);exact disjAP b bA p pP eqb
      have subBare : L1++L2⊆select X (Bare E (rep E S X a)) := by
        intro x hx
        rcases mem_append.1 hx with h1 | h2
        · obtain ⟨p,hp,rfl⟩ := mem_map.1 h1
          obtain ⟨hpA,haAr⟩ := ms.1 hp;exact ms.2 ⟨(repP_only hpA).1,reachesP hpA haAr⟩
        · obtain ⟨r,_,h2'⟩ := mem_flatMap.1 h2
          obtain ⟨b,hb,rfl⟩ := mem_map.1 h2';exact ms.2 ⟨(hW_spec (ms.1 hb).1).1,(ms.1 hb).2.2⟩
      have hlen := (nodup_append.2 ⟨ndL1,ndL2,disj12⟩).length_le_of_subset subBare;rw [length_append,length_map,length_flatMap] at hlen
      have l2eq : (P_pure.map (fun r => ((select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).map (hW r)).length)).sum=total P_pure (fun r => (select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).length) := by
        unfold total;congr 1;apply List.map_congr_left;intro r _;exact length_map _
      rw [l2eq] at hlen;omega
    have sumA := total_le (xs := A0) perA;rw [total_add,total_const] at sumA
    have sw1 : total A0 (fun a => (select P_act (fun p => a∈Ar p)).length)=total P_act (fun p => (Ar p).length) := by
      have eq1 : total A0 (fun a => (select P_act (fun p => a∈Ar p)).length)=total A0 (fun a => total P_act (fun p => flag (a∈Ar p))) := total_eq (fun a _ => (total_flag P_act (fun p => a∈Ar p)).symm)
      rw [eq1,total_swap];apply total_eq;intro p _;rw [total_flag]
      have eqAr : select A0 (fun a => a∈Ar p)=Ar p := by
        unfold Ar select;apply filter_congr
        intro a ha;simp [ha]
      rw [eqAr]
    have sw2 : total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) ≤ 2*total A0 (fun a => total P_pure (fun r =>
          (select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).length)) := by
      rw [total_swap,← total_scale];apply total_le;intro r hr;have hrP := (ms.1 hr).1;have ndAr : (Ar r).Nodup := (ndF ndA0)
      have hdisj : ∀ a1∈Ar r,∀ a2∈Ar r,a1≠a2 → Bare E (rep E S X a1) (hW r a2)∨Bare E (rep E S X a2) (hW r a1) := by
        intro a1 h1 a2 h2 ne12
        have h10 := (ms.1 h1).1;have h20 := (ms.1 h2).1;have sp1 := hW_spec h1;have sp2 := hW_spec h2
        exact tourn13Step C hrP (ms.1 h10).1 (ms.1 h20).1 ne12 (ms.1 h10).2.1 (ms.1 h20).2.1 (indepA0 h10 h20) sp1.1 sp2.1 sp1.2.1 sp1.2.2.1 sp1.2.2.2 sp2.2.1 sp2.2.2.1 sp2.2.2.2
      have pc := pairCntDisj ndAr hdisj
      have leA0 : total (Ar r) (fun a => (select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).length) ≤ total A0 (fun a => (select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).length) := by
        have eqS := total_split A0 (fun a => (∃ w∈X,Bare E w r∧Bare E w a)∧∀ w∈H,Bare E w r → ¬ Bare E w a) (fun a => (select (Ar r) (fun b => a≠b∧Bare E (rep E S X a) (hW r b))).length)
        change total (Ar r) _+_=total A0 _ at eqS;omega
      omega
    rw [sw1] at sumA;omega
  have hitCover (L : List V) (ndL : L.Nodup) (subL : ∀ a∈L,a∈A) (Q : List V) : (select L (fun a => ∃ w∈Q,Bare E w a)).length ≤ total Q (fun w => hits E w A) := by
    have h1 : (select L (fun a => ∃ w∈Q,Bare E w a)).length ≤ total L (fun a => total Q (fun w => flag (Bare E w a))) := by
      rw [← total_flag];apply total_le;intro a _
      by_cases ex : ∃ w∈Q,Bare E w a
      · obtain ⟨w,hwQ,bwa⟩ := ex
        have fm := flag_mem (p := fun w => Bare E w a) hwQ bwa;simp only [flag,if_pos (show ∃ w∈Q,Bare E w a from ⟨w,hwQ,bwa⟩)];exact fm
      · simp [flag,ex]
    rw [total_swap] at h1
    refine Nat.le_trans h1 (total_le fun w _ => ?_)
    rw [total_flag];unfold hits;rw [total_flag]
    exact ((ndF ndL)).length_le_of_subset (by
      intro a ha;obtain ⟨aL,bwa⟩ := ms.1 ha
      exact ms.2 ⟨subL a aL,bwa⟩)
  have bound0 : 9 ≤ A0.length+nonexact E S X A+(select A (fun a => ¬ ∃ w∈X,Bare E w p0∧Bare E w a)).length+total (select H (fun w => Bare E w p0)) (fun w => hits E w A) := by
    have hsplit : A.length ≤ A0.length+nonexact E S X A+(select A (fun a => ¬ ∃ w∈X,Bare E w p0∧Bare E w a)).length+(select A (fun a => ∃ w∈select H (fun w => Bare E w p0),Bare E w a)).length := by
      have per (a : V) (_ : a∈A) : 1 ≤ flag (Full E S X a∧(∃ w∈X,Bare E w p0∧Bare E w a)∧∀ w∈H,Bare E w p0 → ¬ Bare E w a)+flag (¬ Full E S X a)+flag (¬ ∃ w∈X,Bare E w p0∧Bare E w a) +
          flag (∃ w∈select H (fun w => Bare E w p0),Bare E w a) := by
        by_cases f : Full E S X a
        · by_cases ex : ∃ w∈X,Bare E w p0∧Bare E w a
          · by_cases nh : ∀ w∈H,Bare E w p0 → ¬ Bare E w a
            · simp only [flag,if_pos (show Full E S X a∧(∃ w∈X,Bare E w p0∧Bare E w a)∧∀ w∈H,Bare E w p0 → ¬ Bare E w a from ⟨f,ex,nh⟩)];omega
            · push Not at nh
              obtain ⟨w,hwH,bwp,bwa⟩ := nh;have hmem : ∃ w∈select H (fun w => Bare E w p0),Bare E w a := ⟨w,ms.2 ⟨hwH,bwp⟩,bwa⟩;simp only [flag,if_pos hmem];omega
          · simp only [flag,if_pos ex];omega
        · simp only [flag,if_pos f];omega
      have sm := total_le (xs := A) per;rw [total_const,total_add,total_add,total_add,total_flag,total_flag,total_flag,total_flag] at sm;change A.length*1 ≤ A0.length+nonexact E S X A+_+_ at sm;omega
    have hc := hitCover A ndA (fun _ h => h) (select H (fun w => Bare E w p0));rw [C.nine] at hsplit;omega
  have boundR : ∀ r∈P_pure,A0.length ≤ (Ar r).length+(select A (fun a => ¬ ∃ w∈X,Bare E w r∧Bare E w a)).length+total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A) := by
    intro r _
    have hsplit : A0.length ≤ (Ar r).length+(select A0 (fun a => ¬ ∃ w∈X,Bare E w r∧Bare E w a)).length+(select A0 (fun a => ∃ w∈select H (fun w => Bare E w r∧¬ Bare E w p0),Bare E w a)).length := by
      have per (a : V) (ha : a∈A0) : 1 ≤ flag ((∃ w∈X,Bare E w r∧Bare E w a)∧∀ w∈H,Bare E w r → ¬ Bare E w a)+flag (¬ ∃ w∈X,Bare E w r∧Bare E w a) +
          flag (∃ w∈select H (fun w => Bare E w r∧¬ Bare E w p0),Bare E w a) := by
        by_cases ex : ∃ w∈X,Bare E w r∧Bare E w a
        · by_cases nh : ∀ w∈H,Bare E w r → ¬ Bare E w a
          · simp only [flag,if_pos (show (∃ w∈X,Bare E w r∧Bare E w a)∧∀ w∈H,Bare E w r → ¬ Bare E w a from ⟨ex,nh⟩)];omega
          · push Not at nh
            obtain ⟨w,hwH,bwr,bwa⟩ := nh;have notp0 : ¬ Bare E w p0 := fun bwp => (ms.1 ha).2.2.2 w hwH bwp bwa;have hmem : ∃ w∈select H (fun w => Bare E w r∧¬ Bare E w p0),Bare E w a := ⟨w,ms.2 ⟨hwH,bwr,notp0⟩,bwa⟩
            simp only [flag,if_pos hmem];omega
        · simp only [flag,if_pos ex];omega
      have sm := total_le (xs := A0) per;rw [total_const,total_add,total_add,total_flag,total_flag,total_flag] at sm;change A0.length*1 ≤ (Ar r).length+_+_ at sm;omega
    have missLe : (select A0 (fun a => ¬ ∃ w∈X,Bare E w r∧Bare E w a)).length ≤ (select A (fun a => ¬ ∃ w∈X,Bare E w r∧Bare E w a)).length := ((ndF ndA0)).length_le_of_subset (fun a ha =>
        ms.2 ⟨(ms.1 (ms.1 ha).1).1,(ms.1 ha).2⟩)
    have hc := hitCover A0 ndA0 (fun a ha => (ms.1 ha).1) (select H (fun w => Bare E w r∧¬ Bare E w p0));omega
  have heavySum : total (select H (fun w => Bare E w p0)) (fun w => hits E w A)+total (select P_pure (·≠p0)) (fun r =>
        total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)) ≤ excess E S X := by
    have bud : 2*total S (degreeGap13 E (v :: (S++X)))+5*(select P (fun p => ¬ Pure E p)).length+excess E S X+nonexact E S X A+2*inactive E S X P ≤ 7 := budget_74_d13 C
    have swapH : total (select P_pure (·≠p0)) (fun r =>
        total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)) =
        total H (fun w => flag (¬ Bare E w p0)*(select (select P_pure (·≠p0)) (Bare E w)).length*hits E w A) := by
      have h1 : total (select P_pure (·≠p0)) (fun r =>
          total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)) =
          total (select P_pure (·≠p0)) (fun r =>
            total H (fun w => flag (Bare E w r∧¬ Bare E w p0)*hits E w A)) := by
        apply total_eq;intro r _
        have ts := total_select H (fun w => Bare E w r∧¬ Bare E w p0) (fun w => flag (Bare E w r∧¬ Bare E w p0)*hits E w A) (fun w _ hn => by simp [flag,hn])
        rw [ts];apply total_eq;intro w hw;simp [flag,(ms.1 hw).2]
      rw [h1,total_swap];apply total_eq;intro w _
      by_cases bp0 : Bare E w p0
      · rw [show flag (¬ Bare E w p0)=0 by simp [flag,bp0],Nat.zero_mul,Nat.zero_mul]
        have z := total_eq (xs := select P_pure (·≠p0)) (f := fun r => flag (Bare E w r∧¬ Bare E w p0)*hits E w A) (g := fun _ => 0) (fun r _ => by simp [flag,bp0])
        rw [z,total_const,Nat.mul_zero]
      · rw [show flag (¬ Bare E w p0)=1 by simp [flag,bp0],Nat.one_mul]
        have eqF : total (select P_pure (·≠p0)) (fun r => flag (Bare E w r∧¬ Bare E w p0)*hits E w A)=total (select P_pure (·≠p0)) (fun r => hits E w A*flag (Bare E w r)) := by
          apply total_eq;intro r _;simp [flag,bp0]
        rw [eqF,total_scale,total_flag,Nat.mul_comm]
    have h0Eq : total (select H (fun w => Bare E w p0)) (fun w => hits E w A)=total H (fun w => flag (Bare E w p0)*hits E w A) := by
      have ts := total_select H (fun w => Bare E w p0) (fun w => flag (Bare E w p0)*hits E w A) (fun w _ hn => by simp [flag,hn])
      rw [ts];apply total_eq;intro w hw;simp [flag,(ms.1 hw).2]
    rw [h0Eq,swapH,← total_add]
    have perW (w : V) (hw : w∈H) : flag (Bare E w p0)*hits E w A+flag (¬ Bare E w p0)*(select (select P_pure (·≠p0)) (Bare E w)).length*hits E w A ≤ cost E S w - 4 := by
      obtain ⟨wX,c6⟩ := ms.1 hw
      have cLe11 : cost E S w ≤ 11 := by
        have wm := total_mem wX (fun x => cost E S x - 4);change cost E S w - 4 ≤ excess E S X at wm;omega
      have wh : 2*(hits E w A+hits E w P) ≤ cost E S w := weighted_hits (E := E) (A := A) (P := P) w;change 2*(hits E w A+hits E w P) ≤ cost E S w at wh
      by_cases bp0 : Bare E w p0
      · have hp1 : 1 ≤ hits E w P := flag_mem hp0P bp0
        simp only [flag,bp0,not_true_eq_false,↓reduceIte,Nat.one_mul,Nat.zero_mul,Nat.add_zero];omega
      · simp only [flag,bp0,not_false_eq_true,↓reduceIte,Nat.zero_mul,Nat.zero_add,Nat.one_mul]
        have hpSub : (select (select P_pure (·≠p0)) (Bare E w)).length ≤ hits E w P := by
          unfold hits;rw [total_flag];exact (((ndF ndPp)).sublist List.filter_sublist).length_le_of_subset (fun r hr => ms.2 ⟨(ms.1 (ms.1 (ms.1 hr).1).1).1,(ms.1 hr).2⟩)
        have hmul : (select (select P_pure (·≠p0)) (Bare E w)).length*hits E w A ≤ hits E w P*hits E w A := Nat.mul_le_mul_right _ hpSub
        have hP5 : hits E w P=0∨hits E w P=1∨hits E w P=2∨hits E w P=3∨hits E w P=4∨hits E w P=5 := by omega
        rcases hP5 with h | h | h | h | h | h <;> rw [h] at wh hmul <;> omega
    have sumH := total_le (xs := H) perW
    have leX : total H (fun w => cost E S w - 4) ≤ excess E S X := by
      have sp := total_split X (fun x => 6 ≤ cost E S x) (fun x => cost E S x - 4);change total H _+_=excess E S X at sp;omega
    omega
  exact ⟨tourney,bound0,boundR,heavySum⟩
private theorem pureSubGain (C : Center74_d13 E v A P X) {D : List V} {w : V}
    (ndD : D.Nodup) (twoD : 2 ≤ D.length) (subD : ∀ p∈D,p∈P∧Pure E p∧Active E (A++P) X p)
    (indepRep : ∀ p∈D,∀ q∈D,¬ E (rep E (A++P) X p) (rep E (A++P) X q))
    (hw : w∈X) (bareD : ∀ p∈D,Bare E w p) : 2*D.length+2 ≤ cost E (A++P) w := by
  classical
  let S := A++P;let z := rep E S X;let R := select S (fun s => s∉D);let W := w :: D.map z;apply Nat.le_of_not_gt;intro cheap;have subS : ∀ p∈D,p∈S := fun p hp => mR (subD p hp).1
  obtain ⟨lenR,wOK⟩ := regular_after_drops C.graph.irr C.graph.distinct ndD subS bareD (by omega);change R.length+D.length=S.length at lenR
  have info {p : V} (hp : p∈D) : z p∈X∧Bare E (z p) p∧Clear E (nbrs E S (z p)) (z p) p := by
    obtain ⟨pP,pPure,pAct⟩ := subD p hp;obtain ⟨out,pos⟩ := active_rep (mR pP) pAct;obtain ⟨edge,cl⟩ := (positive_iff (E := E) _ _ _).mp pos;exact ⟨out,pPure _ (ms.1 edge).2,cl⟩
  have ndMap : (D.map z).Nodup := by
    refine List.Nodup.map_on ?_ ndD
    intro p1 h1 p2 h2 eq
    apply byC;intro ne
    have b2 : Bare E (z p1) p2 := eq▸(info h2).2.1;exact (info h1).2.2.1 p2 (ms.2 ⟨subS p2 h2,b2.1⟩) (Ne.symm ne) b2
  have wNotMap : w∉D.map z := by
    intro hm
    obtain ⟨p,hp,eq⟩ := mem_map.1 hm
    obtain ⟨q,hq,ne⟩ : ∃ q∈D,q≠p := by
      apply byC;intro none
      have sub : D⊆[p] := fun a ha => by
        have : a=p := byC (fun n => none ⟨a,ha,n⟩);simp [this]
      have h := ndD.length_le_of_subset sub;simp at h;omega
    have bq : Bare E (z p) q := eq.symm▸bareD q hq;exact (info hp).2.2.1 q (ms.2 ⟨subS q hq,bq.1⟩) ne bq
  have keep {s : V} (hs : s∈R) : s∈S∧s∉D := ms.1 hs;have fresh {x : V} (hx : x∈X) : x∉R := fun h => C.graph.exterior x hx (keep h).1
  have ndWR : (W++R).Nodup := nodup_append.2 ⟨nodup_cons.2 ⟨wNotMap,ndMap⟩,(ndF C.graph.distinct),fun x hx y hy eq => by
        rcases mem_cons.mp hx with rfl | hx'
        · exact fresh hw (eq▸hy)
        · obtain ⟨p,hp,rfl⟩ := mem_map.1 hx'
          exact fresh (info hp).1 (eq▸hy)⟩
  have okW : ∀ x∈W,Eligible E R x := by
    intro x hx;rcases mem_cons.mp hx with rfl | hx'
    · exact wOK
    · obtain ⟨p,hp,rfl⟩ := mem_map.1 hx'
      exact eligible_subset (eligible_of_clear (info hp).2.2) (fun s hs => ms.2 ⟨(keep hs).1,fun eq => (keep hs).2 (eq▸hp)⟩)
  have indW : ∀ x∈W,∀ y∈W,¬ E x y := by
    intro x hx y hy
    rcases mem_cons.mp hx with rfl | hx' <;> rcases mem_cons.mp hy with rfl | hy'
    · exact C.graph.irr _
    · obtain ⟨q,hq,rfl⟩ := mem_map.1 hy'
      exact fun e => (bareD q hq).2 ⟨z q,e,C.graph.symm (info hq).2.1.1⟩
    · obtain ⟨p,hp,rfl⟩ := mem_map.1 hx'
      exact fun e => (bareD p hp).2 ⟨z p,C.graph.symm e,C.graph.symm (info hp).2.1.1⟩
    · obtain ⟨p,hp,rfl⟩ := mem_map.1 hx'
      obtain ⟨q,hq,rfl⟩ := mem_map.1 hy';exact indepRep p hp q hq
  have joined := appendIndependent (E := E) C.graph.symm C.graph.irr R W (free_subset C.graph.safe (fun _ h => (keep h).1)) okW indW;have lim : (W++R).length ≤ S.length := C.graph.cap _ ndWR joined
  simp only [W,length_append,length_cons,length_map] at lim;omega
private theorem pureSharedEsc (C : Center74_d13 E v A P X)
    {P_act : List V} (ndPa : P_act.Nodup) (subPa : ∀ p∈P_act,p∈P∧Pure E p∧Active E (A++P) X p)
    (indepRep : ∀ p∈P_act,∀ q∈P_act,¬ E (rep E (A++P) X p) (rep E (A++P) X q))
    {p : V} (hp : p∈P_act) :
    let S := A++P;let H2 := select X (fun w => 6 ≤ cost E S w∧2 ≤ (select P_act (Bare E w)).length)
    P_act.length ≤ (select H2 (fun w => Bare E w p)).length+degreeGap13 E (v :: (S++X)) p+2 := by
  classical
  let S := A++P;let world := v :: (S++X);let H2 := select X (fun w => 6 ≤ cost E S w∧2 ≤ (select P_act (Bare E w)).length);let Wp := select H2 (fun w => Bare E w p);let Np := nbrs E world p
  let NpX := select Np (·≠v);let R := select NpX (fun x => x∉Wp);let Q := select P_act (·≠p);have hpP := (subPa p hp).1;have hpPure := (subPa p hp).2.1;have ndNp : Np.Nodup := (ndF C.world)
  have vNp : v∈Np := ms.2 ⟨List.mem_cons_self ..,C.spokes p (mR hpP)⟩;have lenNpX : NpX.length+1=Np.length := select_omit_length ndNp vNp;have ndNpX : NpX.Nodup := (ndF ndNp)
  have spR := length_split NpX (fun x => x∈Wp);change (select NpX (fun x => x∈Wp)).length+R.length=NpX.length at spR
  have leWp : (select NpX (fun x => x∈Wp)).length ≤ Wp.length := ((ndF ndNpX)).length_le_of_subset (fun x hx => (ms.1 hx).2);have lenQ : Q.length+1=P_act.length := select_omit_length ndPa hp
  have infoR {x : V} (hx : x∈R) : x∈X∧Bare E x p∧x∉Wp := by
    obtain ⟨xNX,xNotW⟩ := ms.1 hx;obtain ⟨xN,xNotV⟩ := ms.1 xNX;obtain ⟨xW,px⟩ := ms.1 xN
    have xX : x∈X := by
      rcases mem_cons.mp xW with rfl | hSX
      · exact fE (xNotV rfl)
      · rcases mem_append.1 hSX with hS | hX
        · exact fE (pureIsoGen (graph13_of_d13 C) C.spokes
            (mR hpP) hS hpPure px)
        · exact hX
    exact ⟨xX,hpPure x (C.graph.symm px),xNotW⟩
  have ndQR : (Q++R).Nodup := nodup_append.2 ⟨(ndF ndPa),(ndF ndNpX),fun q hq x hx eq => C.graph.exterior x (infoR hx).1 (eq▸mR (subPa q (ms.1 hq).1).1)⟩
  have indQR : ∀ a∈Q++R,∀ b∈Q++R,¬ E a b := by
    intro a ha b hb ab
    rcases mem_append.1 ha with aQ | aR <;> rcases mem_append.1 hb with bQ | bR
    · have aPa := (ms.1 aQ).1
      have bPa := (ms.1 bQ).1;exact pureIsoGen (graph13_of_d13 C) C.spokes (mR (subPa a aPa).1) (mR (subPa b bPa).1) (subPa a aPa).2.1 ab
    · obtain ⟨aPa,ane⟩ := ms.1 aQ
      obtain ⟨bX,bbp,bNotW⟩ := infoR bR;have bba : Bare E b a := (subPa a aPa).2.1 b (C.graph.symm ab);let D := select P_act (Bare E b)
      have twoD : 2 ≤ D.length := by
        have sub2 : [p,a]⊆D := by
          intro t ht;simp only [mem_cons,not_mem_nil,or_false] at ht
          rcases ht with rfl | rfl
          · exact ms.2 ⟨hp,bbp⟩
          · exact ms.2 ⟨aPa,bba⟩
        exact (show [p,a].Nodup by simp [ane.symm]).length_le_of_subset sub2
      have c6 : 2*D.length+2 ≤ cost E S b := pureSubGain C ((ndF ndPa)) twoD (fun t ht => subPa t (ms.1 ht).1) (fun t ht u hu => indepRep t (ms.1 ht).1 u (ms.1 hu).1) bX (fun t ht => (ms.1 ht).2)
      exact bNotW (ms.2 ⟨ms.2 ⟨bX,by omega,twoD⟩,bbp⟩)
    · obtain ⟨bPa,bne⟩ := ms.1 bQ
      obtain ⟨aX,abp,aNotW⟩ := infoR aR;have aba : Bare E a b := (subPa b bPa).2.1 a ab;let D := select P_act (Bare E a)
      have twoD : 2 ≤ D.length := by
        have sub2 : [p,b]⊆D := by
          intro t ht;simp only [mem_cons,not_mem_nil,or_false] at ht
          rcases ht with rfl | rfl
          · exact ms.2 ⟨hp,abp⟩
          · exact ms.2 ⟨bPa,aba⟩
        exact (show [p,b].Nodup by simp [bne.symm]).length_le_of_subset sub2
      have c6 : 2*D.length+2 ≤ cost E S a := pureSubGain C ((ndF ndPa)) twoD (fun t ht => subPa t (ms.1 ht).1) (fun t ht u hu => indepRep t (ms.1 ht).1 u (ms.1 hu).1) aX (fun t ht => (ms.1 ht).2)
      exact aNotW (ms.2 ⟨ms.2 ⟨aX,by omega,twoD⟩,abp⟩)
    · exact (infoR aR).2.1.2 ⟨b,ab,C.graph.symm (infoR bR).2.1.1⟩
  have lim : (Q++R).length ≤ S.length := C.graph.cap _ ndQR (independentFree indQR);have slen : S.length=13 := by simp [S,C.nine,C.fourP]
  have deg : Np.length ≤ 13 := C.degree p (mR hpP);rw [length_append] at lim;change P_act.length ≤ Wp.length+(13 - Np.length)+2;omega
private theorem no_center74_d13 (C : Center74_d13 E v A P X) : False := by
  classical
  let S := A++P;let world := v :: (S++X);let gap := degreeGap13 E world;let H := select X (fun x => 6 ≤ cost E S x);let P_pure := select P (Pure E);let P_act := select P_pure (Active E S X)
  have bud : 2*total S gap+5*(select P (fun p => ¬ Pure E p)).length+excess E S X+nonexact E S X A+2*inactive E S X P ≤ 7 := budget_74_d13 C
  let A0Of : V → List V := fun p0 =>
    select A (fun a => Full E S X a∧(∃ w∈X,Bare E w p0∧Bare E w a)∧(∀ w∈H,Bare E w p0 → ¬ Bare E w a))
  let ArOf : V → V → List V := fun p0 r =>
    select (A0Of p0) (fun a => (∃ w∈X,Bare E w r∧Bare E w a)∧(∀ w∈H,Bare E w r → ¬ Bare E w a))
  have tournOf {p0 : V} (hp0P : p0∈P) (hp0Pure : Pure E p0) (hp0Act : Active E S X p0) : 2*total P_act (fun p => (ArOf p0 p).length)+total P_pure (fun r => (ArOf p0 r).length*((ArOf p0 r).length - 1)) ≤ 22*(A0Of p0).length ∧
      9 ≤ (A0Of p0).length+nonexact E S X A+(select A (fun a => ¬ ∃ w∈X,Bare E w p0∧Bare E w a)).length+total (select H (fun w => Bare E w p0)) (fun w => hits E w A) ∧
      (∀ r∈P_pure,(A0Of p0).length ≤ (ArOf p0 r).length+(select A (fun a => ¬ ∃ w∈X,Bare E w r∧Bare E w a)).length+total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)) ∧
      total (select H (fun w => Bare E w p0)) (fun w => hits E w A)+total (select P_pure (·≠p0)) (fun r =>
          total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)) ≤ excess E S X :=
    tournament_74_d13 C hp0P hp0Pure hp0Act
  have ndA : A.Nodup := (nodup_append.1 C.graph.distinct).1;have ndP : P.Nodup := (nodup_append.1 C.graph.distinct).2.1;have ndPp : P_pure.Nodup := (ndF ndP);have ndPa : P_act.Nodup := (ndF ndPp)
  have disjAP : ∀ a∈A,∀ p∈P,a≠p := (nodup_append.1 C.graph.distinct).2.2;have spPure := length_split P (Pure E);change P_pure.length+(select P (fun p => ¬ Pure E p)).length=P.length at spPure
  rw [C.fourP] at spPure;have impLe1 : (select P (fun p => ¬ Pure E p)).length ≤ 1 := by omega
  have inactGe : (select P_pure (fun p => ¬ Active E S X p)).length ≤ inactive E S X P := ((ndF ndPp)).length_le_of_subset (fun p hp =>
      ms.2 ⟨(ms.1 (ms.1 hp).1).1,(ms.1 hp).2⟩)
  have spAct := length_split P_pure (Active E S X);change P_act.length+(select P_pure (fun p => ¬ Active E S X p)).length=P_pure.length at spAct
  have missLe (r : V) (hr : r∈P_pure) : (select A (fun a => ¬ ∃ w∈X,Bare E w r∧Bare E w a)).length ≤ missingCap (gap r) := by
    have gr : gap r ≤ 3 := by
      have gm : gap r ≤ total S gap := total_mem (List.mem_append_right A (ms.1 hr).1) gap;omega
    exact pureMiss (graph13_of_d13 C) C.world C.spokes (mR (ms.1 hr).1) (ms.1 hr).2 ndA (fun a ha => mL ha) C.coreSpoke gr
  by_cases himp : (select P (fun p => ¬ Pure E p)).length=1
  · have pp3 : P_pure.length=3 := by omega
    have paPos : 2 ≤ P_act.length := by omega
    obtain ⟨p0,hp0Pa⟩ := List.length_pos_iff_exists_mem.mp (show 0 < P_act.length by omega)
    obtain ⟨hp0Pp,hp0Act⟩ := ms.1 hp0Pa;obtain ⟨hp0P,hp0Pure⟩ := ms.1 hp0Pp;obtain ⟨htourn,hb0,hbR,hHsum⟩ := tournOf hp0P hp0Pure hp0Act;let A0 := A0Of p0;let Ar := ArOf p0
    change 2*total P_act (fun p => (Ar p).length)+total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) ≤ 22*A0.length at htourn;change 9 ≤ A0.length+_+_+_ at hb0
    change ∀ r∈P_pure,A0.length ≤ (Ar r).length+_+_ at hbR
    have hAr0 : (Ar p0).length=A0.length := by
      have eq : Ar p0=A0 := by
        unfold Ar A0 ArOf A0Of select;rw [filter_filter];apply filter_congr
        intro a _;by_cases h1 : Full E S X a <;>
          by_cases h2 : ∃ w∈X,Bare E w p0∧Bare E w a <;>
          by_cases h3 : ∀ w∈H,Bare E w p0 → ¬ Bare E w a <;> simp [h1,h2,h3]
      rw [eq]
    have hA0le9 : A0.length ≤ 9 := Nat.le_trans (length_filter_le (l := A) _) (by rw [C.nine]);let Q := select P_pure (·≠p0);have ndQ : Q.Nodup := (ndF ndPp)
    have lenQ : Q.length=2 := by
      have := select_omit_length ndPp hp0Pp;change Q.length+1=P_pure.length at this;omega
    have permPp : P_pure.Perm (p0 :: Q) := (perm_ext_iff_of_nodup ndPp (nodup_cons.2 ⟨fun h => (mem_select (p := (·≠p0))).mp h |>.2 rfl,ndQ⟩)).mpr (fun x => by
        simp only [mem_cons,mem_select];by_cases eq : x=p0 <;> simp [eq,hp0Pp])
    have sumTot (f : V → Nat) : total P_pure f=f p0+total Q f := by
      have := (permPp.map f).sum_eq;simpa [total] using this
    match eqQ : Q with
    | [r1,r2] =>
      have hr1 : r1∈P_pure := (ms.1 (show r1∈Q by simp [eqQ])).1
      have hr2 : r2∈P_pure := (ms.1 (show r2∈Q by simp [eqQ])).1
      have gapP : gap p0+gap r1+gap r2 ≤ total S gap := by
        have sPp := sumTot gap;simp only [total_cons,total_nil,Nat.add_zero] at sPp
        have leS : total P_pure gap ≤ total S gap := by
          have sp := total_split P (Pure E) gap;have ap : total S gap=total A gap+total P gap := total_append A P gap;change total P_pure gap+_=total P gap at sp;omega
        omega
      have m0 := missLe p0 hp0Pp;have m1 := missLe r1 hr1;have m2 := missLe r2 hr2
      have mcSum : missingCap (gap p0)+missingCap (gap r1)+missingCap (gap r2) ≤ 2*(gap p0+gap r1+gap r2) := by
        have h01 : gap p0 ≤ 1∧gap r1 ≤ 1∧gap r2 ≤ 1 := by omega
        rcases (show gap p0=0∨gap p0=1 by omega) with g0 | g0 <;>
        rcases (show gap r1=0∨gap r1=1 by omega) with g1 | g1 <;>
        rcases (show gap r2=0∨gap r2=1 by omega) with g2 | g2 <;>
        (rw [g0,g1,g2];simp [missingCap])
      have b1 := hbR r1 hr1;have b2 := hbR r2 hr2;rw [show select P_pure (·≠p0)=[r1,r2] from eqQ] at hHsum;simp only [total_cons,total_nil,Nat.add_zero] at hHsum
      have quadSum := sumTot (fun r => (Ar r).length*((Ar r).length - 1));simp only [total_cons,total_nil,Nat.add_zero,hAr0] at quadSum;have k0 := A0.length;have k1 := (Ar r1).length;have k2 := (Ar r2).length
      have hArLe (r : V) : (Ar r).length ≤ A0.length := length_filter_le ..;have q1 := quad_drop (hArLe r1);have q2 := quad_drop (hArLe r2)
      by_cases hin0 : inactive E S X P=0
      · have permPa : P_act.Perm P_pure := (perm_ext_iff_of_nodup ndPa ndPp).mpr (fun r => by
          simp only [P_act,mem_select,and_iff_left_iff_imp]
          intro hrPp;apply byC;intro off
          have pos := length_pos_of_mem (ms.2 ⟨(ms.1 hrPp).1,off⟩ : r∈select P (fun q => ¬ Active E S X q));change 0 < inactive E S X P at pos;omega)
        have actSum : total P_act (fun p => (Ar p).length)=A0.length+(Ar r1).length+(Ar r2).length := by
          have e1 := (permPa.map (fun p => (Ar p).length)).sum_eq;have e2 := sumTot (fun p => (Ar p).length);simp only [total_cons,total_nil,Nat.add_zero,hAr0] at e2;change total P_act _=total P_pure _ at e1;omega
        rw [actSum,quadSum] at htourn
        have hsumL : (9 - A0.length)+(A0.length - (Ar r1).length)+(A0.length - (Ar r2).length) ≤ 2 := by
          omega
        have hk0 : A0.length=7∨A0.length=8∨A0.length=9 := by omega
        rcases hk0 with hk | hk | hk <;> rw [hk] at htourn q1 q2 hsumL <;> omega
      · have gap0 : gap p0=0∧gap r1=0∧gap r2=0 := by omega
        have exc0 : excess E S X=0 := by omega
        have na0 : nonexact E S X A=0 := by omega
        have k0_9 : A0.length=9 := by
          simp only [gap0.1,missingCap,↓reduceIte] at m0;omega
        have k1_9 : (Ar r1).length=9 := by
          simp only [gap0.2.1,missingCap,↓reduceIte] at m1;have := hArLe r1;omega
        have k2_9 : (Ar r2).length=9 := by
          simp only [gap0.2.2,missingCap,↓reduceIte] at m2;have := hArLe r2;omega
        have act2 : 2*9 ≤ total P_act (fun p => (Ar p).length) := by
          have all9 : ∀ p∈P_act,9 ≤ (Ar p).length := by
            intro p hp
            have hpp := permPp.mem_iff.mp (ms.1 hp).1;simp only [mem_cons,not_mem_nil,or_false] at hpp
            rcases hpp with rfl | rfl | rfl <;> omega
          have sm := total_le (xs := P_act) all9;rw [total_const] at sm;omega
        rw [quadSum,k0_9,k1_9,k2_9] at htourn;omega
    | [] | [_] | _ :: _ :: _ :: _ => simp at lenQ
  have imp0 : (select P (fun p => ¬ Pure E p)).length=0 := by omega
  have allPure : ∀ p∈P,Pure E p := by
    intro p hp;apply byC;intro np
    have pos := length_pos_of_mem (ms.2 ⟨hp,np⟩ : p∈select P (fun q => ¬ Pure E q));omega
  have eqPp : P_pure=P := by
    unfold P_pure select;rw [filter_eq_self];intro p hp;simp [allPure p hp]
  have pp4 : P_pure.length=4 := by rw [eqPp,C.fourP]
  have paEq : P_act.length+inactive E S X P=4 := by
    have h1 : select P_pure (fun p => ¬ Active E S X p)=select P (fun p => ¬ Active E S X p) := by rw [eqPp]
    rw [h1] at spAct;change P_act.length+inactive E S X P=P_pure.length at spAct;omega
  have mPos : 1 ≤ P_act.length := by omega
  have common_core_indep (hTotMiss : nonexact E S X A+total P_act (fun p => (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length)+total (select H (fun w => ∃ p∈P_act,Bare E w p)) (fun w => hits E w A) < 9) :
      ∀ p∈P_act,∀ q∈P_act,¬ E (rep E S X p) (rep E S X q) := by
    let Hact := select H (fun w => ∃ p∈P_act,Bare E w p)
    have hcov : A.length ≤ (select A (fun a => Full E S X a∧(∀ p∈P_act,∃ w∈X,Bare E w p∧Bare E w a)∧(∀ w∈Hact,¬ Bare E w a))).length+nonexact E S X A +
        total P_act (fun p => (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length) +
        total Hact (fun w => hits E w A) := by
      have per (a : V) (_ : a∈A) : 1 ≤ flag (Full E S X a∧(∀ p∈P_act,∃ w∈X,Bare E w p∧Bare E w a)∧∀ w∈Hact,¬ Bare E w a)+flag (¬ Full E S X a)+total P_act (fun p => flag (¬ ∃ w∈X,Bare E w p∧Bare E w a)) +
          total Hact (fun w => flag (Bare E w a)) := by
        by_cases f : Full E S X a
        · by_cases allEx : ∀ p∈P_act,∃ w∈X,Bare E w p∧Bare E w a
          · by_cases noH : ∀ w∈Hact,¬ Bare E w a
            · simp only [flag,if_pos (show Full E S X a∧(∀ p∈P_act,∃ w∈X,Bare E w p∧Bare E w a)∧∀ w∈Hact,¬ Bare E w a from ⟨f,allEx,noH⟩)];omega
            · push Not at noH;obtain ⟨w,hw,bwa⟩ := noH
              have fm := flag_mem (p := fun w => Bare E w a) hw bwa;omega
          · push Not at allEx;obtain ⟨p,hp,noW⟩ := allEx
            have noW' : ¬ ∃ w∈X,Bare E w p∧Bare E w a := fun ⟨w,hw,b1,b2⟩ => noW w hw b1 b2;have fm := flag_mem (p := fun p => ¬ ∃ w∈X,Bare E w p∧Bare E w a) hp noW';omega
        · simp only [flag,if_pos f];omega
      have sm := total_le (xs := A) per;rw [total_const,total_add,total_add,total_add,total_flag,total_flag,total_swap A P_act,total_swap A Hact] at sm
      have eq1 : total P_act (fun p => total A (fun a => flag (¬ ∃ w∈X,Bare E w p∧Bare E w a)))=total P_act (fun p => (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length) := total_eq (fun p _ => total_flag A _)
      have eq2 : total Hact (fun w => total A (fun a => flag (Bare E w a)))=total Hact (fun w => hits E w A) := rfl;rw [eq1,eq2] at sm;simpa [nonexact] using sm
    rw [C.nine] at hcov;let Good := select A (fun a => Full E S X a∧(∀ p∈P_act,∃ w∈X,Bare E w p∧Bare E w a)∧(∀ w∈Hact,¬ Bare E w a))
    change 9 ≤ Good.length+nonexact E S X A+_+total Hact (fun w => hits E w A) at hcov;change nonexact E S X A+_+total Hact (fun w => hits E w A) < 9 at hTotMiss;have hGoodPos : 0 < Good.length := by omega
    obtain ⟨aStar,haSel⟩ := List.length_pos_iff_exists_mem.mp hGoodPos;obtain ⟨haA,fStar,allEx,noH⟩ := ms.1 haSel
    have reachesStar {p : V} (hp : p∈P_act) : Reaches E S X (rep E S X p) aStar := by
      obtain ⟨w,hwX,bwp,bwa⟩ := allEx p hp
      have cw : cost E S w ≤ 5 := Nat.le_of_not_gt (fun hi =>
        noH w (ms.2 ⟨ms.2 ⟨hwX,hi⟩,p,hp,bwp⟩) bwa)
      apply byC;intro miss
      have pP := (ms.1 (ms.1 hp).1).1;have hi : 6 ≤ cost E S w := miss_requires_heavy C.graph (mR pP) (mL haA) (disjAP aStar haA p pP).symm (allPure p pP) (ms.1 hp).2 fStar hwX bwp bwa miss;omega
    exact fun p hp q hq e => (reachesStar hp).2.2 ⟨rep E S X q,e,C.graph.symm (reachesStar hq).2.1⟩
  have hact_le_exc : total (select H (fun w => ∃ p∈P_act,Bare E w p)) (fun w => hits E w A) ≤ excess E S X := by
    have per (w : V) (hw : w∈select H (fun w => ∃ p∈P_act,Bare E w p)) : hits E w A ≤ cost E S w - 4 := by
      obtain ⟨wH,p,hp,bwp⟩ := ms.1 hw;have c6 := (ms.1 wH).2;have hp1 : 1 ≤ hits E w P := flag_mem (ms.1 (ms.1 hp).1).1 bwp
      have wh : 2*(hits E w A+hits E w P) ≤ cost E S w := weighted_hits (E := E) (A := A) (P := P) w;omega
    have sm := total_le (xs := select H (fun w => ∃ p∈P_act,Bare E w p)) per
    have leH : total (select H (fun w => ∃ p∈P_act,Bare E w p)) (fun w => cost E S w - 4) ≤ excess E S X := by
      have sp1 := total_split H (fun w => ∃ p∈P_act,Bare E w p) (fun w => cost E S w - 4);have sp2 := total_split X (fun x => 6 ≤ cost E S x) (fun x => cost E S x - 4);change total (select H _) _+_=total H _ at sp1
      change total H _+_=excess E S X at sp2;omega
    omega
  by_cases hm2 : P_act.length ≤ 2
  · obtain ⟨p0,hp0Pa⟩ := List.length_pos_iff_exists_mem.mp (show 0 < P_act.length by omega)
    obtain ⟨hp0Pp,hp0Act⟩ := ms.1 hp0Pa;obtain ⟨hp0P,hp0Pure⟩ := ms.1 hp0Pp;obtain ⟨htourn,hb0,hbR,hHsum⟩ := tournOf hp0P hp0Pure hp0Act;let A0 := A0Of p0;let Ar := ArOf p0
    change 2*total P_act (fun p => (Ar p).length)+total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) ≤ 22*A0.length at htourn;change 9 ≤ A0.length+_+_+_ at hb0
    change ∀ r∈P_pure,A0.length ≤ (Ar r).length+_+_ at hbR
    have hAr0 : (Ar p0).length=A0.length := by
      have eq : Ar p0=A0 := by
        unfold Ar A0 ArOf A0Of select;rw [filter_filter];apply filter_congr
        intro a _;by_cases h1 : Full E S X a <;>
          by_cases h2 : ∃ w∈X,Bare E w p0∧Bare E w a <;>
          by_cases h3 : ∀ w∈H,Bare E w p0 → ¬ Bare E w a <;> simp [h1,h2,h3]
      rw [eq]
    have hA0le9 : A0.length ≤ 9 := Nat.le_trans (length_filter_le (l := A) _) (by rw [C.nine]);let Q := select P_pure (·≠p0);have ndQ : Q.Nodup := (ndF ndPp)
    have lenQ : Q.length=3 := by
      have := select_omit_length ndPp hp0Pp;change Q.length+1=P_pure.length at this;omega
    have permPp : P_pure.Perm (p0 :: Q) := (perm_ext_iff_of_nodup ndPp (nodup_cons.2 ⟨fun h => (mem_select (p := (·≠p0))).mp h |>.2 rfl,ndQ⟩)).mpr (fun x => by
        simp only [mem_cons,mem_select];by_cases eq : x=p0 <;> simp [eq,hp0Pp])
    have sumTot (f : V → Nat) : total P_pure f=f p0+total Q f := by
      have := (permPp.map f).sum_eq;simpa [total] using this
    match eqQ : Q with
    | [r1,r2,r3] =>
      have hr1 : r1∈P_pure := (ms.1 (show r1∈Q by simp [eqQ])).1
      have hr2 : r2∈P_pure := (ms.1 (show r2∈Q by simp [eqQ])).1
      have hr3 : r3∈P_pure := (ms.1 (show r3∈Q by simp [eqQ])).1
      have gapSum : gap p0+gap r1+gap r2+gap r3 ≤ total S gap := by
        have sPp := sumTot gap;simp only [total_cons,total_nil,Nat.add_zero] at sPp;have ap : total S gap=total A gap+total P gap := total_append A P gap;rw [← eqPp] at ap;omega
      have mcSum : missingCap (gap p0)+missingCap (gap r1)+missingCap (gap r2)+missingCap (gap r3) ≤ 2*total S gap := by
        have h1 : total S gap ≤ 1 := by omega
        rcases (show gap p0=0∨gap p0=1 by omega) with g0 | g0 <;>
        rcases (show gap r1=0∨gap r1=1 by omega) with g1 | g1 <;>
        rcases (show gap r2=0∨gap r2=1 by omega) with g2 | g2 <;>
        rcases (show gap r3=0∨gap r3=1 by omega) with g3 | g3 <;>
        (rw [g0,g1,g2,g3];simp [missingCap];try omega)
      have m0 := missLe p0 hp0Pp;have m1 := missLe r1 hr1;have m2 := missLe r2 hr2;have m3 := missLe r3 hr3;have b1 := hbR r1 hr1;have b2 := hbR r2 hr2;have b3 := hbR r3 hr3
      rw [show select P_pure (·≠p0)=[r1,r2,r3] from eqQ] at hHsum;simp only [total_cons,total_nil,Nat.add_zero] at hHsum;have quadSum := sumTot (fun r => (Ar r).length*((Ar r).length - 1))
      simp only [total_cons,total_nil,Nat.add_zero,hAr0] at quadSum;have hArLe (r : V) : (Ar r).length ≤ A0.length := length_filter_le ..
      have q1 := quad_drop (hArLe r1);have q2 := quad_drop (hArLe r2);have q3 := quad_drop (hArLe r3)
      by_cases hm1 : P_act.length=1
      ·
        have actGe : A0.length ≤ total P_act (fun p => (Ar p).length) := by
          have := total_mem hp0Pa (fun p => (Ar p).length);omega
        rw [quadSum] at htourn;have hsumL : (9 - A0.length)+(A0.length - (Ar r1).length)+(A0.length - (Ar r2).length)+(A0.length - (Ar r3).length) ≤ 1 := by omega
        have hk0 : A0.length=8∨A0.length=9 := by omega
        rcases hk0 with hk | hk <;> rw [hk] at htourn q1 q2 q3 hsumL actGe <;> omega
      ·
        have h2 : P_act.length=2 := by omega
        let PaQ := select P_act (·≠p0)
        have lenPaQ : PaQ.length=1 := by
          have := select_omit_length ndPa hp0Pa;change PaQ.length+1=P_act.length at this;omega
        obtain ⟨p1,hp1Sel⟩ := List.length_pos_iff_exists_mem.mp (show 0 < PaQ.length by omega)
        obtain ⟨hp1Pa,hp1ne⟩ := ms.1 hp1Sel
        have permPa2 : P_act.Perm [p0,p1] := by
          refine (perm_ext_iff_of_nodup ndPa (by simp [hp1ne.symm])).mpr (fun x => ?_)
          constructor
          · intro hx
            by_cases eq : x=p0
            · simp [eq]
            · have eq1 := of_short (xs := PaQ) (by omega) (ms.2 ⟨hx,eq⟩) hp1Sel
              simp [eq1]
          · intro hx;simp only [mem_cons,not_mem_nil,or_false] at hx
            rcases hx with rfl | rfl <;> assumption
        have actEq : total P_act (fun p => (Ar p).length)=A0.length+(Ar p1).length := by
          have := (permPa2.map (fun p => (Ar p).length)).sum_eq;simpa [total,hAr0] using this
        have p1Q : p1∈Q := ms.2 ⟨(ms.1 hp1Pa).1,hp1ne⟩;rw [eqQ] at p1Q;simp only [mem_cons,not_mem_nil,or_false] at p1Q
        have p1Min : A0.length - (Ar p1).length ≤ (A0.length - (Ar r1).length)+(A0.length - (Ar r2).length)+(A0.length - (Ar r3).length) := by
          rcases p1Q with rfl | rfl | rfl <;> omega
        rw [actEq,quadSum] at htourn;have hsumL : (9 - A0.length)+(A0.length - (Ar r1).length)+(A0.length - (Ar r2).length)+(A0.length - (Ar r3).length) ≤ 3 := by omega
        have hk0 : A0.length=6∨A0.length=7∨A0.length=8∨A0.length=9 := by omega
        rcases hk0 with hk | hk | hk | hk <;> rw [hk] at htourn q1 q2 q3 hsumL p1Min <;> omega
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at lenQ
  let H2 := select X (fun w => 6 ≤ cost E S w∧2 ≤ (select P_act (Bare E w)).length)
  have gain_escape (indep : ∀ p∈P_act,∀ q∈P_act,¬ E (rep E S X p) (rep E S X q)) : P_act.length*(P_act.length - 2) ≤ total H2 (fun w => (select P_act (Bare E w)).length)+total P_act gap ∧
      total H2 (fun w => 2*(select P_act (Bare E w)).length - 2) ≤ excess E S X := by
    have escPer (p : V) (hp : p∈P_act) : P_act.length - 2 ≤ (select H2 (fun w => Bare E w p)).length+gap p := by
      have h : P_act.length ≤ (select H2 (fun w => Bare E w p)).length+gap p+2 := pureSharedEsc C ndPa (fun q hq => ⟨(ms.1 (ms.1 hq).1).1,(ms.1 (ms.1 hq).1).2,(ms.1 hq).2⟩) indep hp;omega
    have sumEsc := total_le (xs := P_act) escPer;rw [total_const,total_add] at sumEsc
    have swH2 : total P_act (fun p => (select H2 (fun w => Bare E w p)).length)=total H2 (fun w => (select P_act (Bare E w)).length) := by
      have h1 : total P_act (fun p => (select H2 (fun w => Bare E w p)).length)=total P_act (fun p => total H2 (fun w => flag (Bare E w p))) := total_eq (fun p _ => (total_flag H2 _).symm);rw [h1,total_swap]
      exact total_eq (fun w _ => total_flag P_act (Bare E w))
    rw [swH2] at sumEsc
    have gainPer (w : V) (hw : w∈H2) : 2*(select P_act (Bare E w)).length - 2 ≤ cost E S w - 4 := by
      obtain ⟨wX,_,twoD⟩ := ms.1 hw
      have h : 2*(select P_act (Bare E w)).length+2 ≤ cost E S w := pureSubGain C ((ndF ndPa)) twoD (fun q hq => ⟨(ms.1 (ms.1 (ms.1 hq).1).1).1,(ms.1 (ms.1 (ms.1 hq).1).1).2,(ms.1 (ms.1 hq).1).2⟩)
          (fun q hq r hr => indep q (ms.1 hq).1 r (ms.1 hr).1)
          wX (fun q hq => (ms.1 hq).2)
      omega
    have sumGain := total_le (xs := H2) gainPer
    have leX : total H2 (fun w => cost E S w - 4) ≤ excess E S X := by
      have sp := total_split X (fun w => 6 ≤ cost E S w∧2 ≤ (select P_act (Bare E w)).length) (fun w => cost E S w - 4);change total H2 _+_=excess E S X at sp;omega
    exact ⟨sumEsc,by omega⟩
  by_cases hm4 : P_act.length=4
  · by_cases hg2 : total S gap ≤ 2
    ·
      have missSum : total P_act (fun p => (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length) ≤ 2*total S gap+1 := by
        have h1 : total P_act (fun p => (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length) ≤ total P_act (fun p => 2*gap p+flag (gap p=2)) := total_le (fun p hp => Nat.le_trans (missLe p (ms.1 hp).1)
            (missCapLe2 (gap p) (by
              have : gap p ≤ total S gap := total_mem (List.mem_append_right A (ms.1 (ms.1 hp).1).1) gap;omega)))
        rw [total_add,total_scale,total_flag] at h1
        have leS : total P_act gap ≤ total S gap := by
          have sp := total_split P_pure (Active E S X) gap;have ap : total S gap=total A gap+total P gap := total_append A P gap;rw [← eqPp] at ap;change total P_act gap+_=total P_pure gap at sp;omega
        have atMost1 : (select P_act (fun p => gap p=2)).length ≤ 1 := by
          apply Nat.le_of_not_gt;intro big
          have sm := total_le (xs := select P_act (fun p => gap p=2)) (f := fun _ => 2) (g := gap) (fun p hp => by have := (ms.1 hp).2;omega)
          rw [total_const] at sm
          have lePa : total (select P_act (fun p => gap p=2)) gap ≤ total P_act gap := by
            have sp := total_split P_act (fun p => gap p=2) gap;omega
          omega
        omega
      have indep := common_core_indep (by omega);obtain ⟨hEsc,hGain⟩ := gain_escape indep
      have dLe : total H2 (fun w => (select P_act (Bare E w)).length) ≤ total H2 (fun w => 2*(select P_act (Bare E w)).length - 2) := total_le (fun w hw => by have := (ms.1 hw).2.2;omega)
      have leS : total P_act gap ≤ total S gap := by
        have sp := total_split P_pure (Active E S X) gap;have ap : total S gap=total A gap+total P gap := total_append A P gap;rw [← eqPp] at ap;change total P_act gap+_=total P_pure gap at sp;omega
      rw [hm4] at hEsc;omega
    ·
      have hg3 : total S gap=3 := by omega
      have hExcLe1 : excess E S X ≤ 1 := by omega
      have hNaLe1 : nonexact E S X A ≤ 1 := by omega
      have hHempty : H=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr;intro w hw
        have wm := total_mem (ms.1 hw).1 (fun x => cost E S x - 4);have c6 := (ms.1 hw).2;change cost E S w - 4 ≤ excess E S X at wm;omega
      have exG0 : ∃ p0∈P_act,gap p0=0 := by
        apply byC;intro none
        have all1 : ∀ p∈P_act,1 ≤ gap p := fun p hp =>
          Nat.pos_of_ne_zero (fun z => none ⟨p,hp,z⟩)
        have sm := total_le (xs := P_act) all1;rw [total_const,hm4] at sm
        have leS : total P_act gap ≤ total S gap := by
          have sp := total_split P_pure (Active E S X) gap;have ap : total S gap=total A gap+total P gap := total_append A P gap;rw [← eqPp] at ap;change total P_act gap+_=total P_pure gap at sp;omega
        omega
      obtain ⟨p0,hp0Pa,hg0⟩ := exG0;obtain ⟨hp0Pp,hp0Act⟩ := ms.1 hp0Pa;obtain ⟨hp0P,hp0Pure⟩ := ms.1 hp0Pp;obtain ⟨htourn,hb0,hbR,_⟩ := tournOf hp0P hp0Pure hp0Act;let A0 := A0Of p0;let Ar := ArOf p0
      change 2*total P_act (fun p => (Ar p).length)+total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) ≤ 22*A0.length at htourn;change 9 ≤ A0.length+_+_+_ at hb0
      change ∀ r∈P_pure,A0.length ≤ (Ar r).length+_+_ at hbR
      have hAr0 : (Ar p0).length=A0.length := by
        have eq : Ar p0=A0 := by
          unfold Ar A0 ArOf A0Of select;rw [filter_filter];apply filter_congr
          intro a _;by_cases h1 : Full E S X a <;>
            by_cases h2 : ∃ w∈X,Bare E w p0∧Bare E w a <;>
            by_cases h3 : ∀ w∈H,Bare E w p0 → ¬ Bare E w a <;> simp [h1,h2,h3]
        rw [eq]
      have hA0le9 : A0.length ≤ 9 := Nat.le_trans (length_filter_le (l := A) _) (by rw [C.nine]);have m0 := missLe p0 hp0Pp;rw [hg0] at m0;simp only [missingCap,↓reduceIte] at m0
      have h0Zero : total (select H (fun w => Bare E w p0)) (fun w => hits E w A)=0 := by
        simp [hHempty,select]
      have k0Ge8 : 8 ≤ A0.length := by omega
      let Q := select P_pure (·≠p0);have ndQ : Q.Nodup := (ndF ndPp)
      have lenQ : Q.length=3 := by
        have := select_omit_length ndPp hp0Pp;change Q.length+1=P_pure.length at this;omega
      have permPp : P_pure.Perm (p0 :: Q) := (perm_ext_iff_of_nodup ndPp (nodup_cons.2 ⟨fun h => (mem_select (p := (·≠p0))).mp h |>.2 rfl,ndQ⟩)).mpr (fun x => by
          simp only [mem_cons,mem_select];by_cases eq : x=p0 <;> simp [eq,hp0Pp])
      have permPa : P_act.Perm P_pure := (perm_ext_iff_of_nodup ndPa ndPp).mpr (fun r => by
        simp only [P_act,mem_select,and_iff_left_iff_imp];intro hr;apply byC;intro off;have pos := length_pos_of_mem (ms.2 ⟨(ms.1 hr).1,off⟩ : r∈select P (fun q => ¬ Active E S X q))
        change 0 < inactive E S X P at pos;omega)
      have sumTot (f : V → Nat) : total P_pure f=f p0+total Q f := by
        have := (permPp.map f).sum_eq;simpa [total] using this
      have actEq : total P_act (fun p => (Ar p).length)=total P_pure (fun p => (Ar p).length) := (permPa.map _).sum_eq;rw [actEq] at htourn
      match eqQ : Q with
      | [r1,r2,r3] =>
        have hr1 := (ms.1 (show r1∈Q by simp [eqQ])).1
        have hr2 := (ms.1 (show r2∈Q by simp [eqQ])).1
        have hr3 := (ms.1 (show r3∈Q by simp [eqQ])).1
        have hZeroR (r : V) : total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)=0 := by
          simp [hHempty,select]
        have b1 := hbR r1 hr1;have b2 := hbR r2 hr2;have b3 := hbR r3 hr3;rw [hZeroR r1] at b1;rw [hZeroR r2] at b2;rw [hZeroR r3] at b3;have m1 := missLe r1 hr1;have m2 := missLe r2 hr2;have m3 := missLe r3 hr3
        have gSum : gap r1+gap r2+gap r3 ≤ 3 := by
          have sPp := sumTot gap;simp only [total_cons,total_nil,Nat.add_zero] at sPp;have ap : total S gap=total A gap+total P gap := total_append A P gap;rw [← eqPp] at ap;omega
        have sAct := sumTot (fun p => (Ar p).length);have sQuad := sumTot (fun r => (Ar r).length*((Ar r).length - 1));simp only [total_cons,total_nil,Nat.add_zero,hAr0] at sAct sQuad;rw [sAct,sQuad] at htourn
        have kMono {a b : Nat} (h : a ≤ b) : a*(a - 1) ≤ b*(b - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
        have hlt := arith_d13_g3 ⟨A0.length,by omega⟩ ⟨gap r1,by omega⟩ ⟨gap r2,by omega⟩ ⟨gap r3,by omega⟩ k0Ge8 gSum;dsimp only at hlt
        have q1' := kMono (show A0.length - missingCap (gap r1) ≤ (Ar r1).length by omega)
        have q2' := kMono (show A0.length - missingCap (gap r2) ≤ (Ar r2).length by omega)
        have q3' := kMono (show A0.length - missingCap (gap r3) ≤ (Ar r3).length by omega)
        omega
      | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at lenQ
  have hm3 : P_act.length=3 := by omega
  have hgLe2 : total S gap ≤ 2 := by omega
  have missSum3 : total P_act (fun p => (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length) ≤ 2*total S gap+1 := by
    have h1 : total P_act (fun p => (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length) ≤ total P_act (fun p => 2*gap p+flag (gap p=2)) := total_le (fun p hp => Nat.le_trans (missLe p (ms.1 hp).1)
        (missCapLe2 (gap p) (by
          have : gap p ≤ total S gap := total_mem (List.mem_append_right A (ms.1 (ms.1 hp).1).1) gap;omega)))
    rw [total_add,total_scale,total_flag] at h1
    have leS : total P_act gap ≤ total S gap := by
      have sp := total_split P_pure (Active E S X) gap;have ap : total S gap=total A gap+total P gap := total_append A P gap;rw [← eqPp] at ap;change total P_act gap+_=total P_pure gap at sp;omega
    have atMost1 : (select P_act (fun p => gap p=2)).length ≤ 1 := by
      apply Nat.le_of_not_gt;intro big
      have sm := total_le (xs := select P_act (fun p => gap p=2)) (f := fun _ => 2) (g := gap) (fun p hp => by have := (ms.1 hp).2;omega)
      rw [total_const] at sm
      have lePa : total (select P_act (fun p => gap p=2)) gap ≤ total P_act gap := by
        have sp := total_split P_act (fun p => gap p=2) gap;omega
      omega
    omega
  have indep3 := common_core_indep (by omega);obtain ⟨hEsc,hGain⟩ := gain_escape indep3;rw [hm3] at hEsc
  have leS3 : total P_act gap ≤ total S gap := by
    have sp := total_split P_pure (Active E S X) gap;have ap : total S gap=total A gap+total P gap := total_append A P gap;rw [← eqPp] at ap;change total P_act gap+_=total P_pure gap at sp;omega
  have dLe3 : total H2 (fun w => (select P_act (Bare E w)).length) ≤ total H2 (fun w => 2*(select P_act (Bare E w)).length - 2) := total_le (fun w hw => by have := (ms.1 hw).2.2;omega)
  have hgLe1 : total S gap ≤ 1 := by
    apply Nat.le_of_not_gt;intro g2
    have hH2nil : H2=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr;intro w hw
      have wm := total_mem (ms.1 hw).1 (fun x => cost E S x - 4);have c6 := (ms.1 hw).2.1;change cost E S w - 4 ≤ excess E S X at wm;omega
    rw [hH2nil] at hEsc;simp at hEsc;omega
  have ndH : H.Nodup := (ndF C.graph.distinctOutside)
  have hCountH : 2*H.length ≤ excess E S X := by
    have sm := total_le (xs := X) (f := fun x => 2*flag (6 ≤ cost E S x)) (g := fun x => cost E S x - 4) (fun x _ => by by_cases h : 6 ≤ cost E S x <;> simp [flag,h];omega)
    rw [total_scale,total_flag] at sm;exact sm
  have dLePa (w : V) : (select P_act (Bare E w)).length ≤ 3 := Nat.le_trans (length_filter_le ..) (by rw [hm3])
  have dLeP (w : V) : (select P_act (Bare E w)).length ≤ hits E w P := by
    unfold hits;rw [total_flag]
    exact ((ndF ndPa)).length_le_of_subset (fun p hp =>
      ms.2 ⟨(ms.1 (ms.1 (ms.1 hp).1).1).1,(ms.1 hp).2⟩)
  by_cases hg1 : total S gap=1
  · have hHlen : H.length=1 := by
      have hpos : 0 < H2.length := by
        apply Nat.pos_of_ne_zero;intro hz
        have nil : H2=[] := List.length_eq_zero_iff.mp hz;rw [nil] at hEsc;simp at hEsc;omega
      have subH : H2⊆H := fun w hw => ms.2 ⟨(ms.1 hw).1,(ms.1 hw).2.1⟩;have h1 : H2.length ≤ H.length := ((ndF C.graph.distinctOutside)).length_le_of_subset subH;omega
    match eqH : H with
    | [w] =>
      have wH : w∈H := by simp [eqH]
      have wX := (ms.1 wH).1;have wC6 := (ms.1 wH).2
      have wCLe7 : cost E S w ≤ 7 := by
        have wm := total_mem wX (fun x => cost E S x - 4);change cost E S w - 4 ≤ excess E S X at wm;omega
      have wH2 : w∈H2 := by
        apply byC;intro nw
        have nil : H2=[] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
          have xH : x∈H := ms.2 ⟨(ms.1 hx).1,(ms.1 hx).2.1⟩;rw [eqH] at xH;simp only [List.mem_singleton] at xH;exact nw (xH▸hx))
        rw [nil] at hEsc;simp at hEsc;omega
      have wD2 : 2 ≤ (select P_act (Bare E w)).length := (ms.1 wH2).2.2
      have wHa1 : hits E w A ≤ 1 := by
        have wh : 2*(hits E w A+hits E w P) ≤ cost E S w := weighted_hits (E := E) (A := A) (P := P) w;have := dLeP w;omega
      have exP0 : ∃ p0∈select P_act (Bare E w),gap p0=0 := by
        apply byC;intro none
        have all1 : ∀ p∈select P_act (Bare E w),1 ≤ gap p := fun p hp =>
          Nat.pos_of_ne_zero (fun z => none ⟨p,hp,z⟩)
        have sm := total_le (xs := select P_act (Bare E w)) all1;rw [total_const] at sm
        have lePa : total (select P_act (Bare E w)) gap ≤ total P_act gap := by
          have sp := total_split P_act (Bare E w) gap;omega
        omega
      obtain ⟨p0,hp0Sel,hg0⟩ := exP0;obtain ⟨hp0Pa,bwp0⟩ := ms.1 hp0Sel;obtain ⟨hp0Pp,hp0Act⟩ := ms.1 hp0Pa;obtain ⟨hp0P,hp0Pure⟩ := ms.1 hp0Pp;obtain ⟨htourn,hb0,hbR,_⟩ := tournOf hp0P hp0Pure hp0Act
      let A0 := A0Of p0;let Ar := ArOf p0;change 2*total P_act (fun p => (Ar p).length)+total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) ≤ 22*A0.length at htourn;change 9 ≤ A0.length+_+_+_ at hb0
      change ∀ r∈P_pure,A0.length ≤ (Ar r).length+_+_ at hbR
      have hAr0 : (Ar p0).length=A0.length := by
        have eq : Ar p0=A0 := by
          unfold Ar A0 ArOf A0Of select;rw [filter_filter];apply filter_congr
          intro a _;by_cases h1 : Full E S X a <;>
            by_cases h2 : ∃ w∈X,Bare E w p0∧Bare E w a <;>
            by_cases h3 : ∀ w∈H,Bare E w p0 → ¬ Bare E w a <;> simp [h1,h2,h3]
        rw [eq]
      have hA0le9 : A0.length ≤ 9 := Nat.le_trans (length_filter_le (l := A) _) (by rw [C.nine]);have m0 := missLe p0 hp0Pp;rw [hg0] at m0;simp only [missingCap,↓reduceIte] at m0
      have h0Le1 : total (select [w] (fun x => Bare E x p0)) (fun x => hits E x A) ≤ 1 := by
        simp [select,bwp0];exact wHa1
      have hExcl0 (r : V) : total (select [w] (fun x => Bare E x r∧¬ Bare E x p0)) (fun x => hits E x A)=0 := by
        simp [select,bwp0]
      have hExc2 : 2 ≤ excess E S X := by
        have wm := total_mem wX (fun x => cost E S x - 4);change cost E S w - 4 ≤ excess E S X at wm;omega
      have k0Ge7 : 7 ≤ A0.length := by omega
      let Q := select P_pure (·≠p0);have ndQ : Q.Nodup := (ndF ndPp)
      have lenQ : Q.length=3 := by
        have := select_omit_length ndPp hp0Pp;change Q.length+1=P_pure.length at this;omega
      have permPp : P_pure.Perm (p0 :: Q) := (perm_ext_iff_of_nodup ndPp (nodup_cons.2 ⟨fun h => (mem_select (p := (·≠p0))).mp h |>.2 rfl,ndQ⟩)).mpr (fun x => by
          simp only [mem_cons,mem_select];by_cases eq : x=p0 <;> simp [eq,hp0Pp])
      have sumTot (f : V → Nat) : total P_pure f=f p0+total Q f := by
        have := (permPp.map f).sum_eq;simpa [total] using this
      match eqQ : Q with
      | [r1,r2,r3] =>
        have hr1 := (ms.1 (show r1∈Q by simp [eqQ])).1
        have hr2 := (ms.1 (show r2∈Q by simp [eqQ])).1
        have hr3 := (ms.1 (show r3∈Q by simp [eqQ])).1
        have b1 := hbR r1 hr1;have b2 := hbR r2 hr2;have b3 := hbR r3 hr3;rw [hExcl0 r1] at b1;rw [hExcl0 r2] at b2;rw [hExcl0 r3] at b3;have m1 := missLe r1 hr1;have m2 := missLe r2 hr2;have m3 := missLe r3 hr3
        have gSum : gap r1+gap r2+gap r3 ≤ 1 := by
          have sPp := sumTot gap;simp only [total_cons,total_nil,Nat.add_zero] at sPp;have ap : total S gap=total A gap+total P gap := total_append A P gap;rw [← eqPp] at ap;omega
        have mcSum : missingCap (gap r1)+missingCap (gap r2)+missingCap (gap r3) ≤ 2 := by
          rcases (show gap r1=0∨gap r1=1 by omega) with g1 | g1 <;>
          rcases (show gap r2=0∨gap r2=1 by omega) with g2 | g2 <;>
          rcases (show gap r3=0∨gap r3=1 by omega) with g3 | g3 <;>
          (rw [g1,g2,g3];simp [missingCap];try omega)
        have hArLe (r : V) : (Ar r).length ≤ A0.length := length_filter_le ..;have q1 := quad_drop (hArLe r1);have q2 := quad_drop (hArLe r2);have q3 := quad_drop (hArLe r3)
        have sQuad := sumTot (fun r => (Ar r).length*((Ar r).length - 1));simp only [total_cons,total_nil,Nat.add_zero,hAr0] at sQuad
        have actGe : 3*A0.length - 2 ≤ total P_act (fun p => (Ar p).length) := by
          have perA (p : V) (hp : p∈P_act) : A0.length - missingCap (gap p) ≤ (Ar p).length := by
            have hpp := (ms.1 hp).1;have br := hbR p hpp;rw [hExcl0 p] at br;have mp := missLe p hpp;omega
          have sm := total_le (xs := P_act) (f := fun p => A0.length) (g := fun p => (Ar p).length+missingCap (gap p)) (fun p hp => by have := perA p hp;omega)
          rw [total_const,hm3,total_add] at sm
          have mPaLe : total P_act (fun p => missingCap (gap p)) ≤ 2 := by
            have sp := total_split P_pure (Active E S X) (fun p => missingCap (gap p));have sPp := sumTot (fun p => missingCap (gap p));simp only [total_cons,total_nil,Nat.add_zero] at sPp
            have m0eq : missingCap (gap p0)=0 := by rw [hg0];rfl
            change total P_act _+_=total P_pure _ at sp;omega
          omega
        rw [sQuad] at htourn
        have hsumL : (A0.length - (Ar r1).length)+(A0.length - (Ar r2).length)+(A0.length - (Ar r3).length) ≤ 2 := by
          omega
        have hk0 : A0.length=7∨A0.length=8∨A0.length=9 := by omega
        rcases hk0 with hk | hk | hk <;> rw [hk] at htourn q1 q2 q3 hsumL actGe <;> omega
      | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at lenQ
    | [] | _ :: _ :: _ => simp at hHlen
  have hg0All : total S gap=0 := by omega
  have gapZero (p : V) (hp : p∈P) : gap p=0 := by
    have : gap p ≤ total S gap := total_mem (List.mem_append_right A hp) gap;omega
  have hExcGe3 : 3 ≤ excess E S X := by omega
  have hHge1 : 1 ≤ H.length := by
    have hpos : 0 < H2.length := by
      apply Nat.pos_of_ne_zero;intro hz
      have nil : H2=[] := List.length_eq_zero_iff.mp hz;rw [nil] at hEsc;simp at hEsc;omega
    have subH : H2⊆H := fun w hw => ms.2 ⟨(ms.1 hw).1,(ms.1 hw).2.1⟩;exact Nat.le_trans hpos (((ndF C.graph.distinctOutside)).length_le_of_subset subH)
  have hHle2 : H.length ≤ 2 := by omega
  have exGoodP0 : 4 ≤ excess E S X∧∃ p0∈P_act,(∀ w∈H,Bare E w p0)∧total H (fun w => hits E w A) ≤ 2 := by
    have hCases : (∃ w,H=[w])∨(∃ w1 w2,H=[w1,w2]) := by
      cases h1 : H with
      | nil => simp [h1] at hHge1
      | cons w1 l1 => cases h2 : l1 with
        | nil => exact .inl ⟨w1,rfl⟩
        | cons w2 l2 => cases h3 : l2 with
          | nil => exact .inr ⟨w1,w2,rfl⟩
          | cons _ _ => simp [h1,h2,h3] at hHle2
    rcases hCases with ⟨w,eqH⟩ | ⟨w1,w2,eqH⟩
    · have wH : w∈H := by simp [eqH]
      have wX := (ms.1 wH).1
      have wH2 : w∈H2 := by
        apply byC;intro nw
        have nil : H2=[] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
          have xH : x∈H := ms.2 ⟨(ms.1 hx).1,(ms.1 hx).2.1⟩;rw [eqH] at xH;simp only [List.mem_singleton] at xH;exact nw (xH▸hx))
        rw [nil] at hEsc;simp at hEsc;omega
      have h2eq : H2=[w] := by
        have subH : H2⊆[w] := fun x hx => by
          have : x∈H := ms.2 ⟨(ms.1 hx).1,(ms.1 hx).2.1⟩
          rwa [eqH] at this
        have ndH2 : H2.Nodup := (ndF C.graph.distinctOutside);have len1 : H2.length ≤ 1 := Nat.le_trans (ndH2.length_le_of_subset subH) (by simp)
        cases e2 : H2 with
        | nil => rw [e2] at wH2;simp at wH2
        | cons x xs =>
          have xnil : xs=[] := by rw [e2] at len1;simpa using len1
          subst xnil;have xw : x=w := by simpa [e2] using subH (by simp [e2])
          subst xw;rfl
      rw [h2eq] at hEsc hGain;simp only [total_cons,total_nil,Nat.add_zero] at hEsc hGain
      have wD3 : (select P_act (Bare E w)).length=3 := by have := dLePa w;omega
      have hExc4 : 4 ≤ excess E S X := by omega
      have wCLe9 : cost E S w ≤ 9 := by
        have wm := total_mem wX (fun x => cost E S x - 4);change cost E S w - 4 ≤ excess E S X at wm;omega
      have wHa1 : hits E w A ≤ 1 := by
        have wh : 2*(hits E w A+hits E w P) ≤ cost E S w := weighted_hits (E := E) (A := A) (P := P) w;have := dLeP w;omega
      obtain ⟨p0,hp0Sel⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (select P_act (Bare E w)).length by omega)
      refine ⟨hExc4,p0,(ms.1 hp0Sel).1,fun x hx => ?_,by rw [eqH];simp only [total_cons,total_nil,Nat.add_zero];omega⟩
      rw [eqH] at hx;simp only [List.mem_singleton] at hx;subst x;exact (ms.1 hp0Sel).2
    · have nd12 : ([w1,w2] : List V).Nodup := eqH▸ndH
      have w1H : w1∈H := by simp [eqH]
      have w2H : w2∈H := by simp [eqH]
      have eSum : (cost E S w1 - 4)+(cost E S w2 - 4) ≤ excess E S X := by
        have sp := total_split X (fun x => 6 ≤ cost E S x) (fun x => cost E S x - 4);change total H _+_=excess E S X at sp;rw [eqH] at sp;simp only [total_cons,total_nil,Nat.add_zero] at sp;omega
      have hExc4 : 4 ≤ excess E S X := by have := (ms.1 w1H).2;have := (ms.1 w2H).2;omega
      have c1Le7 : cost E S w1 ≤ 7 := by have := (ms.1 w2H).2;omega
      have c2Le7 : cost E S w2 ≤ 7 := by have := (ms.1 w1H).2;omega
      have dLe2OfC7 (u : V) (huX : u∈X) (hcu : cost E S u ≤ 7) : (select P_act (Bare E u)).length ≤ 2 := by
        apply Nat.le_of_not_gt;intro big
        have cg : 2*(select P_act (Bare E u)).length+2 ≤ cost E S u := pureSubGain C ((ndF ndPa)) (by omega) (fun q hq => ⟨(ms.1 (ms.1 (ms.1 hq).1).1).1,(ms.1 (ms.1 (ms.1 hq).1).1).2,(ms.1 (ms.1 hq).1).2⟩)
            (fun q hq r hr => indep3 q (ms.1 hq).1 r (ms.1 hr).1)
            huX (fun q hq => (ms.1 hq).2)
        omega
      have d1Le2 := dLe2OfC7 w1 (ms.1 w1H).1 c1Le7;have d2Le2 := dLe2OfC7 w2 (ms.1 w2H).1 c2Le7
      have bothH2 : w1∈H2∧w2∈H2 := by
        have subH2 : ∀ x∈H2,x=w1∨x=w2 := fun x hx => by
          have xH : x∈H := ms.2 ⟨(ms.1 hx).1,(ms.1 hx).2.1⟩;rw [eqH] at xH;simpa using xH
        have mem_of (other : V) (hSub : ∀ x∈H2,x=other) (hd : (select P_act (Bare E other)).length ≤ 2) : False := by
          have ndH2 : H2.Nodup := (ndF C.graph.distinctOutside);have subO : H2⊆[other] := fun x hx => by simp [hSub x hx]
          have le1 : H2.length ≤ 1 := Nat.le_trans (ndH2.length_le_of_subset subO) (by simp)
          cases e2 : H2 with
          | nil => rw [e2] at hEsc;simp at hEsc;omega
          | cons x xs =>
            have xnil : xs=[] := by rw [e2] at le1;simpa using le1
            subst xnil;have xo := hSub x (by simp [e2]);subst xo;rw [e2] at hEsc;simp only [total_cons,total_nil,Nat.add_zero] at hEsc;omega
        refine ⟨byC (fun n1 => mem_of w2 (fun x hx => (subH2 x hx).resolve_left (fun eq => n1 (eq▸hx))) d2Le2),byC (fun n2 => mem_of w1 (fun x hx => (subH2 x hx).resolve_right (fun eq => n2 (eq▸hx))) d1Le2)⟩
      have d1Eq2 : (select P_act (Bare E w1)).length=2 := by have := (ms.1 bothH2.1).2.2;omega
      have d2Eq2 : (select P_act (Bare E w2)).length=2 := by have := (ms.1 bothH2.2).2.2;omega
      have ha1Le1 : hits E w1 A ≤ 1 := by have wh : 2*(hits E w1 A+hits E w1 P) ≤ cost E S w1 := weighted_hits (E := E) (A := A) (P := P) w1;have := dLeP w1;omega
      have ha2Le1 : hits E w2 A ≤ 1 := by have wh : 2*(hits E w2 A+hits E w2 P) ≤ cost E S w2 := weighted_hits (E := E) (A := A) (P := P) w2;have := dLeP w2;omega
      have exCommon : ∃ p0∈P_act,Bare E w1 p0∧Bare E w2 p0 := by
        apply byC;intro none
        have per (p : V) (hp : p∈P_act) : flag (Bare E w1 p)+flag (Bare E w2 p) ≤ 1 := by
          by_cases b1 : Bare E w1 p
          · have b2 : ¬ Bare E w2 p := fun h => none ⟨p,hp,b1,h⟩
            simp [flag,b1,b2]
          · by_cases b2 : Bare E w2 p <;> simp [flag,b1,b2]
        have sm := total_le (xs := P_act) per;rw [total_add,total_flag,total_flag,total_const,hm3] at sm;omega
      obtain ⟨p0,hp0Pa,b1,b2⟩ := exCommon
      refine ⟨hExc4,p0,hp0Pa,fun x hx => ?_,by rw [eqH];simp only [total_cons,total_nil,Nat.add_zero];omega⟩
      rw [eqH] at hx;simp only [mem_cons,not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> assumption
  obtain ⟨hExc4,p0,hp0Pa,allHitP0,sumHaLe2⟩ := exGoodP0;obtain ⟨hp0Pp,hp0Act⟩ := ms.1 hp0Pa;obtain ⟨hp0P,hp0Pure⟩ := ms.1 hp0Pp;obtain ⟨htourn,hb0,hbR,_⟩ := tournOf hp0P hp0Pure hp0Act;let A0 := A0Of p0
  let Ar := ArOf p0;change 2*total P_act (fun p => (Ar p).length)+total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) ≤ 22*A0.length at htourn;change 9 ≤ A0.length+_+_+_ at hb0
  change ∀ r∈P_pure,A0.length ≤ (Ar r).length+_+_ at hbR
  have miss0 (r : V) (hr : r∈P_pure) : (select A (fun a => ¬ ∃ w∈X,Bare E w r∧Bare E w a)).length=0 := by
    have m := missLe r hr;rw [gapZero r (ms.1 hr).1] at m;simp only [missingCap,↓reduceIte] at m;omega
  have h0Le2 : total (select H (fun w => Bare E w p0)) (fun w => hits E w A) ≤ 2 := by
    have sp := total_split H (fun w => Bare E w p0) (fun w => hits E w A);omega
  have hExcl0 (r : V) : total (select H (fun w => Bare E w r∧¬ Bare E w p0)) (fun w => hits E w A)=0 := by
    have empty : select H (fun w => Bare E w r∧¬ Bare E w p0)=[] := List.eq_nil_iff_forall_not_mem.mpr (fun w hw => (ms.1 hw).2.2 (allHitP0 w (ms.1 hw).1));simp [empty]
  have k0Ge6 : 6 ≤ A0.length := by have := miss0 p0 hp0Pp;omega
  have allEq (r : V) (hr : r∈P_pure) : A0.length ≤ (Ar r).length := by
    have b := hbR r hr;have m := miss0 r hr;rw [hExcl0 r] at b;omega
  have actGe : 3*A0.length ≤ total P_act (fun p => (Ar p).length) := by
    have sm := total_le (xs := P_act) (f := fun _ => A0.length) (g := fun p => (Ar p).length) (fun p hp => allEq p (ms.1 hp).1);rw [total_const,hm3] at sm;exact sm
  have quadGe : 4*(A0.length*(A0.length - 1)) ≤ total P_pure (fun r => (Ar r).length*((Ar r).length - 1)) := by
    have sm := total_le (xs := P_pure) (f := fun _ => A0.length*(A0.length - 1)) (g := fun r => (Ar r).length*((Ar r).length - 1)) (fun r hr => Nat.mul_le_mul (allEq r hr) (Nat.sub_le_sub_right (allEq r hr) 1))
    rw [total_const,pp4] at sm;exact sm
  have hA0le9 : A0.length ≤ 9 := Nat.le_trans (length_filter_le (l := A) _) (by rw [C.nine]);have hk0 : A0.length=6∨A0.length=7∨A0.length=8∨A0.length=9 := by omega
  rcases hk0 with hk | hk | hk | hk <;> rw [hk] at htourn actGe quadGe <;> omega
/- ### Part 3: Order 74,ambient degree 12 (Center74_d12) -/
private structure Center74_d12 (E : V → V → Prop) (v : V) (A P X : List V) : Prop where
  graph : Neighborhood E (A++P) X 13
  world : (v :: ((A++P)++X)).Nodup
  worldCovers : ∀ z,z∈v :: ((A++P)++X)
  nine : A.length=9
  threeP : P.length=3
  outside : X.length=61
  spokes : ∀ a∈A++P,E a v
  extV : ∀ x∈X,¬ E v x
  hit : ∀ x∈X,∃ s∈A++P,E x s
  degree : ∀ a∈A++P,(nbrs E (v :: ((A++P)++X)) a).length ≤ 13
  coreNonbare : ∀ a∈A,8 ≤ nonbareDegree E (v :: ((A++P)++X)) a
  coreLink : 28 ≤ total A (fun a => (nbrs E (A++P) a).length)
  coreSpoke : ∀ a∈A,¬ Bare E a v
  kinds : ∀ p∈P,Pure E p∨5 ≤ nonbareDegree E (v :: ((A++P)++X)) p
private def HasSingle (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x∈X,Single E S x s
private theorem pivCapNoS (G : Neighborhood E S X 13) (twelve : S.length=12)
    {s : V} (hs : s∈S) (noS : ¬ HasSingle E S X s) :
    total X (fun x => points E S x s) ≤ 5 := by
  classical
  let f := fun x => points E S x s;let D := select X (fun x => 0 < f x);have norm : total X f=total D f := total_select X _ f (fun _ _ h => by omega)
  have info {a : V} (ha : a∈D) : a∈X∧0 < points E S a s := ms.1 ha;have nd : D.Nodup := (ndF G.distinctOutside);have cap2 (a : V) (ha : a∈D) : f a ≤ 2 := points_bounds.2.1 (fun sg => noS ⟨a,(info ha).1,sg⟩)
  change total X f ≤ 5;rw [norm]
  by_cases small : D.length ≤ 2
  · have upper := total_le (xs := D) cap2
    rw [total_const] at upper;omega
  have forbid {a b c : V} (ha : a∈D) (hb : b∈D) (hc : c∈D) := no_three G twelve hs (info ha).1 (info hb).1 (info hc).1 (info ha).2 (info hb).2 (info hc).2
  have spoke {a : V} (ha : a∈D) : E s a := G.symm (ms.1 (positive_info (info ha).2).1).2;have tri {a b c : V} (ha : a∈D) (hb : b∈D) (hc : c∈D) := G.four (spoke ha) (spoke hb) (spoke hc)
  by_cases someStrong : ∃ a∈D,Strong E (nbrs E S a) a s
  · obtain ⟨a,ha,strong⟩ := someStrong
    let R := select D (·≠a);have inR {b : V} (hb : b∈R) : b∈D∧b≠a := ms.1 hb;have ndR : R.Nodup := (ndF nd)
    have edge {b c : V} (hb : b∈R) (hc : c∈R) (bc : b≠c) : E b c := by
      apply byC;intro no
      exact forbid ha (inR hb).1 (inR hc).1 (inR hb).2.symm (inR hc).2.symm bc (.inl strong) (.inl strong) (.inr (.inr no))
    have rsize := at_most_two ndR (fun b hb c hc d hd bc bd cd =>
      tri (inR hb).1 (inR hc).1 (inR hd).1 (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
    have rl := select_omit_length nd ha;change R.length+1=D.length at rl
    have weak {b : V} (hb : b∈R) : ¬ Strong E (nbrs E S b) b s := by
      intro strongB
      have len := select_omit_length ndR hb
      obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil (l := select R (·≠b)) (by
        intro empty;rw [empty] at len;simp only [length_nil] at len;omega)
      obtain ⟨cR,cb⟩ := ms.1 hc;exact forbid ha (inR hb).1 (inR cR).1 (inR hb).2.symm (inR cR).2.symm cb.symm (.inl strong) (.inl strong) (.inl strongB)
    have estimate (b : V) (hb : b∈D) : f b ≤ 1+flag (b=a) := by
      by_cases eq : b=a
      · have := cap2 a ha;simp [flag,eq];omega
      · have := points_bounds.2.2 (weak (ms.2 ⟨hb,eq⟩));simp [flag,eq];omega
    have sum := total_le (xs := D) estimate;rw [total_add,total_const,total_flag] at sum;have single := one_card nd a;omega
  · have size := ramsey_six (E := E) nd (fun _ ha _ hb _ hc => tri ha hb hc)
      (fun _ ha _ hb _ hc ab ac bc nab nac nbc =>
        forbid ha hb hc ab ac bc (.inr (.inr nab)) (.inr (.inr nac)) (.inr (.inr nbc)))
    have sum := total_le (xs := D) (f := f) (g := fun _ => 1) (fun a ha => points_bounds.2.2 (fun h => someStrong ⟨a,ha,h⟩));rw [total_const] at sum;omega
private theorem d12HitDbl (G : Neighborhood E S X 13) (twelve : S.length=12)
    {s y u1 u2 : V} (hs : s∈S) (hy : y∈compatible E S X)
    (hu1 : u1∈X) (hu2 : u2∈X) (neU : u1≠u2)
    (s1 : Single E S u1 s) (s2 : Single E S u2 s)
    (noEdge : ¬ E u1 u2) (ny1 : y≠u1) (ny2 : y≠u2) :
    Bare E y u1∨Bare E y u2 := by
  classical
  let R := select S (·≠s);have lenR : R.length+1=12 := twelve▸select_omit_length G.distinct hs;obtain ⟨yX,yOK⟩ := ms.1 hy
  have u1Iso {t : V} (ht : t∈R) : ¬ E u1 t := fun e =>
    (ms.1 ht).2 (s1.2 t (ms.2 ⟨(ms.1 ht).1,e⟩))
  have u2Iso {t : V} (ht : t∈R) : ¬ E u2 t := fun e =>
    (ms.1 ht).2 (s2.2 t (ms.2 ⟨(ms.1 ht).1,e⟩))
  apply byC;intro neither
  push Not at neither;obtain ⟨nb1,nb2⟩ := neither;let W := [y,u1,u2]
  have freeW : Free E W := by
    constructor
    · intro a ha b hb ab
      simp only [W,mem_cons,not_mem_nil,or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact fE (G.irr _ ab)
      · exact byC (fun h => nb1 ⟨ab,h⟩)
      · exact byC (fun h => nb2 ⟨ab,h⟩)
      · exact byC (fun h => nb1 ⟨G.symm ab,fun ⟨z,e1,e2⟩ => h ⟨z,e2,e1⟩⟩)
      · exact fE (G.irr _ ab)
      · exact fE (noEdge ab)
      · exact byC (fun h => nb2 ⟨G.symm ab,fun ⟨z,e1,e2⟩ => h ⟨z,e2,e1⟩⟩)
      · exact fE (noEdge (G.symm ab))
      · exact fE (G.irr _ ab)
    · intro a ha b hb c hc ab ac bc
      simp only [W,mem_cons,not_mem_nil,or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;>
        first
        | exact G.irr _ ab | exact G.irr _ ac | exact G.irr _ bc
        | exact noEdge ab | exact noEdge ac | exact noEdge bc
        | exact noEdge (G.symm ab) | exact noEdge (G.symm ac) | exact noEdge (G.symm bc)
  have okW : ∀ a∈W,Eligible E R a := by
    intro a ha;simp only [W,mem_cons,not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact eligible_subset yOK (fun t ht => (ms.1 ht).1)
    · exact ⟨fun t ht e => fE (u1Iso ht e),fun t ht _ _ e => fE (u1Iso ht e)⟩
    · exact ⟨fun t ht e => fE (u2Iso ht e),fun t ht _ _ e => fE (u2Iso ht e)⟩
  have mix : ∀ a∈W,∀ b∈W,∀ t∈R,E a b → E a t → ¬ E b t := by
    intro a ha b hb t ht ab at' bt
    simp only [W,mem_cons,not_mem_nil,or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    · rcases hb with rfl | rfl | rfl
      · exact G.irr _ ab
      · exact u1Iso ht bt
      · exact u2Iso ht bt
    · exact u1Iso ht at'
    · exact u2Iso ht at'
  have freeWR := append_free (E := E) G.symm (free_subset G.safe (fun _ h => (ms.1 h).1)) freeW okW mix;have fresh {x : V} (hx : x∈X) : x∉R := fun h => G.exterior x hx (ms.1 h).1
  have ndWR : (W++R).Nodup := nodup_append.2 ⟨by simp [W,ny1,ny2,neU],(ndF G.distinct),fun x hx z hz eq => by
        simp only [W,mem_cons,not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact fresh yX (eq▸hz)
        · exact fresh hu1 (eq▸hz)
        · exact fresh hu2 (eq▸hz)⟩
  have lim := G.cap _ ndWR freeWR;simp only [W,length_append,length_cons,length_nil] at lim;omega
private theorem eligAdjS (G : Neighborhood E S X 13)
    {s u1 u2 : V} (s1 : Single E S u1 s) (s2 : Single E S u2 s) (e : E u1 u2) :
    Eligible E S u1 := by
  constructor
  · intro t ht ut
    have eq := s1.2 t (ms.2 ⟨ht,ut⟩);subst t;exact ⟨u2,e,G.symm (ms.1 s2.1).2⟩
  · intro t1 ht1 t2 ht2 ut1 ut2
    have e1 := s1.2 t1 (ms.2 ⟨ht1,ut1⟩);have e2 := s1.2 t2 (ms.2 ⟨ht2,ut2⟩);subst t1;subst t2;exact G.irr _
private theorem noThreeCompat (G : Neighborhood E S X 13) (twelve : S.length=12)
    (large : 3 ≤ (compatible E S X).length) {s : V} (hs : s∈S) : ¬ Double E S X s := by
  classical
  let Y := compatible E S X;have ndY : Y.Nodup := (ndF G.distinctOutside)
  have common {x y z : V} (hx : x∈Y) (hy : y∈Y) (xz : E x z) (yz : E y z) (ne : x≠y) : ∃ t∈S,E x t∧E y t := by
    apply byC;intro miss
    obtain ⟨xX,xOK⟩ := ms.1 hx;obtain ⟨yX,yOK⟩ := ms.1 hy;have joint := eligibleCons (E := E) G.symm G.irr xOK (fun _ => ⟨z,xz,yz⟩) (fun t ht _ xt yt => miss ⟨t,ht,xt,yt⟩)
    have dist : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
    have lim := G.cap _ dist (freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr G.safe yOK) joint);simp [twelve] at lim
  change 3 ≤ Y.length at large
  have ex3 : ∃ x y z T,Y=x :: y :: z :: T := by
    cases h1 : Y with
    | nil => simp [h1] at large
    | cons x l1 => cases h2 : l1 with
      | nil => simp [h1,h2] at large
      | cons y l2 => cases h3 : l2 with
        | nil => simp [h1,h2,h3] at large
        | cons z T => exact ⟨x,y,z,T,rfl⟩
  obtain ⟨x,y,z,T,ey⟩ := ex3;have dist : (x :: y :: z :: T).Nodup := ey▸ndY;have hx : x∈Y := by simp [ey]
  have hy : y∈Y := by simp [ey]
  have hz : z∈Y := by simp [ey]
  have xy : x≠y := fun eq => (nodup_cons.1 dist).1 (by simp [eq]);have xz : x≠z := fun eq => (nodup_cons.1 dist).1 (by simp [eq]);have yz : y≠z := fun eq => (nodup_cons.1 (nodup_cons.1 dist).2).1 (by simp [eq])
  have e1 := compatible_adjacent G twelve hx hy xy;have e2 := compatible_adjacent G twelve hx hz xz;have e3 := compatible_adjacent G twelve hy hz yz
  have notSingleY {a b c : V} (ha : a∈Y) (hb : b∈Y) (hc : c∈Y) (ab : a≠b) (ac : a≠c) (eab : E a b) (eac : E a c) (ebc : E b c) (t : V) : ¬ Single E S a t := by
    intro sg
    obtain ⟨s1,hs1,as1,bs1⟩ := common ha hb eac ebc ab;obtain ⟨s2,hs2,as2,cs2⟩ := common ha hc eab (G.symm ebc) ac;have diff : s2≠s1 := fun eq => G.four eab eac as1 ebc bs1 (eq▸cs2)
    exact diff ((sg.2 s2 (ms.2 ⟨hs2,as2⟩)).trans (sg.2 s1 (ms.2 ⟨hs1,as1⟩)).symm)
  have nsX := notSingleY hx hy hz xy xz e1 e2 e3 s;have nsY := notSingleY hy hx hz xy.symm yz (G.symm e1) e3 e2 s;have nsZ := notSingleY hz hx hy xz.symm yz.symm (G.symm e2) (G.symm e3) e1 s
  rintro ⟨u1,hu1,u2,hu2,neU,sg1,sg2⟩
  have xu1 : x≠u1 := fun eq => nsX (eq▸sg1);have xu2 : x≠u2 := fun eq => nsX (eq▸sg2);have yu1 : y≠u1 := fun eq => nsY (eq▸sg1);have yu2 : y≠u2 := fun eq => nsY (eq▸sg2)
  have zu1 : z≠u1 := fun eq => nsZ (eq▸sg1);have zu2 : z≠u2 := fun eq => nsZ (eq▸sg2)
  by_cases eu : E u1 u2
  · have u1Y : u1∈Y := ms.2 ⟨hu1,eligAdjS G sg1 sg2 eu⟩
    have nd4 : [u1,x,y,z].Nodup := by simp [xu1.symm,yu1.symm,zu1.symm,xy,xz,yz]
    have sub4 : [u1,x,y,z]⊆Y := by
      intro w hw;simp only [mem_cons,not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have lim4 := nd4.length_le_of_subset sub4;have lim3 : Y.length ≤ 3 := compatible_at_most_three G twelve;simp only [length_cons,length_nil] at lim4;omega
  · have bx := d12HitDbl G twelve hs hx hu1 hu2 neU sg1 sg2 eu xu1 xu2
    have by' := d12HitDbl G twelve hs hy hu1 hu2 neU sg1 sg2 eu yu1 yu2;have bz := d12HitDbl G twelve hs hz hu1 hu2 neU sg1 sg2 eu zu1 zu2
    rcases bx with bx | bx <;> rcases by' with by' | by' <;> rcases bz with bz | bz
    · exact bx.2 ⟨y,e1,G.symm by'.1⟩
    · exact bx.2 ⟨y,e1,G.symm by'.1⟩
    · exact bx.2 ⟨z,e2,G.symm bz.1⟩
    · exact by'.2 ⟨z,e3,G.symm bz.1⟩
    · exact by'.2 ⟨z,e3,G.symm bz.1⟩
    · exact bx.2 ⟨z,e2,G.symm bz.1⟩
    · exact bx.2 ⟨y,e1,G.symm by'.1⟩
    · exact bx.2 ⟨y,e1,G.symm by'.1⟩
private theorem budget_74_d12 (C : Center74_d12 E v A P X) :
    let S := A++P;let world := v :: (S++X);let load := fun s => total X (fun x => points E S x s)
    (compatible E S X).length ≤ 2 ∧
    4*total P (degreeGap13 E world)+2*excess E S X+total S (fun s => 8 - load s) ≤ 2+2*(compatible E S X).length ∧
    (∀ p∈P,Pure E p) := by
  classical
  let S := A++P;let world := v :: (S++X);let gap := degreeGap13 E world;let load := fun s => total X (fun x => points E S x s);let Y := compatible E S X;have slen : S.length=12 := by simp [S,C.nine,C.threeP]
  have ord (s : V) (hs : s∈S) : (nbrs E X s).length+(nbrs E S s).length+gap s ≤ 12 := by
    have d : (nbrs E world s).length ≤ 13 := C.degree s hs
    have eqW : (nbrs E world s).length=1+(nbrs E S s).length+(nbrs E X s).length := by
      simp [world,nbrs,select,C.spokes s hs];omega
    dsimp only [gap,degreeGap13];omega
  have bareA (a : V) (ha : a∈A) : (select X (Bare E a)).length ≤ 5 := core_bare13 S X (C.degree a (mL ha)) (C.coreNonbare a ha)
  have bareP (p : V) (hp : p∈P) : (select X (Bare E p)).length+gap p+(nonbareDegree E world p - 1) ≤ 12 := by
    have o := ord p (mR hp);have bm := select_mono (xs := X) (p := Bare E p) (q := E p) (fun _ h => h.1);change (select X (Bare E p)).length ≤ (nbrs E X p).length at bm
    have d : (nbrs E world p).length ≤ 13 := C.degree p (mR hp);have b : (select X (Bare E p)).length+nonbareDegree E world p ≤ (nbrs E world p).length := bare_exterior_add_nonbare (E := E) (v := v) (s := p) S X
    dsimp only [gap,degreeGap13] at o ⊢;omega
  have oSum := total_le (xs := S) (g := fun _ => 12) ord;rw [total_add,total_add,total_const,slen] at oSum;have aSum := total_le (xs := A) (g := fun _ => 5) bareA;rw [total_const,C.nine] at aSum
  have pSum := total_le (xs := P) (g := fun _ => 12) bareP;rw [total_add,total_add,total_const,C.threeP] at pSum
  have splitDegS : total S (fun s => (nbrs E S s).length)=total A (fun s => (nbrs E S s).length)+total P (fun s => (nbrs E S s).length) := total_append A P _
  have splitGap : total S gap=total A gap+total P gap := total_append A P gap;have calcCost := total_cost_by_anchor (E := E) C.graph.symm S X
  change _=total S (fun s => (nbrs E X s).length)+total (A++P) (fun s => (select X (Bare E s)).length) at calcCost;rw [total_append A P (fun s => (select X (Bare E s)).length)] at calcCost
  have cl : 28 ≤ total A (fun a => (nbrs E S a).length) := C.coreLink;have upper : total X (cost E S)+2*total P gap+total P (fun p => nonbareDegree E world p - 1) ≤ 197 := by omega
  have row (x : V) (hx : x∈X) : 8+2*(cost E S x - 4) ≤ 2*cost E S x+total S (points E S x)+2*flag (Eligible E S x) := by
    have h : 2*(4 - cost E S x) ≤ total S (points E S x)+2*flag (Eligible E S x) := charged_row C.graph (C.hit x hx);omega
  have allRows := total_le (xs := X) row;rw [total_add,total_add,total_add,total_const,C.outside,total_scale,total_scale,total_scale,total_flag,total_swap X S] at allRows
  change 61*8+2*excess E S X ≤ 2*total X (cost E S)+total S load+2*Y.length at allRows
  have loadSum : total S load+total S (fun s => 8 - load s)=96 := by
    have per (s : V) (hs : s∈S) : load s+(8 - load s)=8 := by
      have : load s ≤ 8 := (pivot_capacity C.graph slen hs).1;omega
    rw [← total_add,total_eq per,total_const,slen]
  have master : 4*total P gap+2*total P (fun p => nonbareDegree E world p - 1)+2*excess E S X+total S (fun s => 8 - load s) ≤ 2+2*Y.length := by omega
  have yLe2 : Y.length ≤ 2 := by
    apply Nat.le_of_not_gt;intro y3
    have yLe3 : Y.length ≤ 3 := compatible_at_most_three C.graph slen
    have lossGe24 : 24 ≤ total S (fun s => 8 - load s) := by
      have per (s : V) (hs : s∈S) : 2 ≤ 8 - load s := by
        have nd := noThreeCompat C.graph slen (show 3 ≤ Y.length by omega) hs
        have hcap : load s ≤ 6 := (pivot_capacity C.graph slen hs).2 nd;omega
      have sm := total_le (xs := S) per;rw [total_const,slen] at sm;omega
    omega
  have allPure : ∀ p∈P,Pure E p := by
    intro p hp
    rcases C.kinds p hp with pure | five
    · exact pure
    · exfalso
      have five' : 5 ≤ nonbareDegree E world p := five;have pm := total_mem hp (fun q => nonbareDegree E world q - 1);omega
  exact ⟨yLe2,show 4*total P gap+2*excess E S X+total S (fun s => 8 - load s) ≤ 2+2*Y.length by omega,allPure⟩
private theorem d12CorePair (G : Neighborhood E S X 13) (twelve : S.length=12)
    {a1 a2 u1 u2 v1 v2 : V} (ha1 : a1∈S) (ha2 : a2∈S) (neA : a1≠a2)
    (hu1 : u1∈X) (hu2 : u2∈X) (hv1 : v1∈X) (hv2 : v2∈X)
    (neU : u1≠u2) (neV : v1≠v2)
    (su1 : Single E S u1 a1) (su2 : Single E S u2 a1)
    (sv1 : Single E S v1 a2) (sv2 : Single E S v2 a2)
    (noU : ¬ E u1 u2) (noV : ¬ E v1 v2) :
    Bare E u1 v1∨Bare E u1 v2∨Bare E u2 v1∨Bare E u2 v2 := by
  classical
  let D := [a1,a2];let R := select S (fun s => s∉D);let W := [u1,u2,v1,v2]
  have lenR : R.length+2=12 := by
    let K := select S (fun s => s∈D)
    have perm : K.Perm D := (perm_ext_iff_of_nodup ((ndF G.distinct)) (by simp [D,neA])).mpr (fun s => ⟨fun h => (ms.1 h).2,fun h => by
        simp only [D,mem_cons,not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> exact ms.2 ⟨by assumption,by simp [D]⟩⟩)
    have sp := length_split S (fun s => s∈D);have kl := perm.length_eq;simp only [D,length_cons,length_nil] at kl;change K.length+R.length=S.length at sp;omega
  have inR {s : V} (hs : s∈R) : s∈S∧s≠a1∧s≠a2 := by simpa [R,D] using hs
  have iso1 {x : V} (sx : Single E S x a1) {s : V} (hs : s∈R) : ¬ E x s := fun e => (inR hs).2.1 (sx.2 s (ms.2 ⟨(inR hs).1,e⟩))
  have iso2 {x : V} (sx : Single E S x a2) {s : V} (hs : s∈R) : ¬ E x s := fun e => (inR hs).2.2 (sx.2 s (ms.2 ⟨(inR hs).1,e⟩))
  have diff12 {x y : V} (sx : Single E S x a1) (sy : Single E S y a2) : x≠y := fun eq => neA ((sx.2 a2 (eq▸sy.1)).symm);apply byC;intro none;push Not at none;obtain ⟨nb11,nb12,nb21,nb22⟩ := none
  have freeW : Free E W := by
    constructor
    · intro x hx y hy xy
      simp only [W,mem_cons,not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact fE (G.irr _ xy)
      · exact fE (noU xy)
      · exact byC (fun h => nb11 ⟨xy,h⟩)
      · exact byC (fun h => nb12 ⟨xy,h⟩)
      · exact fE (noU (G.symm xy))
      · exact fE (G.irr _ xy)
      · exact byC (fun h => nb21 ⟨xy,h⟩)
      · exact byC (fun h => nb22 ⟨xy,h⟩)
      · exact byC (fun h => nb11 ⟨G.symm xy,fun ⟨z,e1,e2⟩ => h ⟨z,e2,e1⟩⟩)
      · exact byC (fun h => nb21 ⟨G.symm xy,fun ⟨z,e1,e2⟩ => h ⟨z,e2,e1⟩⟩)
      · exact fE (G.irr _ xy)
      · exact fE (noV xy)
      · exact byC (fun h => nb12 ⟨G.symm xy,fun ⟨z,e1,e2⟩ => h ⟨z,e2,e1⟩⟩)
      · exact byC (fun h => nb22 ⟨G.symm xy,fun ⟨z,e1,e2⟩ => h ⟨z,e2,e1⟩⟩)
      · exact fE (noV (G.symm xy))
      · exact fE (G.irr _ xy)
    · intro x hx y hy z hz xy xz yz
      simp only [W,mem_cons,not_mem_nil,or_false] at hx hy hz
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl <;>
        first
        | exact G.irr _ xy | exact G.irr _ xz | exact G.irr _ yz
        | exact noU xy | exact noU xz | exact noU yz
        | exact noU (G.symm xy) | exact noU (G.symm xz) | exact noU (G.symm yz)
        | exact noV xy | exact noV xz | exact noV yz
        | exact noV (G.symm xy) | exact noV (G.symm xz) | exact noV (G.symm yz)
  have okW : ∀ x∈W,Eligible E R x := by
    intro x hx;simp only [W,mem_cons,not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨fun t ht e => fE (iso1 su1 ht e),fun t ht _ _ e => fE (iso1 su1 ht e)⟩
    · exact ⟨fun t ht e => fE (iso1 su2 ht e),fun t ht _ _ e => fE (iso1 su2 ht e)⟩
    · exact ⟨fun t ht e => fE (iso2 sv1 ht e),fun t ht _ _ e => fE (iso2 sv1 ht e)⟩
    · exact ⟨fun t ht e => fE (iso2 sv2 ht e),fun t ht _ _ e => fE (iso2 sv2 ht e)⟩
  have mix : ∀ x∈W,∀ y∈W,∀ t∈R,E x y → E x t → ¬ E y t := by
    intro x hx _ _ t ht _ xt
    simp only [W,mem_cons,not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact fE (iso1 su1 ht xt)
    · exact fE (iso1 su2 ht xt)
    · exact fE (iso2 sv1 ht xt)
    · exact fE (iso2 sv2 ht xt)
  have freeWR := append_free (E := E) G.symm (free_subset G.safe (fun _ h => (inR h).1)) freeW okW mix;have fresh {x : V} (hx : x∈X) : x∉R := fun h => G.exterior x hx (inR h).1
  have ndWR : (W++R).Nodup := nodup_append.2 ⟨by simp [W,neU,neV,diff12 su1 sv1,diff12 su1 sv2,diff12 su2 sv1,diff12 su2 sv2],(ndF G.distinct),fun x hx z hz eq => by
        simp only [W,mem_cons,not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact fresh hu1 (eq▸hz)
        · exact fresh hu2 (eq▸hz)
        · exact fresh hv1 (eq▸hz)
        · exact fresh hv2 (eq▸hz)⟩
  have lim := G.cap _ ndWR freeWR;simp only [W,length_append,length_cons,length_nil] at lim;omega
private theorem d12ZeroR (_G : Neighborhood E S X 13)
    {p a w : V} (hp : p∈S) (ha : a∈S) (ne : p≠a)
    (bwp : Bare E w p) (bwa : Bare E w a) (c4 : cost E S w ≤ 4) :
    ∀ s∈S,E w s → s=p∨s=a := by
  intro s hs ws
  apply byC;intro neither
  push Not at neither;have nd3 : [p,a,s].Nodup := by simp [ne,neither.1.symm,neither.2.symm]
  have sub3 : [p,a,s]⊆nbrs E S w := by
    intro t ht;simp only [mem_cons,not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ms.2 ⟨hp,bwp.1⟩
    · exact ms.2 ⟨ha,bwa.1⟩
    · exact ms.2 ⟨hs,ws⟩
  have sub2 : [p,a]⊆select (nbrs E S w) (Bare E w) := by
    intro t ht;simp only [mem_cons,not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact ms.2 ⟨ms.2 ⟨hp,bwp.1⟩,bwp⟩
    · exact ms.2 ⟨ms.2 ⟨ha,bwa.1⟩,bwa⟩
  have h3 := nd3.length_le_of_subset sub3;have h2 := (show [p,a].Nodup by simp [ne]).length_le_of_subset sub2
  change (nbrs E S w).length+(select (nbrs E S w) (Bare E w)).length ≤ 4 at c4;simp only [length_cons,length_nil] at h3 h2;omega
private theorem d12Four (G : Neighborhood E S X 13) (twelve : S.length=12)
    {p a x u1 u2 w : V} (hp : p∈S) (ha : a∈S) (nePA : p≠a)
    (hx : x∈X) (hu1 : u1∈X) (hu2 : u2∈X) (hw : w∈X) (neU : u1≠u2)
    (sx : Single E S x p) (su1 : Single E S u1 a) (su2 : Single E S u2 a)
    (bwp : Bare E w p) (bwa : Bare E w a) (c4 : cost E S w ≤ 4) (noU : ¬ E u1 u2) :
    Bare E x u1∨Bare E x u2 := by
  classical
  let D := [p,a];let R := select S (fun s => s∉D);let W := [x,u1,u2,w]
  have lenR : R.length+2=12 := by
    let K := select S (fun s => s∈D)
    have perm : K.Perm D := (perm_ext_iff_of_nodup ((ndF G.distinct)) (by simp [D,nePA])).mpr (fun s => ⟨fun h => (ms.1 h).2,fun h => by
        simp only [D,mem_cons,not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> exact ms.2 ⟨by assumption,by simp [D]⟩⟩)
    have sp := length_split S (fun s => s∈D);have kl := perm.length_eq;simp only [D,length_cons,length_nil] at kl;change K.length+R.length=S.length at sp;omega
  have inR {s : V} (hs : s∈R) : s∈S∧s≠p∧s≠a := by simpa [R,D] using hs
  have wIso {s : V} (hs : s∈R) : ¬ E w s := fun e => by
    rcases d12ZeroR G hp ha nePA bwp bwa c4 s (inR hs).1 e with rfl | rfl
    · exact (inR hs).2.1 rfl
    · exact (inR hs).2.2 rfl
  have xIso {s : V} (hs : s∈R) : ¬ E x s := fun e => (inR hs).2.1 (sx.2 s (ms.2 ⟨(inR hs).1,e⟩));have u1Iso {s : V} (hs : s∈R) : ¬ E u1 s := fun e => (inR hs).2.2 (su1.2 s (ms.2 ⟨(inR hs).1,e⟩))
  have u2Iso {s : V} (hs : s∈R) : ¬ E u2 s := fun e => (inR hs).2.2 (su2.2 s (ms.2 ⟨(inR hs).1,e⟩));have xw : ¬ E x w := fun e => bwp.2 ⟨x,G.symm e,G.symm (ms.1 sx.1).2⟩
  have u1w : ¬ E u1 w := fun e => bwa.2 ⟨u1,G.symm e,G.symm (ms.1 su1.1).2⟩;have u2w : ¬ E u2 w := fun e => bwa.2 ⟨u2,G.symm e,G.symm (ms.1 su2.1).2⟩;have neXU1 : x≠u1 := fun eq => nePA ((sx.2 a (eq▸su1.1)).symm)
  have neXU2 : x≠u2 := fun eq => nePA ((sx.2 a (eq▸su2.1)).symm);have neXW : x≠w := fun eq => nePA ((sx.2 a (ms.2 ⟨ha,eq▸bwa.1⟩)).symm);have neU1W : u1≠w := fun eq => nePA (su1.2 p (ms.2 ⟨hp,eq▸bwp.1⟩))
  have neU2W : u2≠w := fun eq => nePA (su2.2 p (ms.2 ⟨hp,eq▸bwp.1⟩));apply byC;intro neither;push Not at neither;obtain ⟨nb1,nb2⟩ := neither
  have freeW : Free E W := by
    constructor
    · intro y hy z hz yz
      simp only [W,mem_cons,not_mem_nil,or_false] at hy hz
      rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
      · exact fE (G.irr _ yz)
      · exact byC (fun h => nb1 ⟨yz,h⟩)
      · exact byC (fun h => nb2 ⟨yz,h⟩)
      · exact fE (xw yz)
      · exact byC (fun h => nb1 ⟨G.symm yz,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact fE (G.irr _ yz)
      · exact fE (noU yz)
      · exact fE (u1w yz)
      · exact byC (fun h => nb2 ⟨G.symm yz,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact fE (noU (G.symm yz))
      · exact fE (G.irr _ yz)
      · exact fE (u2w yz)
      · exact fE (xw (G.symm yz))
      · exact fE (u1w (G.symm yz))
      · exact fE (u2w (G.symm yz))
      · exact fE (G.irr _ yz)
    · intro a' ha' b' hb' c' hc' ab ac bc
      simp only [W,mem_cons,not_mem_nil,or_false] at ha' hb' hc'
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
        rcases hc' with rfl | rfl | rfl | rfl <;>
        first
        | exact G.irr _ ab | exact G.irr _ ac | exact G.irr _ bc
        | exact noU ab | exact noU ac | exact noU bc
        | exact noU (G.symm ab) | exact noU (G.symm ac) | exact noU (G.symm bc)
        | exact xw ab | exact xw ac | exact xw bc
        | exact xw (G.symm ab) | exact xw (G.symm ac) | exact xw (G.symm bc)
  have okW : ∀ z∈W,Eligible E R z := by
    intro z hz;simp only [W,mem_cons,not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨fun t ht e => fE (xIso ht e),fun t ht _ _ e => fE (xIso ht e)⟩
    · exact ⟨fun t ht e => fE (u1Iso ht e),fun t ht _ _ e => fE (u1Iso ht e)⟩
    · exact ⟨fun t ht e => fE (u2Iso ht e),fun t ht _ _ e => fE (u2Iso ht e)⟩
    · exact ⟨fun t ht e => fE (wIso ht e),fun t ht _ _ e => fE (wIso ht e)⟩
  have mix : ∀ y∈W,∀ z∈W,∀ t∈R,E y z → E y t → ¬ E z t := by
    intro y hy _ _ t ht _ yt
    simp only [W,mem_cons,not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact fE (xIso ht yt)
    · exact fE (u1Iso ht yt)
    · exact fE (u2Iso ht yt)
    · exact fE (wIso ht yt)
  have freeWR := append_free (E := E) G.symm (free_subset G.safe (fun _ h => (inR h).1)) freeW okW mix;have fresh {z : V} (hz : z∈X) : z∉R := fun h => G.exterior z hz (inR h).1
  have ndWR : (W++R).Nodup := nodup_append.2 ⟨by simp [W,neXU1,neXU2,neXW,neU,neU1W,neU2W],(ndF G.distinct),fun y hy z hz eq => by
        simp only [W,mem_cons,not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact fresh hx (eq▸hz)
        · exact fresh hu1 (eq▸hz)
        · exact fresh hu2 (eq▸hz)
        · exact fresh hw (eq▸hz)⟩
  have lim := G.cap _ ndWR freeWR;simp only [W,length_append,length_cons,length_nil] at lim;omega
private theorem d12Five (G : Neighborhood E S X 13) (twelve : S.length=12)
    {p a1 a2 x u1 u2 w1 w2 : V}
    (hp : p∈S) (ha1 : a1∈S) (ha2 : a2∈S) (ne1 : p≠a1) (ne2 : p≠a2) (neA : a1≠a2)
    (hx : x∈X) (hu1 : u1∈X) (hu2 : u2∈X) (hw1 : w1∈X) (hw2 : w2∈X)
    (xOK : Eligible E (select S (fun s => s∉[p,a1,a2])) x)
    (su1 : Single E S u1 a1) (su2 : Single E S u2 a2)
    (b1p : Bare E w1 p) (b1a : Bare E w1 a1) (c1 : cost E S w1 ≤ 4)
    (b2p : Bare E w2 p) (b2a : Bare E w2 a2) (c2 : cost E S w2 ≤ 4)
    (nx1 : x≠u1) (nx2 : x≠u2) (nxw1 : x≠w1) (nxw2 : x≠w2)
    (noU : ¬ E u1 u2) (noXW1 : ¬ E x w1) (noXW2 : ¬ E x w2)
    (nbXU1 : ¬ Bare E x u1) (nbXU2 : ¬ Bare E x u2) :
    Bare E u1 w2∨Bare E u2 w1 := by
  classical
  let D := [p,a1,a2];let R := select S (fun s => s∉D);let W := [x,u1,u2,w1,w2]
  have lenR : R.length+3=12 := by
    let K := select S (fun s => s∈D)
    have perm : K.Perm D := (perm_ext_iff_of_nodup ((ndF G.distinct)) (by simp [D,ne1,ne2,neA])).mpr (fun s => ⟨fun h => (ms.1 h).2,fun h => by
        simp only [D,mem_cons,not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> exact ms.2 ⟨by assumption,by simp [D]⟩⟩)
    have sp := length_split S (fun s => s∈D);have kl := perm.length_eq;simp only [D,length_cons,length_nil] at kl;change K.length+R.length=S.length at sp;omega
  have inR {s : V} (hs : s∈R) : s∈S∧s≠p∧s≠a1∧s≠a2 := by simpa [R,D] using hs
  have u1Iso {s : V} (hs : s∈R) : ¬ E u1 s := fun e => (inR hs).2.2.1 (su1.2 s (ms.2 ⟨(inR hs).1,e⟩));have u2Iso {s : V} (hs : s∈R) : ¬ E u2 s := fun e => (inR hs).2.2.2 (su2.2 s (ms.2 ⟨(inR hs).1,e⟩))
  have w1Iso {s : V} (hs : s∈R) : ¬ E w1 s := fun e => by
    rcases d12ZeroR G hp ha1 ne1 b1p b1a c1 s (inR hs).1 e with rfl | rfl
    · exact (inR hs).2.1 rfl
    · exact (inR hs).2.2.1 rfl
  have w2Iso {s : V} (hs : s∈R) : ¬ E w2 s := fun e => by
    rcases d12ZeroR G hp ha2 ne2 b2p b2a c2 s (inR hs).1 e with rfl | rfl
    · exact (inR hs).2.1 rfl
    · exact (inR hs).2.2.2 rfl
  have neU12 : u1≠u2 := fun eq => neA ((su1.2 a2 (eq▸su2.1)).symm);have neU1W1 : u1≠w1 := fun eq => ne1 (su1.2 p (ms.2 ⟨hp,eq▸b1p.1⟩));have neU1W2 : u1≠w2 := fun eq => ne1 (su1.2 p (ms.2 ⟨hp,eq▸b2p.1⟩))
  have neU2W1 : u2≠w1 := fun eq => ne2 (su2.2 p (ms.2 ⟨hp,eq▸b1p.1⟩));have neU2W2 : u2≠w2 := fun eq => ne2 (su2.2 p (ms.2 ⟨hp,eq▸b2p.1⟩))
  have neW1W2 : w1≠w2 := fun eq => by
    rcases d12ZeroR G hp ha1 ne1 b1p b1a c1 a2 ha2 (eq▸b2a.1) with h | h
    · exact ne2 h.symm
    · exact neA h.symm
  have noW1W2 : ¬ E w1 w2 := fun e => b1p.2 ⟨w2,e,G.symm b2p.1⟩;have noU1W1 : ¬ E u1 w1 := fun e => b1a.2 ⟨u1,G.symm e,G.symm (ms.1 su1.1).2⟩
  have noU2W2 : ¬ E u2 w2 := fun e => b2a.2 ⟨u2,G.symm e,G.symm (ms.1 su2.1).2⟩;apply byC;intro neither;push Not at neither;obtain ⟨nb12,nb21⟩ := neither
  have freeW : Free E W := by
    constructor
    · intro y hy z hz yz
      simp only [W,mem_cons,not_mem_nil,or_false] at hy hz
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact fE (G.irr _ yz)
      · exact byC (fun h => nbXU1 ⟨yz,h⟩)
      · exact byC (fun h => nbXU2 ⟨yz,h⟩)
      · exact fE (noXW1 yz)
      · exact fE (noXW2 yz)
      · exact byC (fun h => nbXU1 ⟨G.symm yz,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact fE (G.irr _ yz)
      · exact fE (noU yz)
      · exact fE (noU1W1 yz)
      · exact byC (fun h => nb12 ⟨yz,h⟩)
      · exact byC (fun h => nbXU2 ⟨G.symm yz,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact fE (noU (G.symm yz))
      · exact fE (G.irr _ yz)
      · exact byC (fun h => nb21 ⟨yz,h⟩)
      · exact fE (noU2W2 yz)
      · exact fE (noXW1 (G.symm yz))
      · exact fE (noU1W1 (G.symm yz))
      · exact byC (fun h => nb21 ⟨G.symm yz,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact fE (G.irr _ yz)
      · exact fE (noW1W2 yz)
      · exact fE (noXW2 (G.symm yz))
      · exact byC (fun h => nb12 ⟨G.symm yz,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact fE (noU2W2 (G.symm yz))
      · exact fE (noW1W2 (G.symm yz))
      · exact fE (G.irr _ yz)
    · intro a' ha' b' hb' c' hc' ab ac bc
      simp only [W,mem_cons,not_mem_nil,or_false] at ha' hb' hc'
      rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
        rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
        rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact G.irr _ ab | exact G.irr _ ac | exact G.irr _ bc
        | exact noU ab | exact noU ac | exact noU bc
        | exact noU (G.symm ab) | exact noU (G.symm ac) | exact noU (G.symm bc)
        | exact noXW1 ab | exact noXW1 ac | exact noXW1 bc
        | exact noXW1 (G.symm ab) | exact noXW1 (G.symm ac) | exact noXW1 (G.symm bc)
        | exact noXW2 ab | exact noXW2 ac | exact noXW2 bc
        | exact noXW2 (G.symm ab) | exact noXW2 (G.symm ac) | exact noXW2 (G.symm bc)
        | exact noW1W2 ab | exact noW1W2 ac | exact noW1W2 bc
        | exact noW1W2 (G.symm ab) | exact noW1W2 (G.symm ac) | exact noW1W2 (G.symm bc)
  have okW : ∀ z∈W,Eligible E R z := by
    intro z hz;simp only [W,mem_cons,not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact xOK
    · exact ⟨fun t ht e => fE (u1Iso ht e),fun t ht _ _ e => fE (u1Iso ht e)⟩
    · exact ⟨fun t ht e => fE (u2Iso ht e),fun t ht _ _ e => fE (u2Iso ht e)⟩
    · exact ⟨fun t ht e => fE (w1Iso ht e),fun t ht _ _ e => fE (w1Iso ht e)⟩
    · exact ⟨fun t ht e => fE (w2Iso ht e),fun t ht _ _ e => fE (w2Iso ht e)⟩
  have mix : ∀ y∈W,∀ z∈W,∀ t∈R,E y z → E y t → ¬ E z t := by
    intro y hy z hz t ht yz yt zt
    simp only [W,mem_cons,not_mem_nil,or_false] at hy hz
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact G.irr _ yz
      · exact u1Iso ht zt
      · exact u2Iso ht zt
      · exact w1Iso ht zt
      · exact w2Iso ht zt
    · exact u1Iso ht yt
    · exact u2Iso ht yt
    · exact w1Iso ht yt
    · exact w2Iso ht yt
  have freeWR := append_free (E := E) G.symm (free_subset G.safe (fun _ h => (inR h).1)) freeW okW mix;have fresh {z : V} (hz : z∈X) : z∉R := fun h => G.exterior z hz (inR h).1
  have ndWR : (W++R).Nodup := nodup_append.2 ⟨by simp [W,nx1,nx2,nxw1,nxw2,neU12,neU1W1,neU1W2,neU2W1,neU2W2,neW1W2],(ndF G.distinct),fun y hy z hz eq => by
        simp only [W,mem_cons,not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact fresh hx (eq▸hz)
        · exact fresh hu1 (eq▸hz)
        · exact fresh hu2 (eq▸hz)
        · exact fresh hw1 (eq▸hz)
        · exact fresh hw2 (eq▸hz)⟩
  have lim := G.cap _ ndWR freeWR;simp only [W,length_append,length_cons,length_nil] at lim;omega
private theorem d12YC1 (G : Neighborhood E S X 13) (twelve : S.length=12)
    {p a y x u2 w : V} (hp : p∈S) (ha : a∈S) (nePA : p≠a)
    (hy : y∈compatible E S X) (hx : x∈X) (hu2 : u2∈X) (hw : w∈X)
    (sx : Single E S x p) (su2 : Single E S u2 a)
    (bwp : Bare E w p) (bwa : Bare E w a) (c4 : cost E S w ≤ 4)
    (nyx : y≠x) (nyu2 : y≠u2) (nyw : y≠w)
    (noYX : ¬ E y x) (noYU2 : ¬ Bare E y u2) (noXU2 : ¬ Bare E x u2) :
    Bare E y w := by
  classical
  let D := [p,a];let R := select S (fun s => s∉D);let W := [y,x,u2,w]
  have lenR : R.length+2=12 := by
    let K := select S (fun s => s∈D)
    have perm : K.Perm D := (perm_ext_iff_of_nodup ((ndF G.distinct)) (by simp [D,nePA])).mpr (fun s => ⟨fun h => (ms.1 h).2,fun h => by
        simp only [D,mem_cons,not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> exact ms.2 ⟨by assumption,by simp [D]⟩⟩)
    have sp := length_split S (fun s => s∈D);have kl := perm.length_eq;simp only [D,length_cons,length_nil] at kl;change K.length+R.length=S.length at sp;omega
  have inR {s : V} (hs : s∈R) : s∈S∧s≠p∧s≠a := by simpa [R,D] using hs
  obtain ⟨yX,yOK⟩ := ms.1 hy;have xIso {s : V} (hs : s∈R) : ¬ E x s := fun e => (inR hs).2.1 (sx.2 s (ms.2 ⟨(inR hs).1,e⟩))
  have u2Iso {s : V} (hs : s∈R) : ¬ E u2 s := fun e => (inR hs).2.2 (su2.2 s (ms.2 ⟨(inR hs).1,e⟩))
  have wIso {s : V} (hs : s∈R) : ¬ E w s := fun e => by
    rcases d12ZeroR G hp ha nePA bwp bwa c4 s (inR hs).1 e with rfl | rfl
    · exact (inR hs).2.1 rfl
    · exact (inR hs).2.2 rfl
  have neXU2 : x≠u2 := fun eq => nePA ((sx.2 a (eq▸su2.1)).symm);have neXW : x≠w := fun eq => nePA ((sx.2 a (ms.2 ⟨ha,eq▸bwa.1⟩)).symm);have neU2W : u2≠w := fun eq => nePA (su2.2 p (ms.2 ⟨hp,eq▸bwp.1⟩))
  have noXW : ¬ E x w := fun e => bwp.2 ⟨x,G.symm e,G.symm (ms.1 sx.1).2⟩;have noU2W : ¬ E u2 w := fun e => bwa.2 ⟨u2,G.symm e,G.symm (ms.1 su2.1).2⟩;apply byC;intro nbYW
  have freeW : Free E W := by
    constructor
    · intro a' ha' b' hb' ab
      simp only [W,mem_cons,not_mem_nil,or_false] at ha' hb'
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl
      · exact fE (G.irr _ ab)
      · exact fE (noYX ab)
      · exact byC (fun h => noYU2 ⟨ab,h⟩)
      · exact byC (fun h => nbYW ⟨ab,h⟩)
      · exact fE (noYX (G.symm ab))
      · exact fE (G.irr _ ab)
      · exact byC (fun h => noXU2 ⟨ab,h⟩)
      · exact fE (noXW ab)
      · exact byC (fun h => noYU2 ⟨G.symm ab,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact byC (fun h => noXU2 ⟨G.symm ab,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact fE (G.irr _ ab)
      · exact fE (noU2W ab)
      · exact byC (fun h => nbYW ⟨G.symm ab,fun ⟨t,e1,e2⟩ => h ⟨t,e2,e1⟩⟩)
      · exact fE (noXW (G.symm ab))
      · exact fE (noU2W (G.symm ab))
      · exact fE (G.irr _ ab)
    · intro a' ha' b' hb' c' hc' ab ac bc
      simp only [W,mem_cons,not_mem_nil,or_false] at ha' hb' hc'
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
        rcases hc' with rfl | rfl | rfl | rfl <;>
        first
        | exact G.irr _ ab | exact G.irr _ ac | exact G.irr _ bc
        | exact noYX ab | exact noYX ac | exact noYX bc
        | exact noYX (G.symm ab) | exact noYX (G.symm ac) | exact noYX (G.symm bc)
        | exact noXW ab | exact noXW ac | exact noXW bc
        | exact noXW (G.symm ab) | exact noXW (G.symm ac) | exact noXW (G.symm bc)
        | exact noU2W ab | exact noU2W ac | exact noU2W bc
        | exact noU2W (G.symm ab) | exact noU2W (G.symm ac) | exact noU2W (G.symm bc)
  have okW : ∀ z∈W,Eligible E R z := by
    intro z hz;simp only [W,mem_cons,not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact eligible_subset yOK (fun t ht => (inR ht).1)
    · exact ⟨fun t ht e => fE (xIso ht e),fun t ht _ _ e => fE (xIso ht e)⟩
    · exact ⟨fun t ht e => fE (u2Iso ht e),fun t ht _ _ e => fE (u2Iso ht e)⟩
    · exact ⟨fun t ht e => fE (wIso ht e),fun t ht _ _ e => fE (wIso ht e)⟩
  have mix : ∀ a'∈W,∀ b'∈W,∀ t∈R,E a' b' → E a' t → ¬ E b' t := by
    intro a' ha' b' hb' t ht ab at' bt
    simp only [W,mem_cons,not_mem_nil,or_false] at ha' hb'
    rcases ha' with rfl | rfl | rfl | rfl
    · rcases hb' with rfl | rfl | rfl | rfl
      · exact G.irr _ ab
      · exact xIso ht bt
      · exact u2Iso ht bt
      · exact wIso ht bt
    · exact xIso ht at'
    · exact u2Iso ht at'
    · exact wIso ht at'
  have freeWR := append_free (E := E) G.symm (free_subset G.safe (fun _ h => (inR h).1)) freeW okW mix;have fresh {z : V} (hz : z∈X) : z∉R := fun h => G.exterior z hz (inR h).1
  have ndWR : (W++R).Nodup := nodup_append.2 ⟨by simp [W,nyx,nyu2,nyw,neXU2,neXW,neU2W],(ndF G.distinct),fun a' ha' z hz eq => by
        simp only [W,mem_cons,not_mem_nil,or_false] at ha'
        rcases ha' with rfl | rfl | rfl | rfl
        · exact fresh yX (eq▸hz)
        · exact fresh hx (eq▸hz)
        · exact fresh hu2 (eq▸hz)
        · exact fresh hw (eq▸hz)⟩
  have lim := G.cap _ ndWR freeWR;simp only [W,length_append,length_cons,length_nil] at lim;omega
private theorem d12NoC4 (G : Neighborhood E S X 13) (twelve : S.length=12)
    {p a y1 y2 x1 x2 u1 u2 w : V} (hp : p∈S) (ha : a∈S) (nePA : p≠a)
    (hy1 : y1∈compatible E S X) (hy2 : y2∈compatible E S X) (neY : y1≠y2)
    (hx1 : x1∈X) (hx2 : x2∈X) (hu1 : u1∈X) (hu2 : u2∈X) (hw : w∈X)
    (sx1 : Single E S x1 p) (sx2 : Single E S x2 p)
    (su1 : Single E S u1 a) (su2 : Single E S u2 a)
    (bwp : Bare E w p) (bwa : Bare E w a) (c4 : cost E S w ≤ 4)
    (by1x1 : Bare E y1 x1) (by2x2 : Bare E y2 x2)
    (by1u1 : Bare E y1 u1) (by2u2 : Bare E y2 u2)
    (ny1x2 : y1≠x2) (ny1u2 : y1≠u2) (ny1w : y1≠w)
    (ny2x1 : y2≠x1) (ny2u1 : y2≠u1) (ny2w : y2≠w) : False := by
  have ey12 : E y1 y2 := compatible_adjacent G twelve hy1 hy2 neY;have noY1X2 : ¬ E y1 x2 := fun e => by2x2.2 ⟨y1,G.symm ey12,G.symm e⟩;have noY1U2 : ¬ E y1 u2 := fun e => by2u2.2 ⟨y1,G.symm ey12,G.symm e⟩
  have noX2U2 : ¬ E x2 u2 := fun e => by2x2.2 ⟨u2,by2u2.1,e⟩;have noY2X1 : ¬ E y2 x1 := fun e => by1x1.2 ⟨y2,ey12,G.symm e⟩;have noY2U1 : ¬ E y2 u1 := fun e => by1u1.2 ⟨y2,ey12,G.symm e⟩
  have noX1U1 : ¬ E x1 u1 := fun e => by1x1.2 ⟨u1,by1u1.1,e⟩
  have b1 : Bare E y1 w := d12YC1 G twelve hp ha nePA hy1 hx2 hu2 hw sx2 su2 bwp bwa c4 ny1x2 ny1u2 ny1w noY1X2 (fun b => noY1U2 b.1) (fun b => noX2U2 b.1)
  have b2 : Bare E y2 w := d12YC1 G twelve hp ha nePA hy2 hx1 hu1 hw sx1 su1 bwp bwa c4 ny2x1 ny2u1 ny2w noY2X1 (fun b => noY2U1 b.1) (fun b => noX1U1 b.1);exact b1.2 ⟨y2,ey12,G.symm b2.1⟩
private theorem d12OneDbl (G : Neighborhood E S X 13) (twelve : S.length=12)
    {L : List V} (ndL : L.Nodup) (subL : ∀ a∈L,a∈S)
    {u1 u2 : V → V} (spec : ∀ a∈L,u1 a∈X∧u2 a∈X∧u1 a≠u2 a∧Single E S (u1 a) a∧Single E S (u2 a) a∧¬ E (u1 a) (u2 a))
    (z : V) : (select L (fun a => Bare E z (u1 a)∧Bare E z (u2 a))).length ≤ 1 := by
  classical
  let K := select L (fun a => Bare E z (u1 a)∧Bare E z (u2 a));have ndK : K.Nodup := (ndF ndL)
  match eqK : K with
  | [] => change K.length ≤ 1;simp [eqK]
  | [_] => change K.length ≤ 1;simp [eqK]
  | a1 :: a2 :: rest =>
    exfalso
    have nd' : (a1 :: a2 :: rest).Nodup := eqK▸ndK;have neA : a1≠a2 := fun eq => (nodup_cons.1 nd').1 (by simp [eq]);obtain ⟨h1L,b11,b12⟩ := ms.1 (show a1∈K by simp [eqK])
    obtain ⟨h2L,b21,b22⟩ := ms.1 (show a2∈K by simp [eqK])
    obtain ⟨hu1X,hu2X,neU,su1,su2,noU⟩ := spec a1 h1L;obtain ⟨hv1X,hv2X,neV,sv1,sv2,noV⟩ := spec a2 h2L
    have disj := d12CorePair G twelve (subL a1 h1L) (subL a2 h2L) neA hu1X hu2X hv1X hv2X neU neV su1 su2 sv1 sv2 noU noV
    rcases disj with h | h | h | h
    · exact b11.2 ⟨u1 a2,b21.1,h.1⟩
    · exact b11.2 ⟨u2 a2,b22.1,h.1⟩
    · exact b12.2 ⟨u1 a2,b21.1,h.1⟩
    · exact b12.2 ⟨u2 a2,b22.1,h.1⟩
private theorem d12_case_y2 (C : Center74_d12 E v A P X)
    {pick1 pick2 : V → V}
    (bud : 4*total P (degreeGap13 E (v :: ((A++P)++X)))+2*excess E (A++P) X+total (A++P) (fun s => 8 - total X (fun x => points E (A++P) x s)) ≤ 2+2*(compatible E (A++P) X).length)
    (allPure : ∀ p∈P,Pure E p)
    (double_spec : ∀ {s : V},Double E (A++P) X s → pick1 s∈X∧pick2 s∈X∧pick1 s≠pick2 s∧Single E (A++P) (pick1 s) s∧Single E (A++P) (pick2 s) s)
    (single_spec : ∀ {s : V},HasSingle E (A++P) X s → pick1 s∈X∧Single E (A++P) (pick1 s) s)
    (acCardBound : 18 ≤ 2*(select A (fun a => Double E (A++P) X a∧¬ E (pick1 a) (pick2 a)∧∀ y∈compatible E (A++P) X,y≠pick1 a∧y≠pick2 a)).length +
      total A (fun a => 8 - total X (fun x => points E (A++P) x a))+2*(compatible E (A++P) X).length)
    (missLe : ∀ p∈P,(select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length ≤ 2*degreeGap13 E (v :: ((A++P)++X)) p)
    (h5HitBound : ∀ p∈P,(select (select A (fun a => Double E (A++P) X a∧¬ E (pick1 a) (pick2 a)∧∀ y∈compatible E (A++P) X,y≠pick1 a∧y≠pick2 a))
        (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E (A++P) w ≤ 4)).length ≤
      2*degreeGap13 E (v :: ((A++P)++X)) p +
      total (select (select X (fun w => 5 ≤ cost E (A++P) w)) (fun w => Bare E w p)) (fun w => hits E w A))
    (h5PerW : ∀ w∈select X (fun w => 5 ≤ cost E (A++P) w),hits E w P*hits E w A ≤ cost E (A++P) w - 4)
    (hy2 : (compatible E (A++P) X).length=2) : False := by
  classical
  let S := A++P;let world := v :: (S++X);let gap := degreeGap13 E world;let load := fun s => total X (fun x => points E S x s);let Y := compatible E S X;let H5 := select X (fun w => 5 ≤ cost E S w)
  let Ac := select A (fun a => Double E S X a∧¬ E (pick1 a) (pick2 a)∧∀ y∈Y,y≠pick1 a∧y≠pick2 a);have slen : S.length=12 := by simp [S,C.nine,C.threeP]
  have ndA : A.Nodup := (nodup_append.1 C.graph.distinct).1;have ndP : P.Nodup := (nodup_append.1 C.graph.distinct).2.1;have ndY : Y.Nodup := (ndF C.graph.distinctOutside);have ndAc : Ac.Nodup := (ndF ndA)
  have disjAP : ∀ a∈A,∀ p∈P,a≠p := (nodup_append.1 C.graph.distinct).2.2
  have yNotPure (y : V) (hy : y∈Y) (p : V) (hp : p∈P) : ¬ E y p := fun e =>
    (allPure p hp y e).2 ((ms.1 hy).2.1 p (mR hp) e)
  have yNotBareS (y : V) (hy : y∈Y) (s : V) (hs : s∈S) : ¬ Bare E y s := fun b =>
    b.2 ((ms.1 hy).2.1 s hs b.1)
  have acSpec {a : V} (ha : a∈Ac) : a∈A∧pick1 a∈X∧pick2 a∈X∧pick1 a≠pick2 a∧Single E S (pick1 a) a∧Single E S (pick2 a) a∧¬ E (pick1 a) (pick2 a)∧∀ y∈Y,y≠pick1 a∧y≠pick2 a := by
    obtain ⟨aA,hd,noE,noY⟩ := ms.1 ha;have sp := double_spec hd;exact ⟨aA,sp.1,sp.2.1,sp.2.2.1,sp.2.2.2.1,sp.2.2.2.2,noE,noY⟩
  have splitLoss : total S (fun s => 8 - load s)=total A (fun a => 8 - load a)+total P (fun p => 8 - load p) := total_append A P _
  have h5Sum : total H5 (fun w => cost E S w - 4)=excess E S X := (total_select X (fun w => 5 ≤ cost E S w) (fun w => cost E S w - 4) (fun w _ hn => by omega)).symm
  change Y.length=2 at hy2;change 4*total P gap+2*excess E S X+total S (fun s => 8 - load s) ≤ 2+2*Y.length at bud;change 18 ≤ 2*Ac.length+total A (fun a => 8 - load a)+2*Y.length at acCardBound
  change ∀ p∈P,(select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length ≤ 2*gap p at missLe
  change ∀ p∈P,(select Ac (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4)).length ≤ 2*gap p+total (select H5 (fun w => Bare E w p)) (fun w => hits E w A) at h5HitBound
  change ∀ w∈H5,hits E w P*hits E w A ≤ cost E S w - 4 at h5PerW;have exY2 := len2 hy2;obtain ⟨y1,y2,eqY⟩ := exY2;have nd12 : ([y1,y2] : List V).Nodup := eqY▸ndY
  have neY : y1≠y2 := fun e => (nodup_cons.1 nd12).1 (by simp [e]);have hy1 : y1∈Y := by simp [eqY]
  have hy2' : y2∈Y := by simp [eqY]
  have ey12 : E y1 y2 := compatible_adjacent C.graph slen hy1 hy2' neY
  have orientY2 {s x1 x2 : V} (hs : s∈S) (hx1 : x1∈X) (hx2 : x2∈X) (neX : x1≠x2) (sx1 : Single E S x1 s) (sx2 : Single E S x2 s) (noE : ¬ E x1 x2) (ny11 : y1≠x1) (ny12 : y1≠x2) (ny21 : y2≠x1) (ny22 : y2≠x2) :
      (Bare E y1 x1∧Bare E y2 x2)∨(Bare E y1 x2∧Bare E y2 x1) := by
    have b1 := d12HitDbl C.graph slen hs hy1 hx1 hx2 neX sx1 sx2 noE ny11 ny12;have b2 := d12HitDbl C.graph slen hs hy2' hx1 hx2 neX sx1 sx2 noE ny21 ny22
    rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
    · exact fE (b1.2 ⟨y2,ey12,C.graph.symm b2.1⟩)
    · exact .inl ⟨b1,b2⟩
    · exact .inr ⟨b1,b2⟩
    · exact fE (b1.2 ⟨y2,ey12,C.graph.symm b2.1⟩)
  by_cases exDoubleP : ∃ p∈P,Double E S X p
  ·
    obtain ⟨p,hpP,hdP⟩ := exDoubleP;obtain ⟨hx1,hx2,neX,sx1,sx2⟩ := double_spec hdP
    have noEX : ¬ E (pick1 p) (pick2 p) := fun e =>
      (allPure p hpP (pick1 p) (ms.1 sx1.1).2).2 ⟨pick2 p,e,C.graph.symm (ms.1 sx2.1).2⟩
    have nyX (y : V) (hy : y∈Y) (x : V) (sx : Single E S x p) : y≠x := fun eq =>
      yNotPure y hy p hpP (eq▸(ms.1 sx.1).2)
    have oriP := orientY2 (mR hpP) hx1 hx2 neX sx1 sx2 noEX (nyX y1 hy1 _ sx1) (nyX y1 hy1 _ sx2) (nyX y2 hy2' _ sx1) (nyX y2 hy2' _ sx2)
    have noCost4 : ∀ a∈Ac,¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4 := by
      intro a ha ⟨w,hwX,bwp,bwa,c4⟩
      obtain ⟨aA,hu1,hu2,neU,su1,su2,noU,noY⟩ := acSpec ha;have oriA := orientY2 (mL aA) hu1 hu2 neU su1 su2 noU (noY y1 hy1).1 (noY y1 hy1).2 (noY y2 hy2').1 (noY y2 hy2').2
      have ny1w : y1≠w := fun eq => yNotBareS y1 hy1 p (mR hpP) (eq▸bwp);have ny2w : y2≠w := fun eq => yNotBareS y2 hy2' p (mR hpP) (eq▸bwp);have nePA := (disjAP a aA p hpP).symm
      rcases oriP with ⟨p1,p2⟩ | ⟨p1,p2⟩ <;> rcases oriA with ⟨a1,a2⟩ | ⟨a1,a2⟩
      · exact d12NoC4 C.graph slen (mR hpP)
          (mL aA) nePA hy1 hy2' neY hx1 hx2 hu1 hu2 hwX sx1 sx2 su1 su2
          bwp bwa c4 p1 p2 a1 a2 (nyX y1 hy1 _ sx2) (noY y1 hy1).2 ny1w (nyX y2 hy2' _ sx1) (noY y2 hy2').1 ny2w
      · exact d12NoC4 C.graph slen (mR hpP)
          (mL aA) nePA hy1 hy2' neY hx1 hx2 hu2 hu1 hwX sx1 sx2 su2 su1
          bwp bwa c4 p1 p2 a1 a2 (nyX y1 hy1 _ sx2) (noY y1 hy1).1 ny1w (nyX y2 hy2' _ sx1) (noY y2 hy2').2 ny2w
      · exact d12NoC4 C.graph slen (mR hpP)
          (mL aA) nePA hy1 hy2' neY hx2 hx1 hu1 hu2 hwX sx2 sx1 su1 su2
          bwp bwa c4 p1 p2 a1 a2 (nyX y1 hy1 _ sx1) (noY y1 hy1).2 ny1w (nyX y2 hy2' _ sx2) (noY y2 hy2').1 ny2w
      · exact d12NoC4 C.graph slen (mR hpP)
          (mL aA) nePA hy1 hy2' neY hx2 hx1 hu2 hu1 hwX sx2 sx1 su2 su1
          bwp bwa c4 p1 p2 a1 a2 (nyX y1 hy1 _ sx1) (noY y1 hy1).1 ny1w (nyX y2 hy2' _ sx2) (noY y2 hy2').2 ny2w
    have allMiss : (select Ac (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4)).length=Ac.length := congrArg List.length (filter_eq_self.mpr fun a ha => by simp [noCost4 a ha])
    have hb := h5HitBound p hpP;rw [allMiss] at hb
    have hExc : total (select H5 (fun w => Bare E w p)) (fun w => hits E w A) ≤ excess E S X := by
      have per (w : V) (hw : w∈select H5 (fun w => Bare E w p)) : hits E w A ≤ cost E S w - 4 := by
        have wH5 := (ms.1 hw).1;have hp1 : 1 ≤ hits E w P := flag_mem hpP (ms.1 hw).2;have hpm := h5PerW w wH5;have h1 : hits E w A ≤ hits E w P*hits E w A := Nat.le_mul_of_pos_left _ hp1;omega
      have sm := total_le (xs := select H5 (fun w => Bare E w p)) per;have sp := total_split H5 (fun w => Bare E w p) (fun w => cost E S w - 4);omega
    have gp := total_mem hpP gap;omega
  ·
    push Not at exDoubleP
    have lossP6 : 6 ≤ total P (fun p => 8 - load p) := by
      have per (p : V) (hp : p∈P) : 2 ≤ 8 - load p := by
        have : load p ≤ 6 := (pivot_capacity C.graph slen (mR hp)).2 (exDoubleP p hp);omega
      have sm := total_le (xs := P) per;rw [total_const,C.threeP] at sm;exact sm
    have gapZero : total P gap=0 := by omega
    have excZero : excess E S X=0 := by omega
    have lossAZero : total A (fun a => 8 - load a)=0 := by omega
    have lossPEq6 : total P (fun p => 8 - load p)=6 := by omega
    have acGe7 : 7 ≤ Ac.length := by omega
    have allSingleP (p : V) (hp : p∈P) : HasSingle E S X p := by
      apply byC;intro noS
      have lo5 : load p ≤ 5 := pivCapNoS C.graph slen (mR hp) noS
      have perOther (q : V) (hq : q∈P) : 2+flag (q=p) ≤ 8 - load q := by
        by_cases eq : q=p
        · subst q;simp [flag];omega
        · have : load q ≤ 6 := (pivot_capacity C.graph slen (mR hq)).2 (exDoubleP q hq)
          simp [flag,eq];omega
      have sm := total_le (xs := P) perOther;rw [total_add,total_const,C.threeP,total_flag] at sm;have pos := length_pos_of_mem (ms.2 ⟨hp,rfl⟩ : p∈select P (fun q => q=p));omega
    have allCost4 (w : V) (hw : w∈X) : cost E S w ≤ 4 := by
      have := total_mem hw (fun x => cost E S x - 4);change cost E S w - 4 ≤ excess E S X at this;omega
    have allHelper (p : V) (hp : p∈P) (a : V) (ha : a∈Ac) : ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4 := by
      have gp0 : gap p=0 := by have := total_mem hp gap;omega
      have mp := missLe p hp;rw [gp0] at mp;have aA := (acSpec ha).1;apply byC;intro no
      have ex : ∃ w∈X,Bare E w p∧Bare E w a := by
        apply byC;intro no2
        have pos := length_pos_of_mem (ms.2 ⟨aA,no2⟩ : a∈select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a));omega
      obtain ⟨w,hwX,bwp,bwa⟩ := ex;exact no ⟨w,hwX,bwp,bwa,allCost4 w hwX⟩
    let hW : V → V → V := fun p a =>
      if h : ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4 then Classical.choose h else v
    have hW_spec {p a : V} (hp : p∈P) (ha : a∈Ac) : hW p a∈X∧Bare E (hW p a) p∧Bare E (hW p a) a∧cost E S (hW p a) ≤ 4 := by
      have ex := allHelper p hp a ha;simpa [hW,ex] using Classical.choose_spec ex
    obtain ⟨sy1,hsy1,ey1s⟩ := C.hit y1 (ms.1 hy1).1;obtain ⟨sy2,hsy2,ey2s⟩ := C.hit y2 (ms.1 hy2').1;have le12_1 := singleExt12 C.graph C.world hsy1 ey1s
    have le12_2 := singleExt12 C.graph C.world hsy2 ey2s;let helpers := P.flatMap (fun p => (select Ac (fun a => ¬ (Bare E (pick1 p) (pick1 a)∧Bare E (pick1 p) (pick2 a)))).map (hW p))
    have hLenHelpers : 18 ≤ helpers.length := by
      have perP (p : V) (hp : p∈P) : 6 ≤ (select Ac (fun a => ¬ (Bare E (pick1 p) (pick1 a)∧Bare E (pick1 p) (pick2 a)))).length := by
        have sp := length_split Ac (fun a => Bare E (pick1 p) (pick1 a)∧Bare E (pick1 p) (pick2 a))
        have le1 := d12OneDbl C.graph slen ndAc (fun a ha => mL (acSpec ha).1) (fun a ha => let s := acSpec ha;⟨s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1⟩) (pick1 p);omega
      rw [length_flatMap]
      have sm := total_le (xs := P) (f := fun _ => 6) (g := fun p => ((select Ac (fun a => ¬ (Bare E (pick1 p) (pick1 a)∧Bare E (pick1 p) (pick2 a)))).map (hW p)).length) (fun p hp => by rw [length_map];exact perP p hp)
      rw [total_const,C.threeP] at sm;exact sm
    have ndHelpers : helpers.Nodup := by
      refine ndFlatMap ndP (fun p hp => List.Nodup.map_on (fun a1 h1 a2 h2 eq => ?_) ((ndF ndAc))) ?_
      · have s1 := hW_spec hp (ms.1 h1).1
        have s2 := hW_spec hp (ms.1 h2).1;have a1A := (acSpec (ms.1 h1).1).1;have a2A := (acSpec (ms.1 h2).1).1
        rcases d12ZeroR C.graph (mR hp) (mL a1A) (disjAP a1 a1A p hp).symm s1.2.1 s1.2.2.1 s1.2.2.2 a2 (mL a2A) (eq▸s2.2.2.1.1) with h | h
        · exact fE (disjAP a2 a2A p hp h)
        · exact h.symm
      · intro p1 hp1 p2 hp2 neP x hx1 hx2
        obtain ⟨a1,ha1,rfl⟩ := mem_map.1 hx1;obtain ⟨a2,ha2,eq⟩ := mem_map.1 hx2;have s1 := hW_spec hp1 (ms.1 ha1).1;have s2 := hW_spec hp2 (ms.1 ha2).1;have a1A := (acSpec (ms.1 ha1).1).1
        rcases d12ZeroR C.graph (mR hp1) (mL a1A) (disjAP a1 a1A p1 hp1).symm s1.2.1 s1.2.2.1 s1.2.2.2 p2 (mR hp2) (eq▸s2.2.1.1) with h | h
        · exact neP h.symm
        · exact disjAP a1 a1A p2 hp2 h.symm
    have helpersHitY : ∀ w∈helpers,w∈nbrs E X y1∨w∈nbrs E X y2 := by
      intro w hw
      obtain ⟨p,hpP,hw'⟩ := mem_flatMap.1 hw;obtain ⟨a,haSel,rfl⟩ := mem_map.1 hw';obtain ⟨haAc,notBoth⟩ := ms.1 haSel;obtain ⟨aA,hu1,hu2,neU,su1,su2,noU,noY⟩ := acSpec haAc
      obtain ⟨hxP,sxP⟩ := single_spec (allSingleP p hpP);obtain ⟨hwX,bwp,bwa,c4⟩ := hW_spec hpP haAc;have nePA := (disjAP a aA p hpP).symm
      have hitOne := d12Four C.graph slen (mR hpP) (mL aA) nePA hxP hu1 hu2 hwX neU sxP su1 su2 bwp bwa c4 noU
      have oriA := orientY2 (mL aA) hu1 hu2 neU su1 su2 noU (noY y1 hy1).1 (noY y1 hy1).2 (noY y2 hy2').1 (noY y2 hy2').2;have ny1x : y1≠pick1 p := fun eq => yNotPure y1 hy1 p hpP (eq▸(ms.1 sxP.1).2)
      have ny2x : y2≠pick1 p := fun eq => yNotPure y2 hy2' p hpP (eq▸(ms.1 sxP.1).2);have ny1w : y1≠hW p a := fun eq => yNotBareS y1 hy1 p (mR hpP) (eq▸bwp)
      have ny2w : y2≠hW p a := fun eq => yNotBareS y2 hy2' p (mR hpP) (eq▸bwp)
      rcases hitOne with h1 | h2
      · have nh2 : ¬ Bare E (pick1 p) (pick2 a) := fun h => notBoth ⟨h1,h⟩
        rcases oriA with ⟨by1u1,by2u2⟩ | ⟨by1u2,by2u1⟩
        · have noY1X : ¬ E y1 (pick1 p) := fun e => by1u1.2 ⟨pick1 p,e,C.graph.symm h1.1⟩
          have noY1U2 : ¬ Bare E y1 (pick2 a) := fun b => by2u2.2 ⟨y1,C.graph.symm ey12,C.graph.symm b.1⟩
          have b := d12YC1 C.graph slen (mR hpP) (mL aA) nePA hy1 hxP hu2 hwX sxP su2 bwp bwa c4 ny1x (noY y1 hy1).2 ny1w noY1X noY1U2 nh2;exact .inl (ms.2 ⟨hwX,b.1⟩)
        · have noY2X : ¬ E y2 (pick1 p) := fun e => by2u1.2 ⟨pick1 p,e,C.graph.symm h1.1⟩
          have noY2U2 : ¬ Bare E y2 (pick2 a) := fun b => by1u2.2 ⟨y2,ey12,C.graph.symm b.1⟩
          have b := d12YC1 C.graph slen (mR hpP) (mL aA) nePA hy2' hxP hu2 hwX sxP su2 bwp bwa c4 ny2x (noY y2 hy2').2 ny2w noY2X noY2U2 nh2;exact .inr (ms.2 ⟨hwX,b.1⟩)
      · have nh1 : ¬ Bare E (pick1 p) (pick1 a) := fun h => notBoth ⟨h,h2⟩
        rcases oriA with ⟨by1u1,by2u2⟩ | ⟨by1u2,by2u1⟩
        · have noY2X : ¬ E y2 (pick1 p) := fun e => by2u2.2 ⟨pick1 p,e,C.graph.symm h2.1⟩
          have noY2U1 : ¬ Bare E y2 (pick1 a) := fun b => by1u1.2 ⟨y2,ey12,C.graph.symm b.1⟩
          have b := d12YC1 C.graph slen (mR hpP) (mL aA) nePA hy2' hxP hu1 hwX sxP su1 bwp bwa c4 ny2x (noY y2 hy2').1 ny2w noY2X noY2U1 nh1;exact .inr (ms.2 ⟨hwX,b.1⟩)
        · have noY1X : ¬ E y1 (pick1 p) := fun e => by1u2.2 ⟨pick1 p,e,C.graph.symm h2.1⟩
          have noY1U1 : ¬ Bare E y1 (pick1 a) := fun b => by2u1.2 ⟨y1,C.graph.symm ey12,C.graph.symm b.1⟩
          have b := d12YC1 C.graph slen (mR hpP) (mL aA) nePA hy1 hxP hu1 hwX sxP su1 bwp bwa c4 ny1x (noY y1 hy1).1 ny1w noY1X noY1U1 nh1;exact .inl (ms.2 ⟨hwX,b.1⟩)
    let coreS := Ac.flatMap (fun a => [pick1 a,pick2 a])
    have hLenCoreS : 14 ≤ coreS.length := by
      rw [length_flatMap];have eq2 : Ac.map (fun a => ([pick1 a,pick2 a] : List V).length)=Ac.map (fun _ => 2) := rfl;rw [eq2];have h2 : (Ac.map (fun _ => 2)).sum=Ac.length*2 := total_const Ac 2;omega
    have ndCoreS : coreS.Nodup := by
      refine ndFlatMap ndAc (fun a ha => by simp [(acSpec ha).2.2.2.1]) ?_
      intro a1 h1 a2 h2 neA x hx1 hx2
      simp only [mem_cons,not_mem_nil,or_false] at hx1 hx2;have s1 := acSpec h1;have s2 := acSpec h2
      rcases hx1 with rfl | rfl <;> rcases hx2 with eq | eq
      · exact neA (s1.2.2.2.2.1.2 a2 (eq▸s2.2.2.2.2.1.1)).symm
      · exact neA (s1.2.2.2.2.1.2 a2 (eq▸s2.2.2.2.2.2.1.1)).symm
      · exact neA (s1.2.2.2.2.2.1.2 a2 (eq▸s2.2.2.2.2.1.1)).symm
      · exact neA (s1.2.2.2.2.2.1.2 a2 (eq▸s2.2.2.2.2.2.1.1)).symm
    have coreHitY : ∀ u∈coreS,u∈nbrs E X y1∨u∈nbrs E X y2 := by
      intro u hu
      obtain ⟨a,haAc,huA⟩ := mem_flatMap.1 hu;obtain ⟨aA,hu1,hu2,neU,su1,su2,noU,noY⟩ := acSpec haAc;have oriA := orientY2 (mL aA) hu1 hu2 neU su1 su2 noU (noY y1 hy1).1 (noY y1 hy1).2 (noY y2 hy2').1 (noY y2 hy2').2
      simp only [mem_cons,not_mem_nil,or_false] at huA
      rcases huA with rfl | rfl <;> rcases oriA with ⟨b1,b2⟩ | ⟨b1,b2⟩
      · exact .inl (ms.2 ⟨hu1,b1.1⟩)
      · exact .inr (ms.2 ⟨hu1,b2.1⟩)
      · exact .inr (ms.2 ⟨hu2,b2.1⟩)
      · exact .inl (ms.2 ⟨hu2,b1.1⟩)
    have disjHC : ∀ w∈helpers,∀ u∈coreS,w≠u := by
      intro w hw u hu eq;subst u
      obtain ⟨p,hpP,hw'⟩ := mem_flatMap.1 hw;obtain ⟨a1,ha1,rfl⟩ := mem_map.1 hw';obtain ⟨a2,ha2,huA⟩ := mem_flatMap.1 hu;have sp := hW_spec hpP (ms.1 ha1).1;have s2 := acSpec ha2
      simp only [mem_cons,not_mem_nil,or_false] at huA
      rcases huA with eq | eq
      · exact disjAP a2 s2.1 p hpP (s2.2.2.2.2.1.2 p (ms.2 ⟨mR hpP,eq.symm▸sp.2.1.1⟩)).symm
      · exact disjAP a2 s2.1 p hpP (s2.2.2.2.2.2.1.2 p (ms.2 ⟨mR hpP,eq.symm▸sp.2.1.1⟩)).symm
    have ndBoth : (helpers++coreS).Nodup := nodup_append.2 ⟨ndHelpers,ndCoreS,disjHC⟩
    have subBoth : helpers++coreS⊆nbrs E X y1++nbrs E X y2 := fun z hz =>
      (mem_append.1 hz).elim (fun h => (helpersHitY z h).elim (mL) (mR)) (fun h => (coreHitY z h).elim (mL) (mR))
    have hlen := ndBoth.length_le_of_subset subBoth;rw [length_append,length_append] at hlen;omega
private theorem d12PerBare (C : Center74_d12 E v A P X)
    {Ac : List V} {u1 u2 x1 x2 pick1 : V → V} {hW4 : V → V → V}
    (allPure : ∀ p∈P,Pure E p) (ndAc : Ac.Nodup)
    (single_spec : ∀ {s : V},HasSingle E (A++P) X s → pick1 s∈X∧Single E (A++P) (pick1 s) s)
    (hW4_spec : ∀ {p a : V},a∈select Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E (A++P) w ≤ 4) → hW4 p a∈X∧Bare E (hW4 p a) p∧Bare E (hW4 p a) a∧cost E (A++P) (hW4 p a) ≤ 4)
    (uSpec : ∀ {a : V},a∈Ac → a∈A∧u1 a∈X∧u2 a∈X∧u1 a≠u2 a∧Single E (A++P) (u1 a) a∧Single E (A++P) (u2 a) a∧¬ E (u1 a) (u2 a)∧∀ y∈compatible E (A++P) X,y≠u1 a∧y≠u2 a∧Bare E y (u1 a))
    (xSpec : ∀ {p : V},p∈select P (Double E (A++P) X) → p∈P∧x1 p∈X∧x2 p∈X∧x1 p≠x2 p∧Single E (A++P) (x1 p) p∧Single E (A++P) (x2 p) p∧¬ E (x1 p) (x2 p) ∧
      ∀ y∈compatible E (A++P) X,y≠x1 p∧y≠x2 p∧Bare E y (x1 p))
    (a : V) (ha : a∈Ac) (u : V) (su : Single E (A++P) u a) :
    (select (compatible E (A++P) X) (fun y => Bare E u y)).length +
    total Ac (fun b => flag (a≠b∧Bare E u (u1 b))+flag (a≠b∧Bare E u (u2 b))) +
    total (select P (Double E (A++P) X)) (fun p => flag (Bare E u (x1 p))+flag (Bare E u (x2 p))) +
    total (select P (fun p => ¬ Double E (A++P) X p∧HasSingle E (A++P) X p)) (fun p => flag (Bare E u (pick1 p))) +
    total P (fun p => (select (select Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E (A++P) w ≤ 4)) (fun b => a≠b∧Bare E u (hW4 p b))).length) ≤ 11 := by
  classical
  let S := A++P;let Y := compatible E S X;let P_D := select P (Double E S X);let P_1 := select P (fun p => ¬ Double E S X p∧HasSingle E S X p)
  let A4 : V → List V := fun p => select Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4);have ndP : P.Nodup := (nodup_append.1 C.graph.distinct).2.1;have ndY : Y.Nodup := (ndF C.graph.distinctOutside)
  have ndPd : P_D.Nodup := (ndF ndP);have ndP1 : P_1.Nodup := (ndF ndP);have disjAP : ∀ a∈A,∀ p∈P,a≠p := (nodup_append.1 C.graph.distinct).2.2
  have yNotPure (y : V) (hy : y∈Y) (p : V) (hp : p∈P) : ¬ E y p := fun e =>
    (allPure p hp y e).2 ((ms.1 hy).2.1 p (mR hp) e)
  have yNotBareS (y : V) (hy : y∈Y) (s : V) (hs : s∈S) : ¬ Bare E y s := fun b =>
    b.2 ((ms.1 hy).2.1 s hs b.1)
  have aA := (uSpec ha).1;have le11 := singleBare11 C.graph C.world C.worldCovers C.extV (mL aA) (ms.1 su.1).2 (fun s hs e => su.2 s (ms.2 ⟨hs,e⟩)) (C.coreSpoke a aA)
  let L_Y := select Y (fun y => Bare E u y);let L_C := Ac.flatMap (fun b => select [u1 b,u2 b] (fun z => a≠b∧Bare E u z));let L_D := P_D.flatMap (fun p => select [x1 p,x2 p] (fun z => Bare E u z))
  let L_1 := (select P_1 (fun p => Bare E u (pick1 p))).map pick1;let L_H := P.flatMap (fun p => (select (A4 p) (fun b => a≠b∧Bare E u (hW4 p b))).map (hW4 p))
  have memLY {z : V} (hz : z∈L_Y) : z∈X∧Eligible E S z∧Bare E u z := by
    obtain ⟨zY,bu⟩ := ms.1 hz;exact ⟨(ms.1 zY).1,(ms.1 zY).2,bu⟩
  have memLC {z : V} (hz : z∈L_C) : ∃ b∈Ac,z∈X∧Single E S z b∧Bare E u z∧∀ y∈Y,y≠z := by
    obtain ⟨b,hb,hz'⟩ := mem_flatMap.1 hz;obtain ⟨hz2,_,buz⟩ := ms.1 hz';have sp := uSpec hb;simp only [mem_cons,not_mem_nil,or_false] at hz2
    rcases hz2 with rfl | rfl
    · exact ⟨b,hb,sp.2.1,sp.2.2.2.2.1,buz,fun y hy => (sp.2.2.2.2.2.2.2 y hy).1⟩
    · exact ⟨b,hb,sp.2.2.1,sp.2.2.2.2.2.1,buz,fun y hy => (sp.2.2.2.2.2.2.2 y hy).2.1⟩
  have memLD {z : V} (hz : z∈L_D) : ∃ p∈P_D,z∈X∧Single E S z p∧Bare E u z := by
    obtain ⟨p,hp,hz'⟩ := mem_flatMap.1 hz;obtain ⟨hz2,buz⟩ := ms.1 hz';have sp := xSpec hp;simp only [mem_cons,not_mem_nil,or_false] at hz2
    rcases hz2 with rfl | rfl
    · exact ⟨p,hp,sp.2.1,sp.2.2.2.2.1,buz⟩
    · exact ⟨p,hp,sp.2.2.1,sp.2.2.2.2.2.1,buz⟩
  have memL1 {z : V} (hz : z∈L_1) : ∃ p∈P_1,z∈X∧Single E S z p∧Bare E u z := by
    obtain ⟨p,hp,rfl⟩ := mem_map.1 hz;obtain ⟨hp1,buz⟩ := ms.1 hp;have sp := single_spec (ms.1 hp1).2.2;exact ⟨p,hp1,sp.1,sp.2,buz⟩
  have memLH {z : V} (hz : z∈L_H) : ∃ p∈P,∃ b∈A4 p,z=hW4 p b∧z∈X∧Bare E z p∧Bare E z b∧cost E S z ≤ 4∧Bare E u z := by
    obtain ⟨p,hp,hz'⟩ := mem_flatMap.1 hz;obtain ⟨b,hb,rfl⟩ := mem_map.1 hz';obtain ⟨hb4,_,buz⟩ := ms.1 hb;have sp := hW4_spec hb4;exact ⟨p,hp,b,hb4,rfl,sp.1,sp.2.1,sp.2.2.1,sp.2.2.2,buz⟩
  have ndLY : L_Y.Nodup := (ndF ndY)
  have ndLC : L_C.Nodup := ndFlatMap ndAc (fun b hb => (show [u1 b,u2 b].Nodup by simp [(uSpec hb).2.2.2.1]).sublist List.filter_sublist) ( fun b1 h1 b2 h2 neB z hz1 hz2 => by
       have s1 := uSpec h1;have s2 := uSpec h2;have m1 := (ms.1 hz1).1;have m2 := (ms.1 hz2).1;simp only [mem_cons,not_mem_nil,or_false] at m1 m2
       rcases m1 with rfl | rfl <;> rcases m2 with eq | eq
       · exact neB (s1.2.2.2.2.1.2 b2 (eq▸s2.2.2.2.2.1.1)).symm
       · exact neB (s1.2.2.2.2.1.2 b2 (eq▸s2.2.2.2.2.2.1.1)).symm
       · exact neB (s1.2.2.2.2.2.1.2 b2 (eq▸s2.2.2.2.2.1.1)).symm
       · exact neB (s1.2.2.2.2.2.1.2 b2 (eq▸s2.2.2.2.2.2.1.1)).symm)
  have ndLD : L_D.Nodup := ndFlatMap ndPd (fun p hp => (show [x1 p,x2 p].Nodup by simp [(xSpec hp).2.2.2.1]).sublist List.filter_sublist) ( fun p1 h1 p2 h2 neP z hz1 hz2 => by
       have s1 := xSpec h1;have s2 := xSpec h2;have m1 := (ms.1 hz1).1;have m2 := (ms.1 hz2).1;simp only [mem_cons,not_mem_nil,or_false] at m1 m2
       rcases m1 with rfl | rfl <;> rcases m2 with eq | eq
       · exact neP (s1.2.2.2.2.1.2 p2 (eq▸s2.2.2.2.2.1.1)).symm
       · exact neP (s1.2.2.2.2.1.2 p2 (eq▸s2.2.2.2.2.2.1.1)).symm
       · exact neP (s1.2.2.2.2.2.1.2 p2 (eq▸s2.2.2.2.2.1.1)).symm
       · exact neP (s1.2.2.2.2.2.1.2 p2 (eq▸s2.2.2.2.2.2.1.1)).symm)
  have ndL1 : L_1.Nodup := List.Nodup.map_on (fun p1 h1 p2 h2 eq => by
    have s1 := single_spec (ms.1 (ms.1 h1).1).2.2;have s2 := single_spec (ms.1 (ms.1 h2).1).2.2;exact (s1.2.2 p2 (eq▸s2.2.1)).symm) ((ndF ndP1))
  have ndLH : L_H.Nodup := ndFlatMap ndP (fun p hp => List.Nodup.map_on (fun b1 h1 b2 h2 eq => by
        have s1 := hW4_spec (ms.1 h1).1;have s2 := hW4_spec (ms.1 h2).1;have b1A := (uSpec (ms.1 (ms.1 h1).1).1).1;have b2A := (uSpec (ms.1 (ms.1 h2).1).1).1
        rcases d12ZeroR C.graph (mR hp) (mL b1A) (disjAP b1 b1A p hp).symm s1.2.1 s1.2.2.1 s1.2.2.2 b2 (mL b2A) (eq▸s2.2.2.1.1) with h | h
        · exact fE (disjAP b2 b2A p hp h)
        · exact h.symm) (((ndF ndAc)).sublist List.filter_sublist)) (
     fun p1 h1 p2 h2 neP z hz1 hz2 => by
       obtain ⟨b1,hb1,rfl⟩ := mem_map.1 hz1;obtain ⟨b2,hb2,eq⟩ := mem_map.1 hz2;have s1 := hW4_spec (ms.1 hb1).1;have s2 := hW4_spec (ms.1 hb2).1;have b1A := (uSpec (ms.1 (ms.1 hb1).1).1).1
       rcases d12ZeroR C.graph (mR h1) (mL b1A) (disjAP b1 b1A p1 h1).symm s1.2.1 s1.2.2.1 s1.2.2.2 p2 (mR h2) (eq▸s2.2.1.1) with h | h
       · exact neP h.symm
       · exact disjAP b1 b1A p2 h2 h.symm)
  have disj_all : (L_Y++L_C++L_D++L_1++L_H).Nodup := by
    have dYC : ∀ x∈L_Y,∀ y∈L_C,x≠y := fun x hx y hy eq => by
      obtain ⟨_,_,_,_,_,noY⟩ := memLC hy;exact noY x (ms.1 hx).1 eq
    have dYD : ∀ x∈L_Y,∀ y∈L_D,x≠y := fun x hx y hy eq => by
      obtain ⟨p,hp,_,sy,_⟩ := memLD hy;exact yNotPure x (ms.1 hx).1 p (ms.1 hp).1 (eq▸(ms.1 sy.1).2)
    have dY1 : ∀ x∈L_Y,∀ y∈L_1,x≠y := fun x hx y hy eq => by
      obtain ⟨p,hp,_,sy,_⟩ := memL1 hy;exact yNotPure x (ms.1 hx).1 p (ms.1 hp).1 (eq▸(ms.1 sy.1).2)
    have dYH : ∀ x∈L_Y,∀ y∈L_H,x≠y := fun x hx y hy eq => by
      obtain ⟨p,hp,_,_,_,_,bwp,_,_,_⟩ := memLH hy;exact yNotBareS x (ms.1 hx).1 p (mR hp) (eq▸bwp)
    have dCD : ∀ x∈L_C,∀ y∈L_D,x≠y := fun x hx y hy eq => by
      obtain ⟨b,hb,_,sx,_,_⟩ := memLC hx;obtain ⟨p,hp,_,sy,_⟩ := memLD hy;exact disjAP b (uSpec hb).1 p (ms.1 hp).1 (sx.2 p (eq▸sy.1)).symm
    have dC1 : ∀ x∈L_C,∀ y∈L_1,x≠y := fun x hx y hy eq => by
      obtain ⟨b,hb,_,sx,_,_⟩ := memLC hx;obtain ⟨p,hp,_,sy,_⟩ := memL1 hy;exact disjAP b (uSpec hb).1 p (ms.1 hp).1 (sx.2 p (eq▸sy.1)).symm
    have dCH : ∀ x∈L_C,∀ y∈L_H,x≠y := fun x hx y hy eq => by
      obtain ⟨b,hb,_,sx,_,_⟩ := memLC hx;obtain ⟨p,hp,_,_,_,_,bwp,_,_,_⟩ := memLH hy;exact disjAP b (uSpec hb).1 p hp (sx.2 p (ms.2 ⟨mR hp,eq▸bwp.1⟩)).symm
    have dD1 : ∀ x∈L_D,∀ y∈L_1,x≠y := fun x hx y hy eq => by
      obtain ⟨p,hp,_,sx,_⟩ := memLD hx;obtain ⟨q,hq,_,sy,_⟩ := memL1 hy;have pq : p=q := (sx.2 q (eq▸sy.1)).symm;exact (ms.1 hq).2.1 (pq▸(ms.1 hp).2)
    have dDH : ∀ x∈L_D,∀ y∈L_H,x≠y := fun x hx y hy eq => by
      obtain ⟨p,hp,_,sx,_⟩ := memLD hx;obtain ⟨_,_,b,hb4,_,_,_,bwb,_,_⟩ := memLH hy;have bA := (uSpec (ms.1 hb4).1).1;exact disjAP b bA p (ms.1 hp).1 (sx.2 b (ms.2 ⟨mL bA,eq▸bwb.1⟩))
    have d1H : ∀ x∈L_1,∀ y∈L_H,x≠y := fun x hx y hy eq => by
      obtain ⟨p,hp,_,sx,_⟩ := memL1 hx;obtain ⟨_,_,b,hb4,_,_,_,bwb,_,_⟩ := memLH hy;have bA := (uSpec (ms.1 hb4).1).1;exact disjAP b bA p (ms.1 hp).1 (sx.2 b (ms.2 ⟨mL bA,eq▸bwb.1⟩))
    refine nodup_append.2 ⟨nodup_append.2 ⟨nodup_append.2 ⟨nodup_append.2 ⟨ndLY,ndLC,dYC⟩,ndLD,fun x hx y hy =>
        (mem_append.1 hx).elim (fun h => dYD x h y hy) (fun h => dCD x h y hy)⟩,
      ndL1,fun x hx y hy => (mem_append.1 hx).elim (fun h => (mem_append.1 h).elim (fun h1 => dY1 x h1 y hy) (fun h2 => dC1 x h2 y hy)) (fun h => dD1 x h y hy)⟩,
      ndLH,fun x hx y hy => (mem_append.1 hx).elim (fun h => (mem_append.1 h).elim (fun h1 => (mem_append.1 h1).elim (fun h2 => dYH x h2 y hy) (fun h2 => dCH x h2 y hy)) (fun h1 => dDH x h1 y hy)) (fun h => d1H x h y hy)⟩
  have subBare : L_Y++L_C++L_D++L_1++L_H⊆select X (Bare E u) := by
    intro z hz
    simp only [mem_append] at hz
    rcases hz with (((h | h) | h) | h) | h
    · exact ms.2 ⟨(memLY h).1,(memLY h).2.2⟩
    · obtain ⟨_,_,zX,_,buz,_⟩ := memLC h;exact ms.2 ⟨zX,buz⟩
    · obtain ⟨_,_,zX,_,buz⟩ := memLD h;exact ms.2 ⟨zX,buz⟩
    · obtain ⟨_,_,zX,_,buz⟩ := memL1 h;exact ms.2 ⟨zX,buz⟩
    · obtain ⟨_,_,_,_,_,zX,_,_,_,buz⟩ := memLH h;exact ms.2 ⟨zX,buz⟩
  have hlen := disj_all.length_le_of_subset subBare;simp only [L_Y,L_C,L_D,L_1,L_H,length_append,length_flatMap,length_map] at hlen
  have eqC : (Ac.map (fun b => (select [u1 b,u2 b] (fun z => a≠b∧Bare E u z)).length)).sum=total Ac (fun b => flag (a≠b∧Bare E u (u1 b))+flag (a≠b∧Bare E u (u2 b))) := by
    apply total_eq;intro b _;unfold select flag
    by_cases h0 : a=b <;> by_cases h1 : Bare E u (u1 b) <;> by_cases h2 : Bare E u (u2 b) <;> simp [h0,h1,h2]
  have eqD : (P_D.map (fun p => (select [x1 p,x2 p] (fun z => Bare E u z)).length)).sum=total P_D (fun p => flag (Bare E u (x1 p))+flag (Bare E u (x2 p))) := by
    apply total_eq;intro p _;unfold select flag
    by_cases h1 : Bare E u (x1 p) <;> by_cases h2 : Bare E u (x2 p) <;> simp [h1,h2]
  have eq1 : (select P_1 (fun p => Bare E u (pick1 p))).length=total P_1 (fun p => flag (Bare E u (pick1 p))) := (total_flag P_1 _).symm
  change _+_+_+_+total P (fun p => (select (A4 p) (fun b => a≠b∧Bare E u (hW4 p b))).length) ≤ _ at hlen;rw [eqC,eqD,eq1] at hlen;exact Nat.le_trans hlen le11
private theorem no_center74_d12 (C : Center74_d12 E v A P X) : False := by
  classical
  let S := A++P;let world := v :: (S++X);let gap := degreeGap13 E world;let load := fun s => total X (fun x => points E S x s);let Y := compatible E S X;have slen : S.length=12 := by simp [S,C.nine,C.threeP]
  have hb12 : Y.length ≤ 2∧4*total P gap+2*excess E S X+total S (fun s => 8 - load s) ≤ 2+2*Y.length∧(∀ p∈P,Pure E p) := budget_74_d12 C;obtain ⟨yLe2,bud,allPure⟩ := hb12
  have ndA : A.Nodup := (nodup_append.1 C.graph.distinct).1;have ndP : P.Nodup := (nodup_append.1 C.graph.distinct).2.1;have ndY : Y.Nodup := (ndF C.graph.distinctOutside)
  have disjAP : ∀ a∈A,∀ p∈P,a≠p := (nodup_append.1 C.graph.distinct).2.2
  have yNotPure (y : V) (hy : y∈Y) (p : V) (hp : p∈P) : ¬ E y p := fun e =>
    (allPure p hp y e).2 ((ms.1 hy).2.1 p (mR hp) e)
  have yNotBareS (y : V) (hy : y∈Y) (s : V) (hs : s∈S) : ¬ Bare E y s := fun b =>
    b.2 ((ms.1 hy).2.1 s hs b.1)
  let pick1 : V → V := fun s =>
    if h : Double E S X s then Classical.choose h
    else if h1 : HasSingle E S X s then Classical.choose h1 else v
  let pick2 : V → V := fun s =>
    if h : Double E S X s then Classical.choose (Classical.choose_spec h).2 else v
  have double_spec {s : V} (hd : Double E S X s) : pick1 s∈X∧pick2 s∈X∧pick1 s≠pick2 s∧Single E S (pick1 s) s∧Single E S (pick2 s) s := by
    have h1 := Classical.choose_spec hd;have h2 := Classical.choose_spec h1.2
    refine ⟨by simpa [pick1,hd] using h1.1,by simpa [pick2,hd] using h2.1,by simpa [pick1,pick2,hd] using h2.2.1,by simpa [pick1,hd] using h2.2.2.1,by simpa [pick2,hd] using h2.2.2.2⟩
  have single_spec {s : V} (hs : HasSingle E S X s) : pick1 s∈X∧Single E S (pick1 s) s := by
    by_cases hd : Double E S X s
    · have sp := double_spec hd;exact ⟨sp.1,sp.2.2.2.1⟩
    · simpa [pick1,hd,hs] using Classical.choose_spec hs
  let Ac := select A (fun a => Double E S X a∧¬ E (pick1 a) (pick2 a)∧∀ y∈Y,y≠pick1 a∧y≠pick2 a);have ndAc : Ac.Nodup := (ndF ndA)
  have acSpec {a : V} (ha : a∈Ac) : a∈A∧pick1 a∈X∧pick2 a∈X∧pick1 a≠pick2 a∧Single E S (pick1 a) a∧Single E S (pick2 a) a∧¬ E (pick1 a) (pick2 a)∧∀ y∈Y,y≠pick1 a∧y≠pick2 a := by
    obtain ⟨aA,hd,noE,noY⟩ := ms.1 ha;have sp := double_spec hd;exact ⟨aA,sp.1,sp.2.1,sp.2.2.1,sp.2.2.2.1,sp.2.2.2.2,noE,noY⟩
  have splitLoss : total S (fun s => 8 - load s)=total A (fun a => 8 - load a)+total P (fun p => 8 - load p) := total_append A P _
  have acCardBound : 18 ≤ 2*Ac.length+total A (fun a => 8 - load a)+2*Y.length := by
    have badPer (a : V) (ha : a∈A) : 2 ≤ 2*flag (Double E S X a∧¬ E (pick1 a) (pick2 a)∧∀ y∈Y,y≠pick1 a∧y≠pick2 a)+(8 - load a)+2*total Y (fun y => flag (Single E S y a)) := by
      by_cases hd : Double E S X a
      · have sp := double_spec hd
        by_cases noY : ∀ y∈Y,y≠pick1 a∧y≠pick2 a
        · have noE : ¬ E (pick1 a) (pick2 a) := fun e =>
            (noY (pick1 a) (ms.2 ⟨sp.1,eligAdjS C.graph sp.2.2.2.1 sp.2.2.2.2 e⟩)).1 rfl
          simp only [flag,if_pos (show Double E S X a∧¬ E (pick1 a) (pick2 a)∧∀ y∈Y,y≠pick1 a∧y≠pick2 a from ⟨hd,noE,noY⟩)];omega
        · push Not at noY
          obtain ⟨y,hy,hyEq⟩ := noY
          have sg : Single E S y a := by
            rcases Classical.em (y=pick1 a) with rfl | hne
            · exact sp.2.2.2.1
            · rw [hyEq hne];exact sp.2.2.2.2
          have fm := flag_mem (p := fun y => Single E S y a) hy sg;omega
      · have lo : load a ≤ 6 := (pivot_capacity C.graph slen (mL ha)).2 hd;omega
    have sm := total_le (xs := A) badPer;rw [total_const,C.nine,total_add,total_add,total_scale,total_flag,total_scale,total_swap A Y] at sm
    have yOne : total Y (fun y => total A (fun a => flag (Single E S y a))) ≤ Y.length := by
      have smY := total_le (xs := Y) (f := fun y => total A (fun a => flag (Single E S y a))) (g := fun _ => 1) (fun y _ => by
        rw [total_flag]
        have le1 : (select A (fun a => Single E S y a)).length ≤ 1 := by
          cases eqL : select A (fun a => Single E S y a) with
          | nil => simp
          | cons a1 rest =>
            cases eqR : rest with
            | nil => simp
            | cons a2 tail =>
              exfalso
              have nd' : (a1 :: a2 :: tail).Nodup := eqR▸eqL▸((ndF ndA));have ne12 : a1≠a2 := fun e => (nodup_cons.1 nd').1 (by simp [e])
              have s1 := (ms.1 (show a1∈select A (fun a => Single E S y a) by simp [eqL])).2
              have s2 := (ms.1 (show a2∈select A (fun a => Single E S y a) by simp [eqL,eqR])).2
              exact ne12 (s2.2 a1 s1.1)
        omega)
      rw [total_const] at smY;omega
    change 18 ≤ 2*Ac.length+total A (fun a => 8 - load a)+_ at sm;omega
  have missLe (p : V) (hp : p∈P) : (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length ≤ 2*gap p := by
    have gp : gap p ≤ 1 := by have := total_mem hp gap;omega
    have m : (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length ≤ missingCap (gap p) := pureMiss C.graph C.world C.spokes (mR hp) (allPure p hp) ndA (fun a ha => mL ha) C.coreSpoke (show gap p ≤ 3 by omega)
    rcases (show gap p=0∨gap p=1 by omega) with g0 | g1
    · rw [g0] at m ⊢;simp [missingCap] at m ⊢;omega
    · rw [g1] at m ⊢;simp [missingCap] at m ⊢;omega
  let H5 := select X (fun w => 5 ≤ cost E S w)
  have h5Sum : total H5 (fun w => cost E S w - 4)=excess E S X := by
    have ts := total_select X (fun w => 5 ≤ cost E S w) (fun w => cost E S w - 4) (fun w _ hn => by omega)
    exact ts.symm
  have h5HitBound (p : V) (hp : p∈P) : (select Ac (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4)).length ≤ 2*gap p+total (select H5 (fun w => Bare E w p)) (fun w => hits E w A) := by
    have hsplit : (select Ac (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4)).length ≤ (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length +
        (select Ac (fun a => ∃ w∈select H5 (fun w => Bare E w p),Bare E w a)).length := by
      have le1 : (select Ac (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4)).length ≤ (select Ac (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length +
          (select Ac (fun a => ∃ w∈select H5 (fun w => Bare E w p),Bare E w a)).length := by
        rw [← total_flag,← total_flag,← total_flag,← total_add];apply total_le;intro a _
        by_cases ex : ∃ w∈X,Bare E w p∧Bare E w a
        · obtain ⟨w,hwX,bwp,bwa⟩ := ex
          by_cases c4 : cost E S w ≤ 4
          · have h4 : ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4 := ⟨w,hwX,bwp,bwa,c4⟩
            simp only [flag,if_neg (show ¬ ¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4 from fun hn => hn h4)];omega
          · have wH5 : w∈H5 := ms.2 ⟨hwX,by omega⟩
            have hmem : ∃ w∈select H5 (fun w => Bare E w p),Bare E w a := ⟨w,ms.2 ⟨wH5,bwp⟩,bwa⟩
            have hf1 : flag (¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4) ≤ 1 := by
              unfold flag;split <;> omega
            have hf2 : flag (∃ w∈select H5 (fun w => Bare E w p),Bare E w a)=1 := by
              simp only [flag,if_pos hmem]
            omega
        · have nh4 : ¬ ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4 :=
            fun ⟨w,hw,b1,b2,_⟩ => ex ⟨w,hw,b1,b2⟩
          simp only [flag,if_pos ex,if_pos nh4];omega
      have subA : (select Ac (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length ≤ (select A (fun a => ¬ ∃ w∈X,Bare E w p∧Bare E w a)).length := ((ndF ndAc)).length_le_of_subset (fun a ha =>
          ms.2 ⟨(ms.1 (ms.1 ha).1).1,(ms.1 ha).2⟩)
      omega
    have hc : (select Ac (fun a => ∃ w∈select H5 (fun w => Bare E w p),Bare E w a)).length ≤ total (select H5 (fun w => Bare E w p)) (fun w => hits E w A) := by
      have h1 : (select Ac (fun a => ∃ w∈select H5 (fun w => Bare E w p),Bare E w a)).length ≤ total Ac (fun a => total (select H5 (fun w => Bare E w p)) (fun w => flag (Bare E w a))) := by
        rw [← total_flag];apply total_le;intro a _
        by_cases ex : ∃ w∈select H5 (fun w => Bare E w p),Bare E w a
        · obtain ⟨w,hw,bwa⟩ := ex
          simp only [flag,if_pos (show ∃ w∈select H5 (fun w => Bare E w p),Bare E w a from ⟨w,hw,bwa⟩)];exact flag_mem (p := fun w => Bare E w a) hw bwa
        · simp only [flag,if_neg ex];omega
      rw [total_swap] at h1
      refine Nat.le_trans h1 (total_le fun w _ => ?_)
      rw [total_flag];unfold hits;rw [total_flag]
      exact ((ndF ndAc)).length_le_of_subset (fun a ha =>
        ms.2 ⟨(ms.1 (ms.1 ha).1).1,(ms.1 ha).2⟩)
    have mp := missLe p hp;omega
  have h5PerW (w : V) (hw : w∈H5) : hits E w P*hits E w A ≤ cost E S w - 4 := by
    have c5 := (ms.1 hw).2
    have cLe7 : cost E S w ≤ 7 := by
      have wm := total_mem (ms.1 hw).1 (fun x => cost E S x - 4);change cost E S w - 4 ≤ excess E S X at wm;omega
    have wh : 2*(hits E w A+hits E w P) ≤ cost E S w := weighted_hits (E := E) (A := A) (P := P) w;have hP3 : hits E w P=0∨hits E w P=1∨hits E w P=2∨hits E w P=3 := by omega
    rcases hP3 with h | h | h | h <;> rw [h] at wh ⊢ <;> omega
  have yNot2 : Y.length≠2 := fun hy2 => d12_case_y2 C bud allPure double_spec single_spec acCardBound missLe h5HitBound h5PerW hy2;have yLe1 : Y.length ≤ 1 := by omega
  let P_D := select P (Double E S X);let P_1 := select P (fun p => ¬ Double E S X p∧HasSingle E S X p);have ndPd : P_D.Nodup := (ndF ndP);have ndP1 : P_1.Nodup := (ndF ndP)
  have sp3 : P_D.length+P_1.length+(select P (fun p => ¬ HasSingle E S X p)).length=3 := by
    have s1 := length_split P (Double E S X);have s2 := length_split (select P (fun p => ¬ Double E S X p)) (HasSingle E S X)
    have eq1 : select (select P (fun p => ¬ Double E S X p)) (HasSingle E S X)=P_1 := by
      unfold P_1 select;rw [filter_filter];apply filter_congr;intro p _
      by_cases h1 : Double E S X p <;> by_cases h2 : HasSingle E S X p <;> simp [h1,h2]
    have eq2 : select (select P (fun p => ¬ Double E S X p)) (fun p => ¬ HasSingle E S X p)=select P (fun p => ¬ HasSingle E S X p) := by
      unfold select;rw [filter_filter];apply filter_congr;intro p _
      by_cases h2 : HasSingle E S X p
      · simp [h2]
      · have nd : ¬ Double E S X p := fun hd => h2 (let sp := double_spec hd;⟨pick1 p,sp.1,sp.2.2.2.1⟩)
        simp [h2,nd]
    change P_D.length+_=P.length at s1;rw [eq1,eq2] at s2;rw [C.threeP] at s1;omega
  have lossPBound : 2*P_1.length+3*(3 - P_D.length - P_1.length) ≤ total P (fun p => 8 - load p) := by
    have per (p : V) (hp : p∈P) : 2*flag (¬ Double E S X p∧HasSingle E S X p)+3*flag (¬ HasSingle E S X p) ≤ 8 - load p := by
      by_cases hd : Double E S X p
      · have hs : HasSingle E S X p := let sp := double_spec hd;⟨pick1 p,sp.1,sp.2.2.2.1⟩
        simp [flag,hd,hs]
      · by_cases hs : HasSingle E S X p
        · have lo : load p ≤ 6 := (pivot_capacity C.graph slen (mR hp)).2 hd
          simp [flag,hd,hs];omega
        · have lo : load p ≤ 5 := pivCapNoS C.graph slen (mR hp) hs
          simp [flag,hd,hs];omega
    have sm := total_le (xs := P) per;rw [total_add,total_scale,total_scale,total_flag,total_flag] at sm;change 2*P_1.length+3*(select P (fun p => ¬ HasSingle E S X p)).length ≤ _ at sm;omega
  have hp1le3 : P_1.length ≤ 3 := Nat.le_trans (length_filter_le ..) (by rw [C.threeP]);have pdGe1 : 1 ≤ P_D.length := by omega
  let A4 : V → List V := fun p => select Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4)
  let hW4 : V → V → V := fun p a =>
    if h : ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4 then Classical.choose h else v
  have hW4_spec {p a : V} (ha : a∈A4 p) : hW4 p a∈X∧Bare E (hW4 p a) p∧Bare E (hW4 p a) a∧cost E S (hW4 p a) ≤ 4 := by
    have ex := (ms.1 ha).2;simpa [hW4,ex] using Classical.choose_spec ex
  have a4Loss (p : V) (hp : p∈P) : Ac.length ≤ (A4 p).length+2*gap p+total (select H5 (fun w => Bare E w p)) (fun w => hits E w A) := by
    have sp := length_split Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4);have hb := h5HitBound p hp;change (A4 p).length+_=Ac.length at sp;omega
  have sumH5All : total P (fun p => total (select H5 (fun w => Bare E w p)) (fun w => hits E w A)) ≤ excess E S X := by
    have h1 : total P (fun p => total (select H5 (fun w => Bare E w p)) (fun w => hits E w A))=total P (fun p => total H5 (fun w => flag (Bare E w p)*hits E w A)) := by
      apply total_eq;intro p _
      have ts := total_select H5 (fun w => Bare E w p) (fun w => flag (Bare E w p)*hits E w A) (fun w _ hn => by simp [flag,hn])
      rw [ts];apply total_eq;intro w hw;simp [flag,(ms.1 hw).2]
    rw [h1,total_swap]
    have h2 : total H5 (fun w => total P (fun p => flag (Bare E w p)*hits E w A))=total H5 (fun w => hits E w P*hits E w A) := by
      apply total_eq;intro w _
      have eq : total P (fun p => flag (Bare E w p)*hits E w A)=total P (fun p => hits E w A*flag (Bare E w p)) := total_eq (fun p _ => Nat.mul_comm ..);rw [eq,total_scale,Nat.mul_comm];rfl
    rw [h2,← h5Sum];exact total_le h5PerW
  let u1 : V → V := fun a =>
    if h : ∃ y∈Y,Bare E y (pick2 a)∧¬ Bare E y (pick1 a) then pick2 a else pick1 a
  let u2 : V → V := fun a =>
    if h : ∃ y∈Y,Bare E y (pick2 a)∧¬ Bare E y (pick1 a) then pick1 a else pick2 a
  have uSpec {a : V} (ha : a∈Ac) : a∈A∧u1 a∈X∧u2 a∈X∧u1 a≠u2 a∧Single E S (u1 a) a∧Single E S (u2 a) a∧¬ E (u1 a) (u2 a)∧(∀ y∈Y,y≠u1 a∧y≠u2 a∧Bare E y (u1 a)) := by
    have sp := acSpec ha
    by_cases h : ∃ y∈Y,Bare E y (pick2 a)∧¬ Bare E y (pick1 a)
    · simp only [u1,u2,dif_pos h]
      obtain ⟨y0,hy0,b2,nb1⟩ := h
      refine ⟨sp.1,sp.2.2.1,sp.2.1,sp.2.2.2.1.symm,sp.2.2.2.2.2.1,sp.2.2.2.2.1,fun e => sp.2.2.2.2.2.2.1 (C.graph.symm e),fun y hy => ?_⟩
      have eq : y=y0 := of_short yLe1 hy hy0;subst eq;exact ⟨(sp.2.2.2.2.2.2.2 y hy).2,(sp.2.2.2.2.2.2.2 y hy).1,b2⟩
    · simp only [u1,u2,dif_neg h]
      refine ⟨sp.1,sp.2.1,sp.2.2.1,sp.2.2.2.1,sp.2.2.2.2.1,sp.2.2.2.2.2.1,sp.2.2.2.2.2.2.1,fun y hy => ?_⟩
      refine ⟨(sp.2.2.2.2.2.2.2 y hy).1,(sp.2.2.2.2.2.2.2 y hy).2,?_⟩
      have hit := d12HitDbl C.graph slen (mL sp.1) hy sp.2.1 sp.2.2.1 sp.2.2.2.1 sp.2.2.2.2.1 sp.2.2.2.2.2.1 sp.2.2.2.2.2.2.1 (sp.2.2.2.2.2.2.2 y hy).1 (sp.2.2.2.2.2.2.2 y hy).2
      rcases hit with b1 | b2
      · exact b1
      · exact byC (fun nb1 => h ⟨y,hy,b2,nb1⟩)
  let x1 : V → V := fun p =>
    if h : ∃ y∈Y,Bare E y (pick2 p)∧¬ Bare E y (pick1 p) then pick2 p else pick1 p
  let x2 : V → V := fun p =>
    if h : ∃ y∈Y,Bare E y (pick2 p)∧¬ Bare E y (pick1 p) then pick1 p else pick2 p
  have xSpec {p : V} (hp : p∈P_D) : p∈P∧x1 p∈X∧x2 p∈X∧x1 p≠x2 p∧Single E S (x1 p) p∧Single E S (x2 p) p∧¬ E (x1 p) (x2 p)∧(∀ y∈Y,y≠x1 p∧y≠x2 p∧Bare E y (x1 p)) := by
    obtain ⟨pP,hdP⟩ := ms.1 hp;have sp := double_spec hdP
    have noE : ¬ E (pick1 p) (pick2 p) := fun e =>
      (allPure p pP (pick1 p) (ms.1 sp.2.2.2.1.1).2).2 ⟨pick2 p,e,C.graph.symm (ms.1 sp.2.2.2.2.1).2⟩
    have ny (y : V) (hy : y∈Y) : y≠pick1 p∧y≠pick2 p := ⟨fun eq => yNotPure y hy p pP (eq▸(ms.1 sp.2.2.2.1.1).2),fun eq => yNotPure y hy p pP (eq▸(ms.1 sp.2.2.2.2.1).2)⟩
    by_cases h : ∃ y∈Y,Bare E y (pick2 p)∧¬ Bare E y (pick1 p)
    · simp only [x1,x2,dif_pos h]
      obtain ⟨y0,hy0,b2,nb1⟩ := h
      refine ⟨pP,sp.2.1,sp.1,sp.2.2.1.symm,sp.2.2.2.2,sp.2.2.2.1,fun e => noE (C.graph.symm e),fun y hy => ?_⟩
      have eq := of_short yLe1 hy hy0;subst eq;exact ⟨(ny y hy).2,(ny y hy).1,b2⟩
    · simp only [x1,x2,dif_neg h]
      refine ⟨pP,sp.1,sp.2.1,sp.2.2.1,sp.2.2.2.1,sp.2.2.2.2,noE,fun y hy => ?_⟩
      refine ⟨(ny y hy).1,(ny y hy).2,?_⟩
      have hit := d12HitDbl C.graph slen (mR pP) hy sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1 sp.2.2.2.2 noE (ny y hy).1 (ny y hy).2
      rcases hit with b1 | b2
      · exact b1
      · exact byC (fun nb1 => h ⟨y,hy,b2,nb1⟩)
  have perSingleBare (a : V) (ha : a∈Ac) (u : V) (su : Single E S u a) : (select Y (fun y => Bare E u y)).length+total Ac (fun b => flag (a≠b∧Bare E u (u1 b))+flag (a≠b∧Bare E u (u2 b))) +
      total P_D (fun p => flag (Bare E u (x1 p))+flag (Bare E u (x2 p))) +
      total P_1 (fun p => flag (Bare E u (pick1 p))) +
      total P (fun p => (select (A4 p) (fun b => a≠b∧Bare E u (hW4 p b))).length) ≤ 11 :=
    d12PerBare C allPure ndAc single_spec hW4_spec uSpec xSpec a ha u su
  have sumAllAc : total Ac (fun a => (select Y (fun y => Bare E (u1 a) y)).length+(select Y (fun y => Bare E (u2 a) y)).length)+total Ac (fun a => total Ac (fun b =>
        flag (a≠b∧Bare E (u1 a) (u1 b))+flag (a≠b∧Bare E (u1 a) (u2 b)) +
        flag (a≠b∧Bare E (u2 a) (u1 b))+flag (a≠b∧Bare E (u2 a) (u2 b)))) +
      total P_D (fun p => total Ac (fun a =>
        flag (Bare E (u1 a) (x1 p))+flag (Bare E (u1 a) (x2 p)) +
        flag (Bare E (u2 a) (x1 p))+flag (Bare E (u2 a) (x2 p)))) +
      total P_1 (fun p => total Ac (fun a =>
        flag (Bare E (u1 a) (pick1 p))+flag (Bare E (u2 a) (pick1 p)))) +
      total P (fun p => total Ac (fun a =>
        (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length +
        (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)) ≤ 22*Ac.length := by
    have sm1 := total_le (xs := Ac) (fun a ha => perSingleBare a ha (u1 a) (uSpec ha).2.2.2.2.1);have sm2 := total_le (xs := Ac) (fun a ha => perSingleBare a ha (u2 a) (uSpec ha).2.2.2.2.2.1)
    rw [total_add,total_add,total_add,total_add,total_const,total_swap Ac P_D,total_swap Ac P_1,total_swap Ac P] at sm1 sm2
    have eY : total Ac (fun a => (select Y (fun y => Bare E (u1 a) y)).length)+total Ac (fun a => (select Y (fun y => Bare E (u2 a) y)).length)=total Ac (fun a => (select Y (fun y => Bare E (u1 a) y)).length +
          (select Y (fun y => Bare E (u2 a) y)).length) := (total_add ..).symm
    have eC : total Ac (fun a => total Ac (fun b => flag (a≠b∧Bare E (u1 a) (u1 b))+flag (a≠b∧Bare E (u1 a) (u2 b)))) +
        total Ac (fun a => total Ac (fun b => flag (a≠b∧Bare E (u2 a) (u1 b))+flag (a≠b∧Bare E (u2 a) (u2 b)))) =
        total Ac (fun a => total Ac (fun b => flag (a≠b∧Bare E (u1 a) (u1 b))+flag (a≠b∧Bare E (u1 a) (u2 b))+flag (a≠b∧Bare E (u2 a) (u1 b))+flag (a≠b∧Bare E (u2 a) (u2 b)))) := by
      rw [← total_add];apply total_eq;intro a _;rw [← total_add];apply total_eq;intro b _;omega
    have eD : total P_D (fun p => total Ac (fun a => flag (Bare E (u1 a) (x1 p))+flag (Bare E (u1 a) (x2 p))))+total P_D (fun p => total Ac (fun a => flag (Bare E (u2 a) (x1 p))+flag (Bare E (u2 a) (x2 p)))) =
        total P_D (fun p => total Ac (fun a => flag (Bare E (u1 a) (x1 p))+flag (Bare E (u1 a) (x2 p))+flag (Bare E (u2 a) (x1 p))+flag (Bare E (u2 a) (x2 p)))) := by
      rw [← total_add];apply total_eq;intro p _;rw [← total_add];apply total_eq;intro a _;omega
    have e1 : total P_1 (fun p => total Ac (fun a => flag (Bare E (u1 a) (pick1 p))))+total P_1 (fun p => total Ac (fun a => flag (Bare E (u2 a) (pick1 p)))) =
        total P_1 (fun p => total Ac (fun a => flag (Bare E (u1 a) (pick1 p))+flag (Bare E (u2 a) (pick1 p)))) := by
      rw [← total_add];apply total_eq;intro p _;rw [← total_add]
    have eH : total P (fun p => total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length))+total P (fun p => total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)) =
        total P (fun p => total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length+(select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)) := by
      rw [← total_add];apply total_eq;intro p _;rw [← total_add]
    omega
  have lbCore : Ac.length*(Ac.length - 1) ≤ total Ac (fun a => total Ac (fun b =>
        flag (a≠b∧Bare E (u1 a) (u1 b))+flag (a≠b∧Bare E (u1 a) (u2 b)) +
        flag (a≠b∧Bare E (u2 a) (u1 b))+flag (a≠b∧Bare E (u2 a) (u2 b)))) := by
    have perA (a : V) (ha : a∈Ac) : Ac.length - 1 ≤ total Ac (fun b =>
        flag (a≠b∧Bare E (u1 a) (u1 b))+flag (a≠b∧Bare E (u1 a) (u2 b)) +
        flag (a≠b∧Bare E (u2 a) (u1 b))+flag (a≠b∧Bare E (u2 a) (u2 b))) := by
      have om := select_omit_length ndAc ha
      have eqO : (select Ac (·≠a)).length=total Ac (fun b => flag (a≠b)) := by
        rw [total_flag];unfold select;congr 1;apply filter_congr;intro b _
        by_cases h : b=a <;> simp [h,Ne.symm]
      have le1 := total_le (xs := Ac) (f := fun b => flag (a≠b)) (g := fun b => flag (a≠b∧Bare E (u1 a) (u1 b))+flag (a≠b∧Bare E (u1 a) (u2 b)) +
          flag (a≠b∧Bare E (u2 a) (u1 b))+flag (a≠b∧Bare E (u2 a) (u2 b))) (fun b hb => by
            by_cases eq : a=b
            · simp [flag,eq]
            · have sa := uSpec ha;have sb := uSpec hb
              have disj := d12CorePair C.graph slen (mL sa.1) (mL sb.1) eq sa.2.1 sa.2.2.1 sb.2.1 sb.2.2.1 sa.2.2.2.1 sb.2.2.2.1 sa.2.2.2.2.1 sa.2.2.2.2.2.1 sb.2.2.2.2.1 sb.2.2.2.2.2.1 sa.2.2.2.2.2.2.1 sb.2.2.2.2.2.2.1
              rcases disj with h | h | h | h <;> simp [flag,eq,h] <;> omega)
      omega
    have sm := total_le (xs := Ac) perA;rw [total_const] at sm;exact sm
  have lbY : Y.length*Ac.length+(select Ac (fun a => ∃ y∈Y,Bare E (u2 a) y)).length ≤ total Ac (fun a => (select Y (fun y => Bare E (u1 a) y)).length+(select Y (fun y => Bare E (u2 a) y)).length) := by
    have perA (a : V) (ha : a∈Ac) : Y.length+flag (∃ y∈Y,Bare E (u2 a) y) ≤ (select Y (fun y => Bare E (u1 a) y)).length+(select Y (fun y => Bare E (u2 a) y)).length := by
      have s1 : Y.length ≤ (select Y (fun y => Bare E (u1 a) y)).length := by
        have sm := total_le (xs := Y) (f := fun _ => 1) (g := fun y => flag (Bare E (u1 a) y)) (fun y hy => by simp [flag,bare_symm C.graph.symm ((uSpec ha).2.2.2.2.2.2.2 y hy).2.2])
        rw [total_const,total_flag] at sm;simpa using sm
      have s2 : flag (∃ y∈Y,Bare E (u2 a) y) ≤ (select Y (fun y => Bare E (u2 a) y)).length := by
        by_cases ex : ∃ y∈Y,Bare E (u2 a) y
        · obtain ⟨y,hy,bu⟩ := ex
          simp only [flag,if_pos (show ∃ y∈Y,Bare E (u2 a) y from ⟨y,hy,bu⟩)];exact length_pos_of_mem (ms.2 ⟨hy,bu⟩)
        · simp [flag,ex]
      omega
    have sm := total_le (xs := Ac) perA;rw [total_add,total_const,total_flag] at sm;rw [Nat.mul_comm Ac.length Y.length] at sm;exact sm
  let Gp : V → List V := fun p => select (A4 p) (fun a =>
    ¬ (Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a)) ∧
    ¬ (Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a)))
  have lbDoubleP (p : V) (hp : p∈P_D) : (A4 p).length ≤ (Gp p).length+(2 - Y.length)∧2*(A4 p).length+((A4 p).length - (Gp p).length)+(Gp p).length*((Gp p).length - 1) ≤
      total Ac (fun a => flag (Bare E (u1 a) (x1 p))+flag (Bare E (u1 a) (x2 p))+flag (Bare E (u2 a) (x1 p))+flag (Bare E (u2 a) (x2 p))) +
      total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length+(select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) := by
    have spP := xSpec hp;have ndA4 : (A4 p).Nodup := (ndF ndAc);have ndGp : (Gp p).Nodup := (ndF ndA4)
    have h1 := d12OneDbl C.graph slen ndA4 (fun a ha => mL (uSpec (ms.1 ha).1).1) (fun a ha => let s := uSpec (ms.1 ha).1;⟨s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1⟩) (x1 p)
    have h2 := d12OneDbl C.graph slen ndA4 (fun a ha => mL (uSpec (ms.1 ha).1).1) (fun a ha => let s := uSpec (ms.1 ha).1;⟨s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1⟩) (x2 p)
    have h1ZeroY : 1 ≤ Y.length → (select (A4 p) (fun a => Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a))).length=0 := by
      intro yPos
      obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp yPos;apply List.length_eq_zero_iff.mpr;apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨ha4,b11,_⟩ := ms.1 ha;have byx := (spP.2.2.2.2.2.2.2 y hy).2.2;have byu := ((uSpec (ms.1 ha4).1).2.2.2.2.2.2.2 y hy).2.2;exact byx.2 ⟨u1 a,byu.1,b11.1⟩
    have gpSize : (A4 p).length ≤ (Gp p).length+(2 - Y.length) := by
      have cov : (A4 p).length ≤ (Gp p).length+(select (A4 p) (fun a => Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a))).length+(select (A4 p) (fun a => Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a))).length := by
        have per (a : V) (_ : a∈A4 p) : 1 ≤ flag (¬ (Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a))∧¬ (Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a)))+flag (Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a)) +
            flag (Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a)) := by
          by_cases b1 : Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a) <;>
          by_cases b2 : Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a) <;> simp [flag,b1,b2]
        have sm := total_le (xs := A4 p) per;rw [total_const,total_add,total_add,total_flag,total_flag,total_flag] at sm;change (A4 p).length*1 ≤ (Gp p).length+_+_ at sm;omega
      by_cases yPos : 1 ≤ Y.length
      · have hz := h1ZeroY yPos;omega
      · omega
    have singleEdges : 2*(A4 p).length+((A4 p).length - (Gp p).length) ≤ total Ac (fun a => flag (Bare E (u1 a) (x1 p))+flag (Bare E (u1 a) (x2 p))+flag (Bare E (u2 a) (x1 p))+flag (Bare E (u2 a) (x2 p))) := by
      have per (a : V) (ha : a∈A4 p) : 2+flag (¬ (¬ (Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a))∧¬ (Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a)))) ≤ flag (Bare E (u1 a) (x1 p))+flag (Bare E (u1 a) (x2 p)) +
          flag (Bare E (u2 a) (x1 p))+flag (Bare E (u2 a) (x2 p)) := by
        have sa := uSpec (ms.1 ha).1;have sw := hW4_spec ha;have nePA := (disjAP a sa.1 p spP.1).symm
        have e1 := d12Four C.graph slen (mL sa.1) (mR spP.1) nePA.symm sa.2.1 spP.2.1 spP.2.2.1 sw.1 spP.2.2.2.1 sa.2.2.2.2.1 spP.2.2.2.2.1 spP.2.2.2.2.2.1 sw.2.2.1 sw.2.1 sw.2.2.2 spP.2.2.2.2.2.2.1
        have e2 := d12Four C.graph slen (mL sa.1) (mR spP.1) nePA.symm sa.2.2.1 spP.2.1 spP.2.2.1 sw.1 spP.2.2.2.1 sa.2.2.2.2.2.1 spP.2.2.2.2.1 spP.2.2.2.2.2.1 sw.2.2.1 sw.2.1 sw.2.2.2 spP.2.2.2.2.2.2.1
        have e3 := d12Four C.graph slen (mR spP.1) (mL sa.1) nePA spP.2.1 sa.2.1 sa.2.2.1 sw.1 sa.2.2.2.1 spP.2.2.2.2.1 sa.2.2.2.2.1 sa.2.2.2.2.2.1 sw.2.1 sw.2.2.1 sw.2.2.2 sa.2.2.2.2.2.2.1
        have e4 := d12Four C.graph slen (mR spP.1) (mL sa.1) nePA spP.2.2.1 sa.2.1 sa.2.2.1 sw.1 sa.2.2.2.1 spP.2.2.2.2.2.1 sa.2.2.2.2.1 sa.2.2.2.2.2.1 sw.2.1 sw.2.2.1 sw.2.2.2 sa.2.2.2.2.2.2.1
        have e3' : Bare E (u1 a) (x1 p)∨Bare E (u2 a) (x1 p) := e3.imp (bare_symm C.graph.symm) (bare_symm C.graph.symm)
        have e4' : Bare E (u1 a) (x2 p)∨Bare E (u2 a) (x2 p) := e4.imp (bare_symm C.graph.symm) (bare_symm C.graph.symm)
        have h1eq : (Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a))↔(Bare E (u1 a) (x1 p)∧Bare E (u2 a) (x1 p)) :=
          ⟨fun ⟨a,b⟩ => ⟨bare_symm C.graph.symm a,bare_symm C.graph.symm b⟩,fun ⟨a,b⟩ => ⟨bare_symm C.graph.symm a,bare_symm C.graph.symm b⟩⟩
        have h2eq : (Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a))↔(Bare E (u1 a) (x2 p)∧Bare E (u2 a) (x2 p)) :=
          ⟨fun ⟨a,b⟩ => ⟨bare_symm C.graph.symm a,bare_symm C.graph.symm b⟩,fun ⟨a,b⟩ => ⟨bare_symm C.graph.symm a,bare_symm C.graph.symm b⟩⟩
        rw [h1eq,h2eq]
        by_cases b11 : Bare E (u1 a) (x1 p) <;> by_cases b12 : Bare E (u1 a) (x2 p) <;>
        by_cases b21 : Bare E (u2 a) (x1 p) <;> by_cases b22 : Bare E (u2 a) (x2 p) <;>
        (simp only [flag,b11,b12,b21,b22,and_true,and_false,not_true_eq_false,not_false_eq_true,↓reduceIte] at e1 e2 e3' e4' ⊢;
         first | omega | (rcases e1 with h | h <;> exact fE h) | (rcases e2 with h | h <;> exact fE h) | (rcases e3' with h | h <;> exact fE h) | (rcases e4' with h | h <;> exact fE h))
      have sm := total_le (xs := A4 p) per;rw [total_add,total_const,total_flag] at sm
      have spG := length_split (A4 p) (fun a => ¬ (Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a))∧¬ (Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a)))
      have spAc := total_split Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4) (fun a => flag (Bare E (u1 a) (x1 p))+flag (Bare E (u1 a) (x2 p))+flag (Bare E (u2 a) (x1 p))+flag (Bare E (u2 a) (x2 p)))
      change (Gp p).length+_=(A4 p).length at spG;change total (A4 p) _+_=total Ac _ at spAc;omega
    have helperEdges : (Gp p).length*((Gp p).length - 1) ≤ total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length+(select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) := by
      let h1 : V → V := fun a => if Bare E (x1 p) (u1 a) then u1 a else u2 a;let h2 : V → V := fun a => if Bare E (x1 p) (u1 a) then u2 a else u1 a
      have hSpec {a : V} (ha : a∈Gp p) : Bare E (x1 p) (h1 a)∧¬ Bare E (x1 p) (h2 a)∧Bare E (x2 p) (h2 a)∧¬ Bare E (x2 p) (h1 a)∧h1 a∈X∧h2 a∈X∧Single E S (h1 a) a∧Single E S (h2 a) a := by
        obtain ⟨ha4,n1,n2⟩ := ms.1 ha;have sa := uSpec (ms.1 ha4).1;have sw := hW4_spec ha4;have nePA := (disjAP a sa.1 p spP.1).symm
        have e3 := d12Four C.graph slen (mR spP.1) (mL sa.1) nePA spP.2.1 sa.2.1 sa.2.2.1 sw.1 sa.2.2.2.1 spP.2.2.2.2.1 sa.2.2.2.2.1 sa.2.2.2.2.2.1 sw.2.1 sw.2.2.1 sw.2.2.2 sa.2.2.2.2.2.2.1
        have e4 := d12Four C.graph slen (mR spP.1) (mL sa.1) nePA spP.2.2.1 sa.2.1 sa.2.2.1 sw.1 sa.2.2.2.1 spP.2.2.2.2.2.1 sa.2.2.2.2.1 sa.2.2.2.2.2.1 sw.2.1 sw.2.2.1 sw.2.2.2 sa.2.2.2.2.2.2.1
        have e1 := d12Four C.graph slen (mL sa.1) (mR spP.1) nePA.symm sa.2.1 spP.2.1 spP.2.2.1 sw.1 spP.2.2.2.1 sa.2.2.2.2.1 spP.2.2.2.2.1 spP.2.2.2.2.2.1 sw.2.2.1 sw.2.1 sw.2.2.2 spP.2.2.2.2.2.2.1
        have e2 := d12Four C.graph slen (mL sa.1) (mR spP.1) nePA.symm sa.2.2.1 spP.2.1 spP.2.2.1 sw.1 spP.2.2.2.1 sa.2.2.2.2.2.1 spP.2.2.2.2.1 spP.2.2.2.2.2.1 sw.2.2.1 sw.2.1 sw.2.2.2 spP.2.2.2.2.2.2.1
        by_cases c : Bare E (x1 p) (u1 a)
        · have nc2 : ¬ Bare E (x1 p) (u2 a) := fun h => n1 ⟨c,h⟩
          have c22 : Bare E (x2 p) (u2 a) := by
            rcases e2 with h | h
            · exact fE (nc2 (bare_symm C.graph.symm h))
            · exact bare_symm C.graph.symm h
          have nc1 : ¬ Bare E (x2 p) (u1 a) := fun h => n2 ⟨h,c22⟩;simp only [h1,h2,if_pos c];exact ⟨c,nc2,c22,nc1,sa.2.1,sa.2.2.1,sa.2.2.2.2.1,sa.2.2.2.2.2.1⟩
        · have c12 : Bare E (x1 p) (u2 a) := e3.resolve_left c
          have c21 : Bare E (x2 p) (u1 a) := by
            rcases e1 with h | h
            · exact fE (c (bare_symm C.graph.symm h))
            · exact bare_symm C.graph.symm h
          have nc2 : ¬ Bare E (x2 p) (u2 a) := fun h => n2 ⟨c21,h⟩;simp only [h1,h2,if_neg c];exact ⟨c12,c,c21,nc2,sa.2.2.1,sa.2.1,sa.2.2.2.2.2.1,sa.2.2.2.2.1⟩
      have disj1 : ∀ a1∈Gp p,∀ a2∈Gp p,a1≠a2 → Bare E (h1 a1) (hW4 p a2)∨Bare E (h1 a2) (hW4 p a1) := by
        intro a1 ha1 a2 ha2 ne12
        have s1 := hSpec ha1;have s2 := hSpec ha2;have w1 := hW4_spec (ms.1 ha1).1;have w2 := hW4_spec (ms.1 ha2).1;have a1A := (uSpec (ms.1 (ms.1 ha1).1).1).1;have a2A := (uSpec (ms.1 (ms.1 ha2).1).1).1
        have ne1 := (disjAP a1 a1A p spP.1).symm;have ne2 := (disjAP a2 a2A p spP.1).symm
        have x2OK : Eligible E (select S (fun s => s∉[p,a1,a2])) (x2 p) := by
          have iso : ∀ s∈select S (fun s => s∉[p,a1,a2]),¬ E (x2 p) s := fun s hs e =>
            (ms.1 hs).2 (by simp [spP.2.2.2.2.2.1.2 s (ms.2 ⟨(ms.1 hs).1,e⟩)])
          exact ⟨fun s hs e => fE (iso s hs e),fun s hs _ _ e => fE (iso s hs e)⟩
        exact d12Five C.graph slen (mR spP.1) (mL a1A) (mL a2A) ne1 ne2 ne12 spP.2.2.1 s1.2.2.2.2.1 s2.2.2.2.2.1 w1.1 w2.1 x2OK s1.2.2.2.2.2.2.1 s2.2.2.2.2.2.2.1 w1.2.1 w1.2.2.1 w1.2.2.2 w2.2.1 w2.2.2.1 w2.2.2.2
          (fun eq => ne1 (spP.2.2.2.2.2.1.2 a1 (eq▸s1.2.2.2.2.2.2.1.1)).symm)
          (fun eq => ne2 (spP.2.2.2.2.2.1.2 a2 (eq▸s2.2.2.2.2.2.2.1.1)).symm)
          (fun eq => ne1 (spP.2.2.2.2.2.1.2 a1 (ms.2 ⟨mL a1A,eq▸w1.2.2.1.1⟩)).symm)
          (fun eq => ne2 (spP.2.2.2.2.2.1.2 a2 (ms.2 ⟨mL a2A,eq▸w2.2.2.1.1⟩)).symm)
          (fun e => s1.1.2 ⟨h1 a2,s2.1.1,e⟩)
          (fun e => w1.2.1.2 ⟨x2 p,C.graph.symm e,C.graph.symm (ms.1 spP.2.2.2.2.2.1.1).2⟩)
          (fun e => w2.2.1.2 ⟨x2 p,C.graph.symm e,C.graph.symm (ms.1 spP.2.2.2.2.2.1.1).2⟩)
          s1.2.2.2.1 s2.2.2.2.1
      have disj2 : ∀ a1∈Gp p,∀ a2∈Gp p,a1≠a2 → Bare E (h2 a1) (hW4 p a2)∨Bare E (h2 a2) (hW4 p a1) := by
        intro a1 ha1 a2 ha2 ne12
        have s1 := hSpec ha1;have s2 := hSpec ha2;have w1 := hW4_spec (ms.1 ha1).1;have w2 := hW4_spec (ms.1 ha2).1;have a1A := (uSpec (ms.1 (ms.1 ha1).1).1).1;have a2A := (uSpec (ms.1 (ms.1 ha2).1).1).1
        have ne1 := (disjAP a1 a1A p spP.1).symm;have ne2 := (disjAP a2 a2A p spP.1).symm
        have x1OK : Eligible E (select S (fun s => s∉[p,a1,a2])) (x1 p) := by
          have iso : ∀ s∈select S (fun s => s∉[p,a1,a2]),¬ E (x1 p) s := fun s hs e =>
            (ms.1 hs).2 (by simp [spP.2.2.2.2.1.2 s (ms.2 ⟨(ms.1 hs).1,e⟩)])
          exact ⟨fun s hs e => fE (iso s hs e),fun s hs _ _ e => fE (iso s hs e)⟩
        exact d12Five C.graph slen (mR spP.1) (mL a1A) (mL a2A) ne1 ne2 ne12 spP.2.1 s1.2.2.2.2.2.1 s2.2.2.2.2.2.1 w1.1 w2.1 x1OK s1.2.2.2.2.2.2.2 s2.2.2.2.2.2.2.2 w1.2.1 w1.2.2.1 w1.2.2.2 w2.2.1 w2.2.2.1 w2.2.2.2
          (fun eq => ne1 (spP.2.2.2.2.1.2 a1 (eq▸s1.2.2.2.2.2.2.2.1)).symm)
          (fun eq => ne2 (spP.2.2.2.2.1.2 a2 (eq▸s2.2.2.2.2.2.2.2.1)).symm)
          (fun eq => ne1 (spP.2.2.2.2.1.2 a1 (ms.2 ⟨mL a1A,eq▸w1.2.2.1.1⟩)).symm)
          (fun eq => ne2 (spP.2.2.2.2.1.2 a2 (ms.2 ⟨mL a2A,eq▸w2.2.2.1.1⟩)).symm)
          (fun e => s1.2.2.1.2 ⟨h2 a2,s2.2.2.1.1,e⟩)
          (fun e => w1.2.1.2 ⟨x1 p,C.graph.symm e,C.graph.symm (ms.1 spP.2.2.2.2.1.1).2⟩)
          (fun e => w2.2.1.2 ⟨x1 p,C.graph.symm e,C.graph.symm (ms.1 spP.2.2.2.2.1.1).2⟩)
          s1.2.1 s2.2.1
      have pc1 := pairCntDisj ndGp disj1;have pc2 := pairCntDisj ndGp disj2
      have leSum : total (Gp p) (fun a => (select (Gp p) (fun b => a≠b∧Bare E (h1 a) (hW4 p b))).length)+total (Gp p) (fun a => (select (Gp p) (fun b => a≠b∧Bare E (h2 a) (hW4 p b))).length) ≤
          total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length+(select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) := by
        rw [← total_add]
        have leGp : total (Gp p) (fun a => (select (Gp p) (fun b => a≠b∧Bare E (h1 a) (hW4 p b))).length+(select (Gp p) (fun b => a≠b∧Bare E (h2 a) (hW4 p b))).length) ≤
            total (Gp p) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length+(select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) := by
          apply total_le;intro a _
          have sub (z : V) : (select (Gp p) (fun b => a≠b∧Bare E z (hW4 p b))).length ≤ (select (A4 p) (fun b => a≠b∧Bare E z (hW4 p b))).length := ((ndF ndGp)).length_le_of_subset (fun b hb =>
              ms.2 ⟨(ms.1 (ms.1 hb).1).1,(ms.1 hb).2⟩)
          by_cases c : Bare E (x1 p) (u1 a)
          · simp only [h1,h2,if_pos c];exact Nat.add_le_add (sub (u1 a)) (sub (u2 a))
          · simp only [h1,h2,if_neg c];rw [Nat.add_comm];exact Nat.add_le_add (sub (u1 a)) (sub (u2 a))
        have sp1 := total_split (A4 p) (fun a => ¬ (Bare E (x1 p) (u1 a)∧Bare E (x1 p) (u2 a))∧¬ (Bare E (x2 p) (u1 a)∧Bare E (x2 p) (u2 a))) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length +
            (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)
        have sp2 := total_split Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length+(select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)
        change total (Gp p) _+_=total (A4 p) _ at sp1;change total (A4 p) _+_=total Ac _ at sp2;omega
      omega
    exact ⟨gpSize,by omega⟩
  have lbSingleBasic (p : V) (hp : p∈P_1) : (A4 p).length+(select (A4 p) (fun a => Bare E (pick1 p) (u1 a)∧Bare E (pick1 p) (u2 a))).length ≤ total Ac (fun a => flag (Bare E (u1 a) (pick1 p))+flag (Bare E (u2 a) (pick1 p))) := by
    have pP := (ms.1 hp).1;have sp1 := single_spec (ms.1 hp).2.2
    have per (a : V) (ha : a∈A4 p) : 1+flag (Bare E (pick1 p) (u1 a)∧Bare E (pick1 p) (u2 a)) ≤ flag (Bare E (u1 a) (pick1 p))+flag (Bare E (u2 a) (pick1 p)) := by
      have sa := uSpec (ms.1 ha).1;have sw := hW4_spec ha
      have hit := d12Four C.graph slen (mR pP) (mL sa.1) (disjAP a sa.1 p pP).symm sp1.1 sa.2.1 sa.2.2.1 sw.1 sa.2.2.2.1 sp1.2 sa.2.2.2.2.1 sa.2.2.2.2.2.1 sw.2.1 sw.2.2.1 sw.2.2.2 sa.2.2.2.2.2.2.1
      have hit' : Bare E (u1 a) (pick1 p)∨Bare E (u2 a) (pick1 p) := hit.imp (bare_symm C.graph.symm) (bare_symm C.graph.symm)
      have heq : (Bare E (pick1 p) (u1 a)∧Bare E (pick1 p) (u2 a))↔(Bare E (u1 a) (pick1 p)∧Bare E (u2 a) (pick1 p)) :=
        ⟨fun ⟨a,b⟩ => ⟨bare_symm C.graph.symm a,bare_symm C.graph.symm b⟩,fun ⟨a,b⟩ => ⟨bare_symm C.graph.symm a,bare_symm C.graph.symm b⟩⟩
      rw [heq]
      by_cases b1 : Bare E (u1 a) (pick1 p) <;> by_cases b2 : Bare E (u2 a) (pick1 p) <;>
        (simp only [flag,b1,b2,and_true,and_false,↓reduceIte] at hit' ⊢;
         first | omega | (rcases hit' with h | h <;> exact fE h))
    have sm := total_le (xs := A4 p) per;rw [total_add,total_const,total_flag] at sm
    have spAc := total_split Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4) (fun a => flag (Bare E (u1 a) (pick1 p))+flag (Bare E (u2 a) (pick1 p)));change total (A4 p) _+_=total Ac _ at spAc;omega
  have splitHelpers : total P_D (fun p => total Ac (fun a =>
        (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length +
        (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)) +
      total P_1 (fun p => total Ac (fun a =>
        (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length +
        (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)) ≤
      total P (fun p => total Ac (fun a =>
        (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length +
        (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)) := by
    let f := fun p => total Ac (fun a =>
      (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length +
      (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)
    have s1 := total_split P (Double E S X) f;have s2 := total_split (select P (fun p => ¬ Double E S X p)) (HasSingle E S X) f
    have eq1 : select (select P (fun p => ¬ Double E S X p)) (HasSingle E S X)=P_1 := by
      unfold P_1 select;rw [filter_filter];apply filter_congr;intro p _
      by_cases h1 : Double E S X p <;> by_cases h2 : HasSingle E S X p <;> simp [h1,h2]
    rw [eq1] at s2;change total P_D f+_=total P f at s1;change total P_D f+total P_1 f ≤ total P f;omega
  have doubleMin (p : V) (hp : p∈P_D) : dblMin (A4 p).length (2 - Y.length) ≤ total Ac (fun a => flag (Bare E (u1 a) (x1 p))+flag (Bare E (u1 a) (x2 p))+flag (Bare E (u2 a) (x1 p))+flag (Bare E (u2 a) (x2 p))) +
      total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length+(select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) := by
    obtain ⟨gs,bd⟩ := lbDoubleP p hp;have gle : (Gp p).length ≤ (A4 p).length := length_filter_le ..
    unfold dblMin
    by_cases hmr : (A4 p).length ≥ (2 - Y.length)+1
    · simp only [if_pos hmr]
      have hge1 : (A4 p).length - (2 - Y.length) ≤ (Gp p).length := by omega
      have step_mono (a b : Nat) (ha : 1 ≤ a) (h : a ≤ b) : a*(a - 1)+(b - a) ≤ b*(b - 1) := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
        cases a with
        | zero => omega
        | succ a =>
          have e1 : (a+1+d)*(a+d)=(a+1)*(a+d)+d*(a+d) := Nat.add_mul ..;have e2 : (a+1)*(a+d)=(a+1)*a+(a+1)*d := Nat.mul_add ..;have e3 : d ≤ (a+1)*d := Nat.le_mul_of_pos_left d (by omega)
          rw [show a+1 - 1=a by omega,show a+1+d - 1=a+d by omega,show a+1+d - (a+1)=d by omega]
          omega
      have sm := step_mono _ _ (by omega) hge1;omega
    · simp only [if_neg hmr,Nat.add_zero];omega
  have acLe9 : Ac.length ≤ 9 := Nat.le_trans (length_filter_le (l := A) _) (by rw [C.nine])
  have y1NonSingleLoss : ∀ y∈Y,(¬ ∃ a∈A,Single E S y a) → 4 ≤ total A (fun a => 8 - load a)∧18 ≤ 2*Ac.length+total A (fun a => 8 - load a) := by
    intro y hy noS
    have hyX := (ms.1 hy).1;have hyOK := (ms.1 hy).2;obtain ⟨s1,hs1,e1⟩ := C.hit y hyX
    have s1A : s1∈A := by
      rcases mem_append.1 hs1 with hA | hP
      · exact hA
      · exact fE (yNotPure y hy s1 hP e1)
    have exS2 : ∃ s2∈S,E y s2∧s2≠s1 := by
      apply byC;intro none
      apply noS;refine ⟨s1,s1A,ms.2 ⟨hs1,e1⟩,fun t ht => ?_⟩
      exact byC (fun ne => none ⟨t,(ms.1 ht).1,(ms.1 ht).2,ne⟩)
    obtain ⟨s2,hs2,e2,ne12⟩ := exS2
    have s2A : s2∈A := by
      rcases mem_append.1 hs2 with hA | hP
      · exact hA
      · exact fE (yNotPure y hy s2 hP e2)
    have ns1 : ¬ Single E S y s1 := fun sg => ne12 (sg.2 s2 (ms.2 ⟨hs2,e2⟩));have ns2 : ¬ Single E S y s2 := fun sg => ne12.symm (sg.2 s1 (ms.2 ⟨hs1,e1⟩))
    have nd1 := no_double_at_nonsingle C.graph slen hyX hs1 (point_of_eligible hyOK hs1 e1) ns1;have nd2 := no_double_at_nonsingle C.graph slen hyX hs2 (point_of_eligible hyOK hs2 e2) ns2
    have l1 : load s1 ≤ 6 := (pivot_capacity C.graph slen hs1).2 nd1;have l2 : load s2 ≤ 6 := (pivot_capacity C.graph slen hs2).2 nd2
    have loss4 : 4 ≤ total A (fun a => 8 - load a) := by
      have per (a : V) (ha : a∈A) : 2*flag (a=s1)+2*flag (a=s2) ≤ 8 - load a := by
        by_cases eq1 : a=s1
        · subst eq1;simp [flag,ne12.symm];omega
        · by_cases eq2 : a=s2
          · subst eq2;simp [flag,eq1];omega
          · simp [flag,eq1,eq2]
      have sm := total_le (xs := A) per;rw [total_add,total_scale,total_scale,total_flag,total_flag] at sm;have p1 := length_pos_of_mem (ms.2 ⟨s1A,rfl⟩ : s1∈select A (fun a => a=s1))
      have p2 := length_pos_of_mem (ms.2 ⟨s2A,rfl⟩ : s2∈select A (fun a => a=s2));omega
    have ac18 : 18 ≤ 2*Ac.length+total A (fun a => 8 - load a) := by
      have badPer (a : V) (ha : a∈A) : 2 ≤ 2*flag (Double E S X a∧¬ E (pick1 a) (pick2 a)∧∀ z∈Y,z≠pick1 a∧z≠pick2 a)+(8 - load a) := by
        by_cases hd : Double E S X a
        · have sp := double_spec hd
          have noY : ∀ z∈Y,z≠pick1 a∧z≠pick2 a := fun z hz => by
            have eq := of_short yLe1 hz hy;subst eq;exact ⟨fun e => noS ⟨a,ha,e▸sp.2.2.2.1⟩,fun e => noS ⟨a,ha,e▸sp.2.2.2.2⟩⟩
          have noE : ¬ E (pick1 a) (pick2 a) := fun e =>
            (noY (pick1 a) (ms.2 ⟨sp.1,eligAdjS C.graph sp.2.2.2.1 sp.2.2.2.2 e⟩)).1 rfl
          simp only [flag,if_pos (show Double E S X a∧¬ E (pick1 a) (pick2 a)∧∀ z∈Y,z≠pick1 a∧z≠pick2 a from ⟨hd,noE,noY⟩)];omega
        · have lo : load a ≤ 6 := (pivot_capacity C.graph slen (mL ha)).2 hd;omega
      have sm := total_le (xs := A) badPer;rw [total_const,C.nine,total_add,total_scale,total_flag] at sm;exact sm
    exact ⟨loss4,ac18⟩
  by_cases hy0 : Y.length=0
  ·
    have gap0 : total P gap=0 := by omega
    have excLe1 : excess E S X ≤ 1 := by omega
    have pdGe2 : 2 ≤ P_D.length := by omega
    by_cases hpd3 : P_D.length=3
    · have acGe8 : 8 ≤ Ac.length := by omega
      have eqPd : P_D=P := by
        have h := length_split P (Double E S X);change P_D.length+_=P.length at h;rw [C.threeP] at h;have nil : select P (fun p => ¬ Double E S X p)=[] := List.length_eq_zero_iff.mp (by omega)
        exact filter_eq_self.mpr fun p hp =>
          by simp [byC (fun n => (List.eq_nil_iff_forall_not_mem.mp nil) p (ms.2 ⟨hp,n⟩))]
      have exP3 : ∃ p1 p2 p3,P=[p1,p2,p3] := by
        have h3 := C.threeP
        cases h1 : P with | nil => simp [h1] at h3 | cons p1 l1 =>
        cases h2 : l1 with | nil => simp [h1,h2] at h3 | cons p2 l2 =>
        cases h4 : l2 with | nil => simp [h1,h2,h4] at h3 | cons p3 l3 =>
        cases h5 : l3 with | nil => exact ⟨p1,p2,p3,rfl⟩ | cons _ _ => simp [h1,h2,h4,h5] at h3
      obtain ⟨p1,p2,p3,eqP⟩ := exP3;have hp1 : p1∈P_D := by rw [eqPd,eqP];simp
      have hp2 : p2∈P_D := by rw [eqPd,eqP];simp
      have hp3 : p3∈P_D := by rw [eqPd,eqP];simp
      have dm1 := doubleMin p1 hp1;have dm2 := doubleMin p2 hp2;have dm3 := doubleMin p3 hp3;have b1 := a4Loss p1 (by simp [eqP]);have b2 := a4Loss p2 (by simp [eqP]);have b3 := a4Loss p3 (by simp [eqP])
      rw [eqP] at gap0 sumH5All;simp only [total_cons,total_nil,Nat.add_zero] at gap0 sumH5All;have a4sum : (Ac.length - (A4 p1).length)+(Ac.length - (A4 p2).length)+(Ac.length - (A4 p3).length) ≤ 1 := by omega
      have a4le (p : V) : (A4 p).length ≤ Ac.length := length_filter_le ..;rw [eqPd,eqP] at sumAllAc splitHelpers;simp only [total_cons,total_nil,Nat.add_zero] at sumAllAc splitHelpers
      have htot : Ac.length*(Ac.length - 1)+dblMin (A4 p1).length (2 - Y.length)+dblMin (A4 p2).length (2 - Y.length)+dblMin (A4 p3).length (2 - Y.length) ≤ 22*Ac.length := by omega
      rw [hy0] at htot;simp only [Nat.sub_zero] at htot
      have hlt := arith_d12_y0_pd3 ⟨Ac.length,by omega⟩ ⟨Ac.length - (A4 p1).length,by omega⟩ ⟨Ac.length - (A4 p2).length,by omega⟩ ⟨Ac.length - (A4 p3).length,by omega⟩ acGe8 a4sum
      have e1 : Ac.length - (Ac.length - (A4 p1).length)=(A4 p1).length := by have := a4le p1;omega
      have e2 : Ac.length - (Ac.length - (A4 p2).length)=(A4 p2).length := by have := a4le p2;omega
      have e3 : Ac.length - (Ac.length - (A4 p3).length)=(A4 p3).length := by have := a4le p3;omega
      dsimp only at hlt;rw [e1,e2,e3] at hlt;omega
    ·
      have hpd2 : P_D.length=2 := by omega
      have hp1_1 : P_1.length=1 := by omega
      have exc0 : excess E S X=0 := by omega
      have ac9 : Ac.length=9 := by omega
      have allA4_9 (p : V) (hp : p∈P) : (A4 p).length=9 := by
        have b := a4Loss p hp;have g0 : gap p=0 := by have := total_mem hp gap;omega
        have h0 : total (select H5 (fun w => Bare E w p)) (fun w => hits E w A)=0 := by
          have := total_mem hp (fun q => total (select H5 (fun w => Bare E w q)) (fun w => hits E w A));omega
        have le9 : (A4 p).length ≤ 9 := Nat.le_trans (length_filter_le ..) (by rw [ac9]);omega
      have exD2 := len2 hpd2;have ex11 := len1 hp1_1;obtain ⟨p1,p2,eqD⟩ := exD2;obtain ⟨p3,eq1⟩ := ex11;have dm1 := doubleMin p1 (by simp [eqD]);have dm2 := doubleMin p2 (by simp [eqD])
      have sb3 := lbSingleBasic p3 (by simp [eq1]);have a1 := allA4_9 p1 (ms.1 (show p1∈P_D by simp [eqD])).1
      have a2 := allA4_9 p2 (ms.1 (show p2∈P_D by simp [eqD])).1
      have a3 := allA4_9 p3 (ms.1 (show p3∈P_1 by simp [eq1])).1
      rw [a1,hy0] at dm1;rw [a2,hy0] at dm2;rw [a3] at sb3;have v62 : dblMin 9 2=62 := by decide
      rw [v62] at dm1 dm2;rw [eqD,eq1] at sumAllAc splitHelpers;simp only [total_cons,total_nil,Nat.add_zero] at sumAllAc splitHelpers;rw [ac9] at lbCore sumAllAc;omega
  have hy1Len : Y.length=1 := by omega
  have exY1 := len1 hy1Len;obtain ⟨y1,eqY⟩ := exY1;have hy1 : y1∈Y := by simp [eqY]
  by_cases hP1zero : P_1.length=0
  ·
    by_cases hpd3 : P_D.length=3
    · have eqPd : P_D=P := by
        have h := length_split P (Double E S X);change P_D.length+_=P.length at h;rw [C.threeP] at h;have nil : select P (fun p => ¬ Double E S X p)=[] := List.length_eq_zero_iff.mp (by omega)
        exact filter_eq_self.mpr fun p hp =>
          by simp [byC (fun n => (List.eq_nil_iff_forall_not_mem.mp nil) p (ms.2 ⟨hp,n⟩))]
      have acGe6 : 6 ≤ Ac.length := by omega
      have exP3 : ∃ p1 p2 p3,P=[p1,p2,p3] := by
        have h3 := C.threeP
        cases h1 : P with | nil => simp [h1] at h3 | cons p1 l1 =>
        cases h2 : l1 with | nil => simp [h1,h2] at h3 | cons p2 l2 =>
        cases h4 : l2 with | nil => simp [h1,h2,h4] at h3 | cons p3 l3 =>
        cases h5 : l3 with | nil => exact ⟨p1,p2,p3,rfl⟩ | cons _ _ => simp [h1,h2,h4,h5] at h3
      obtain ⟨p1,p2,p3,eqP⟩ := exP3;have hp1 : p1∈P_D := by rw [eqPd,eqP];simp
      have hp2 : p2∈P_D := by rw [eqPd,eqP];simp
      have hp3 : p3∈P_D := by rw [eqPd,eqP];simp
      have dm1 := doubleMin p1 hp1;have dm2 := doubleMin p2 hp2;have dm3 := doubleMin p3 hp3;have b1 := a4Loss p1 (by simp [eqP]);have b2 := a4Loss p2 (by simp [eqP]);have b3 := a4Loss p3 (by simp [eqP])
      rw [eqP] at bud sumH5All;simp only [total_cons,total_nil,Nat.add_zero] at bud sumH5All;have a4le (p : V) : (A4 p).length ≤ Ac.length := length_filter_le ..
      have dropSum : (Ac.length - (A4 p1).length)+(Ac.length - (A4 p2).length)+(Ac.length - (A4 p3).length) ≤ 2*(gap p1+gap p2+gap p3)+excess E S X := by omega
      have dropBud : 2*((Ac.length - (A4 p1).length)+(Ac.length - (A4 p2).length)+(Ac.length - (A4 p3).length))+total A (fun a => 8 - load a) ≤ 4 := by omega
      rw [eqPd,eqP] at sumAllAc splitHelpers;simp only [total_cons,total_nil,Nat.add_zero] at sumAllAc splitHelpers
      have htot : Ac.length*(Ac.length - 1)+Y.length*Ac.length+dblMin (A4 p1).length (2 - Y.length)+dblMin (A4 p2).length (2 - Y.length)+dblMin (A4 p3).length (2 - Y.length) ≤ 22*Ac.length := by omega
      rw [hy1Len] at htot acCardBound;simp only [show 2 - 1=1 by decide] at htot
      have hlt := arith_d12_y1_pd3 ⟨Ac.length,by omega⟩ ⟨Ac.length - (A4 p1).length,by omega⟩ ⟨Ac.length - (A4 p2).length,by omega⟩ ⟨Ac.length - (A4 p3).length,by omega⟩ acGe6 (by dsimp only;omega) (by dsimp only;omega)
      have e1 : Ac.length - (Ac.length - (A4 p1).length)=(A4 p1).length := by have := a4le p1;omega
      have e2 : Ac.length - (Ac.length - (A4 p2).length)=(A4 p2).length := by have := a4le p2;omega
      have e3 : Ac.length - (Ac.length - (A4 p3).length)=(A4 p3).length := by have := a4le p3;omega
      dsimp only at hlt;rw [e1,e2,e3] at hlt;omega
    ·
      have hpd2 : P_D.length=2 := by omega
      have gap0 : total P gap=0 := by omega
      have exc0 : excess E S X=0 := by omega
      have acGe8 : 8 ≤ Ac.length := by omega
      have allA4eq (p : V) (hp : p∈P) : (A4 p).length=Ac.length := by
        have b := a4Loss p hp;have g0 : gap p=0 := by have := total_mem hp gap;omega
        have h0 : total (select H5 (fun w => Bare E w p)) (fun w => hits E w A)=0 := by
          have := total_mem hp (fun q => total (select H5 (fun w => Bare E w q)) (fun w => hits E w A));omega
        have leA : (A4 p).length ≤ Ac.length := length_filter_le ..;omega
      have exD2 := len2 hpd2;obtain ⟨p1,p2,eqD⟩ := exD2;have dm1 := doubleMin p1 (by simp [eqD]);have dm2 := doubleMin p2 (by simp [eqD]);have a1 := allA4eq p1 (ms.1 (show p1∈P_D by simp [eqD])).1
      have a2 := allA4eq p2 (ms.1 (show p2∈P_D by simp [eqD])).1
      rw [a1,hy1Len] at dm1;rw [a2,hy1Len] at dm2;simp only [show 2 - 1=1 by decide] at dm1 dm2
      rw [eqD] at sumAllAc splitHelpers;simp only [total_cons,total_nil,Nat.add_zero] at sumAllAc splitHelpers
      have htot : Ac.length*(Ac.length - 1)+1*Ac.length+2*dblMin Ac.length 1 ≤ 22*Ac.length := by rw [hy1Len] at lbY;omega
      have hcA : Ac.length=8∨Ac.length=9 := by omega
      rcases hcA with hk | hk <;> (rw [hk] at htot;simp [dblMin] at htot)
  clear hy0 yNot2
  have y1Single : ∃ a0∈A,Single E S y1 a0 := by
    apply byC;intro noS
    have ⟨l4,_⟩ := y1NonSingleLoss y1 hy1 noS;omega
  obtain ⟨a0,ha0A,sy1⟩ := y1Single;have y1BareLe11 := singleBare11 C.graph C.world C.worldCovers C.extV (mL ha0A) (ms.1 sy1.1).2 (fun s hs e => sy1.2 s (ms.2 ⟨hs,e⟩)) (C.coreSpoke a0 ha0A)
  have y1NbrLe12 := singleExt12 C.graph C.world (mL ha0A) (ms.1 sy1.1).2;let G1 : V → List V := fun p => select (A4 p) (fun a => ¬ (Bare E (pick1 p) (u1 a)∧Bare E (pick1 p) (u2 a)))
  let C1 : V → List V := fun p => select (G1 p) (fun a => Bare E (pick1 p) (u1 a));let C2 : V → List V := fun p => select (G1 p) (fun a => ¬ Bare E (pick1 p) (u1 a))
  let C2pp : V → List V := fun p => select (C2 p) (fun a => ¬ E y1 (u2 a)∧¬ E y1 (hW4 p a))
  have singleExtraRich (p : V) (hp : p∈P_1) : (A4 p).length - (G1 p).length ≤ 1∧(C1 p).length+(C2 p).length=(G1 p).length∧(∀ a∈C1 p,Bare E y1 (u2 a)∨Bare E y1 (hW4 p a)) ∧
      (C2 p).length*((C2 p).length - 1)+(C2pp p).length*((C2pp p).length - 1) ≤ 2*total Ac (fun a =>
          (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length +
          (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) := by
    have pP := (ms.1 hp).1;have sp1 := single_spec (ms.1 hp).2.2;have ndA4 : (A4 p).Nodup := (ndF ndAc);have ndG1 : (G1 p).Nodup := (ndF ndA4);have ndC2 : (C2 p).Nodup := (ndF ndG1)
    have ndC2pp : (C2pp p).Nodup := (ndF ndC2)
    have hSub1 : (A4 p).length - (G1 p).length ≤ 1 := by
      have sp := length_split (A4 p) (fun a => Bare E (pick1 p) (u1 a)∧Bare E (pick1 p) (u2 a))
      have le1 := d12OneDbl C.graph slen ndA4 (fun a ha => mL (uSpec (ms.1 ha).1).1) (fun a ha => let s := uSpec (ms.1 ha).1;⟨s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1⟩) (pick1 p)
      change _+(G1 p).length=(A4 p).length at sp;omega
    have hSplit12 : (C1 p).length+(C2 p).length=(G1 p).length := length_split (G1 p) (fun a => Bare E (pick1 p) (u1 a))
    have hC1Y : ∀ a∈C1 p,Bare E y1 (u2 a)∨Bare E y1 (hW4 p a) := by
      intro a ha
      obtain ⟨haG1,b1⟩ := ms.1 ha;obtain ⟨ha4,notBoth⟩ := ms.1 haG1;have nb2 : ¬ Bare E (pick1 p) (u2 a) := fun h => notBoth ⟨b1,h⟩;have sa := uSpec (ms.1 ha4).1;have sw := hW4_spec ha4
      have by1u1 := (sa.2.2.2.2.2.2.2 y1 hy1).2.2
      by_cases by1u2 : Bare E y1 (u2 a)
      · exact .inl by1u2
      · refine .inr (d12YC1 C.graph slen (mR pP) (mL sa.1)
          (disjAP a sa.1 p pP).symm hy1 sp1.1 sa.2.2.1 sw.1 sp1.2 sa.2.2.2.2.2.1 sw.2.1 sw.2.2.1 sw.2.2.2
          (fun eq => yNotPure y1 hy1 p pP (eq▸(ms.1 sp1.2.1).2))
          (sa.2.2.2.2.2.2.2 y1 hy1).2.1
          (fun eq => yNotBareS y1 hy1 p (mR pP) (eq▸sw.2.1))
          (fun e => by1u1.2 ⟨pick1 p,e,C.graph.symm b1.1⟩) by1u2 nb2)
    have disjC2 : ∀ a1∈C2 p,∀ a2∈C2 p,a1≠a2 → Bare E (u1 a1) (hW4 p a2)∨Bare E (u1 a2) (hW4 p a1) := by
      intro a1 h1 a2 h2 ne12
      obtain ⟨ha1G,nb1⟩ := ms.1 h1;obtain ⟨ha2G,nb2⟩ := ms.1 h2;have sa1 := uSpec (ms.1 (ms.1 ha1G).1).1;have sa2 := uSpec (ms.1 (ms.1 ha2G).1).1;have w1 := hW4_spec (ms.1 ha1G).1;have w2 := hW4_spec (ms.1 ha2G).1
      have ne1 := (disjAP a1 sa1.1 p pP).symm;have ne2 := (disjAP a2 sa2.1 p pP).symm
      have xOK : Eligible E (select S (fun s => s∉[p,a1,a2])) (pick1 p) := by
        have iso : ∀ s∈select S (fun s => s∉[p,a1,a2]),¬ E (pick1 p) s := fun s hs e =>
          (ms.1 hs).2 (by simp [sp1.2.2 s (ms.2 ⟨(ms.1 hs).1,e⟩)])
        exact ⟨fun s hs e => fE (iso s hs e),fun s hs _ _ e => fE (iso s hs e)⟩
      have by1 := (sa1.2.2.2.2.2.2.2 y1 hy1).2.2;have by2 := (sa2.2.2.2.2.2.2.2 y1 hy1).2.2
      exact d12Five C.graph slen (mR pP) (mL sa1.1) (mL sa2.1) ne1 ne2 ne12 sp1.1 sa1.2.1 sa2.2.1 w1.1 w2.1 xOK sa1.2.2.2.2.1 sa2.2.2.2.2.1 w1.2.1 w1.2.2.1 w1.2.2.2 w2.2.1 w2.2.2.1 w2.2.2.2
        (fun eq => ne1 (sp1.2.2 a1 (eq▸sa1.2.2.2.2.1.1)).symm)
        (fun eq => ne2 (sp1.2.2 a2 (eq▸sa2.2.2.2.2.1.1)).symm)
        (fun eq => ne1 (sp1.2.2 a1 (ms.2 ⟨mL sa1.1,eq▸w1.2.2.1.1⟩)).symm)
        (fun eq => ne2 (sp1.2.2 a2 (ms.2 ⟨mL sa2.1,eq▸w2.2.2.1.1⟩)).symm)
        (fun e => by1.2 ⟨u1 a2,by2.1,e⟩)
        (fun e => w1.2.1.2 ⟨pick1 p,C.graph.symm e,C.graph.symm (ms.1 sp1.2.1).2⟩)
        (fun e => w2.2.1.2 ⟨pick1 p,C.graph.symm e,C.graph.symm (ms.1 sp1.2.1).2⟩)
        nb1 nb2
    have disjC2pp : ∀ a1∈C2pp p,∀ a2∈C2pp p,a1≠a2 → Bare E (u2 a1) (hW4 p a2)∨Bare E (u2 a2) (hW4 p a1) := by
      intro a1 h1 a2 h2 ne12
      obtain ⟨h1C2,nyu1,nyw1⟩ := ms.1 h1;obtain ⟨h2C2,nyu2,nyw2⟩ := ms.1 h2;obtain ⟨ha1G,nb1⟩ := ms.1 h1C2;obtain ⟨ha2G,nb2⟩ := ms.1 h2C2;have sa1 := uSpec (ms.1 (ms.1 ha1G).1).1
      have sa2 := uSpec (ms.1 (ms.1 ha2G).1).1;have w1 := hW4_spec (ms.1 ha1G).1;have w2 := hW4_spec (ms.1 ha2G).1;have ne1 := (disjAP a1 sa1.1 p pP).symm;have ne2 := (disjAP a2 sa2.1 p pP).symm
      have b12 : Bare E (pick1 p) (u2 a1) := (d12Four C.graph slen (mR pP) (mL sa1.1) ne1 sp1.1 sa1.2.1 sa1.2.2.1 w1.1 sa1.2.2.2.1 sp1.2 sa1.2.2.2.2.1 sa1.2.2.2.2.2.1 w1.2.1 w1.2.2.1 w1.2.2.2 sa1.2.2.2.2.2.2.1).resolve_left nb1
      have b22 : Bare E (pick1 p) (u2 a2) := (d12Four C.graph slen (mR pP) (mL sa2.1) ne2 sp1.1 sa2.2.1 sa2.2.2.1 w2.1 sa2.2.2.2.1 sp1.2 sa2.2.2.2.2.1 sa2.2.2.2.2.2.1 w2.2.1 w2.2.2.1 w2.2.2.2 sa2.2.2.2.2.2.2.1).resolve_left nb2
      have y1OK : Eligible E (select S (fun s => s∉[p,a1,a2])) y1 := eligible_subset (ms.1 hy1).2 (fun s hs => (ms.1 hs).1)
      exact d12Five C.graph slen (mR pP) (mL sa1.1) (mL sa2.1) ne1 ne2 ne12 (ms.1 hy1).1 sa1.2.2.1 sa2.2.2.1 w1.1 w2.1 y1OK sa1.2.2.2.2.2.1 sa2.2.2.2.2.2.1 w1.2.1 w1.2.2.1 w1.2.2.2 w2.2.1 w2.2.2.1 w2.2.2.2
        (sa1.2.2.2.2.2.2.2 y1 hy1).2.1 (sa2.2.2.2.2.2.2.2 y1 hy1).2.1
        (fun eq => yNotBareS y1 hy1 p (mR pP) (eq▸w1.2.1))
        (fun eq => yNotBareS y1 hy1 p (mR pP) (eq▸w2.2.1))
        (fun e => b12.2 ⟨u2 a2,b22.1,e⟩) nyw1 nyw2
        (fun b => nyu1 b.1) (fun b => nyu2 b.1)
    have pc1 := pairCntDisj ndC2 disjC2;have pc2 := pairCntDisj ndC2pp disjC2pp
    have liftC2 : total (C2 p) (fun a => (select (C2 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length) ≤ total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length) := by
      have h1 : total (C2 p) (fun a => (select (C2 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length) ≤ total (C2 p) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length) :=
        total_le (fun a _ => ((ndF ndC2)).length_le_of_subset (fun b hb =>
          ms.2 ⟨(ms.1 (ms.1 (ms.1 hb).1).1).1,(ms.1 hb).2⟩))
      have sp1 := total_split (G1 p) (fun a => Bare E (pick1 p) (u1 a)) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length)
      have sp2 := total_split (A4 p) (fun a => ¬ (Bare E (pick1 p) (u1 a)∧Bare E (pick1 p) (u2 a))) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length)
      have sp3 := total_split Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length);change _+total (C2 p) _=total (G1 p) _ at sp1
      change total (G1 p) _+_=total (A4 p) _ at sp2;change total (A4 p) _+_=total Ac _ at sp3;omega
    have liftC2pp : total (C2pp p) (fun a => (select (C2pp p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) ≤ total Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) := by
      have h1 : total (C2pp p) (fun a => (select (C2pp p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) ≤ total (C2pp p) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length) :=
        total_le (fun a _ => ((ndF ndC2pp)).length_le_of_subset (fun b hb =>
          ms.2 ⟨(ms.1 (ms.1 (ms.1 (ms.1 hb).1).1).1).1,(ms.1 hb).2⟩))
      have sp0 := total_split (C2 p) (fun a => ¬ E y1 (u2 a)∧¬ E y1 (hW4 p a)) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)
      have sp1 := total_split (G1 p) (fun a => Bare E (pick1 p) (u1 a)) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)
      have sp2 := total_split (A4 p) (fun a => ¬ (Bare E (pick1 p) (u1 a)∧Bare E (pick1 p) (u2 a))) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length)
      have sp3 := total_split Ac (fun a => ∃ w∈X,Bare E w p∧Bare E w a∧cost E S w ≤ 4) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length);change total (C2pp p) _+_=total (C2 p) _ at sp0
      change _+total (C2 p) _=total (G1 p) _ at sp1;change total (G1 p) _+_=total (A4 p) _ at sp2;change total (A4 p) _+_=total Ac _ at sp3;omega
    have eqTot := total_add Ac (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u1 a) (hW4 p b))).length) (fun a => (select (A4 p) (fun b => a≠b∧Bare E (u2 a) (hW4 p b))).length);exact ⟨hSub1,hSplit12,hC1Y,by omega⟩
  let bU2 := (select Ac (fun a => Bare E y1 (u2 a))).length;let eU2 := (select Ac (fun a => E y1 (u2 a))).length
  have bU2Le1 : bU2 ≤ 1 := by
    have le1 := d12OneDbl C.graph slen ndAc (fun a ha => mL (uSpec ha).1) (fun a ha => let s := uSpec ha;⟨s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2.1⟩) y1
    have eq : select Ac (fun a => Bare E y1 (u1 a)∧Bare E y1 (u2 a))=select Ac (fun a => Bare E y1 (u2 a)) := by
      unfold select;apply filter_congr;intro a ha;simp [(uSpec ha).2.2.2.2.2.2.2 y1 hy1 |>.2.2]
    rw [eq] at le1;exact le1
  have y1DisjointBounds : Ac.length+bU2+P_D.length+total P_1 (fun p => (select (C1 p) (fun a => Bare E y1 (hW4 p a))).length) ≤ 11∧Ac.length+eU2+P_D.length +
        total P_1 (fun p => (select (A4 p) (fun a => E y1 (hW4 p a))).length) ≤ 12 := by
    let L_u1 := Ac.map u1;let L_u2B := (select Ac (fun a => Bare E y1 (u2 a))).map u2;let L_u2E := (select Ac (fun a => E y1 (u2 a))).map u2;let L_x1 := P_D.map x1
    let L_wB := P_1.flatMap (fun p => (select (C1 p) (fun a => Bare E y1 (hW4 p a))).map (hW4 p));let L_wE := P_1.flatMap (fun p => (select (A4 p) (fun a => E y1 (hW4 p a))).map (hW4 p))
    have ndU1 : L_u1.Nodup := List.Nodup.map_on (fun a1 h1 a2 h2 eq =>
      ((uSpec h1).2.2.2.2.1.2 a2 (eq▸(uSpec h2).2.2.2.2.1.1)).symm) ndAc
    have ndU2B : L_u2B.Nodup := List.Nodup.map_on (fun a1 h1 a2 h2 eq =>
      ((uSpec (ms.1 h1).1).2.2.2.2.2.1.2 a2 (eq▸(uSpec (ms.1 h2).1).2.2.2.2.2.1.1)).symm)
      ((ndF ndAc))
    have ndU2E : L_u2E.Nodup := List.Nodup.map_on (fun a1 h1 a2 h2 eq =>
      ((uSpec (ms.1 h1).1).2.2.2.2.2.1.2 a2 (eq▸(uSpec (ms.1 h2).1).2.2.2.2.2.1.1)).symm)
      ((ndF ndAc))
    have ndX1 : L_x1.Nodup := List.Nodup.map_on (fun p1 h1 p2 h2 eq =>
      ((xSpec h1).2.2.2.2.1.2 p2 (eq▸(xSpec h2).2.2.2.2.1.1)).symm) ndPd
    have ndWGen (F : V → List V) (subF : ∀ p∈P_1,F p⊆A4 p) (ndF : ∀ p∈P_1,(F p).Nodup) : (P_1.flatMap (fun p => (F p).map (hW4 p))).Nodup := by
      refine ndFlatMap ndP1 (fun p hp => List.Nodup.map_on (fun a1 h1 a2 h2 eq => ?_) (ndF p hp)) ?_
      · have pP := (ms.1 hp).1
        have s1 := hW4_spec (subF p hp h1);have s2 := hW4_spec (subF p hp h2);have a1A := (uSpec (ms.1 (subF p hp h1)).1).1;have a2A := (uSpec (ms.1 (subF p hp h2)).1).1
        rcases d12ZeroR C.graph (mR pP) (mL a1A) (disjAP a1 a1A p pP).symm s1.2.1 s1.2.2.1 s1.2.2.2 a2 (mL a2A) (eq▸s2.2.2.1.1) with h | h
        · exact fE (disjAP a2 a2A p pP h)
        · exact h.symm
      · intro p1 h1 p2 h2 neP z hz1 hz2
        obtain ⟨a1,ha1,rfl⟩ := mem_map.1 hz1;obtain ⟨a2,ha2,eq⟩ := mem_map.1 hz2;have p1P := (ms.1 h1).1;have p2P := (ms.1 h2).1;have s1 := hW4_spec (subF p1 h1 ha1);have s2 := hW4_spec (subF p2 h2 ha2)
        have a1A := (uSpec (ms.1 (subF p1 h1 ha1)).1).1
        rcases d12ZeroR C.graph (mR p1P) (mL a1A) (disjAP a1 a1A p1 p1P).symm s1.2.1 s1.2.2.1 s1.2.2.2 p2 (mR p2P) (eq▸s2.2.1.1) with h | h
        · exact neP h.symm
        · exact disjAP a1 a1A p2 p2P h.symm
    have ndWB := ndWGen (fun p => select (C1 p) (fun a => Bare E y1 (hW4 p a))) (fun p _ a ha => (ms.1 (ms.1 (ms.1 ha).1).1).1)
      (fun p _ => ((((ndF ndAc)).sublist List.filter_sublist).sublist List.filter_sublist).sublist List.filter_sublist)
    have ndWE := ndWGen (fun p => select (A4 p) (fun a => E y1 (hW4 p a))) (fun p _ a ha => (ms.1 ha).1) (fun p _ => ((ndF ndAc)).sublist List.filter_sublist)
    have disjU12 (S2 : List V) (hS2 : ∀ a∈S2,a∈Ac) : ∀ x∈L_u1,∀ z∈S2.map u2,x≠z := by
      intro x hx z hz eq;subst z
      obtain ⟨a1,h1,rfl⟩ := mem_map.1 hx;obtain ⟨a2,h2,eq⟩ := mem_map.1 hz;have eA : a1=a2 := ((uSpec h1).2.2.2.2.1.2 a2 (eq.symm▸(uSpec (hS2 a2 h2)).2.2.2.2.2.1.1)).symm;subst eA;exact (uSpec h1).2.2.2.1 eq.symm
    have disjAX (S1 : List V) (hS1 : ∀ x∈S1,∃ a∈A,Single E S x a) : ∀ x∈S1,∀ z∈L_x1,x≠z := by
      intro x hx z hz eq;subst z
      obtain ⟨a,haA,sx⟩ := hS1 x hx;obtain ⟨p,hp,eq⟩ := mem_map.1 hz;exact disjAP a haA p (xSpec hp).1 (sx.2 p (eq▸(xSpec hp).2.2.2.2.1.1)).symm
    have disjAW (S1 : List V) (hS1 : ∀ x∈S1,∃ a∈A,Single E S x a) (F : V → List V) (subF : ∀ p∈P_1,F p⊆A4 p) : ∀ x∈S1,∀ z∈P_1.flatMap (fun p => (F p).map (hW4 p)),x≠z := by
      intro x hx z hz eq;subst z
      obtain ⟨a,haA,sx⟩ := hS1 x hx;obtain ⟨p,hp,hz'⟩ := mem_flatMap.1 hz;obtain ⟨b,hb,eq⟩ := mem_map.1 hz';have sp := hW4_spec (subF p hp hb);have pP := (ms.1 hp).1
      exact disjAP a haA p pP (sx.2 p (ms.2 ⟨mR pP,eq▸sp.2.1.1⟩)).symm
    have disjXW (F : V → List V) (subF : ∀ p∈P_1,F p⊆A4 p) : ∀ x∈L_x1,∀ z∈P_1.flatMap (fun p => (F p).map (hW4 p)),x≠z := by
      intro x hx z hz eq;subst z
      obtain ⟨p1,hp1,rfl⟩ := mem_map.1 hx;obtain ⟨p2,hp2,hz'⟩ := mem_flatMap.1 hz;obtain ⟨b,hb,eq⟩ := mem_map.1 hz';have sp := hW4_spec (subF p2 hp2 hb);have bA := (uSpec (ms.1 (subF p2 hp2 hb)).1).1
      exact disjAP b bA p1 (xSpec hp1).1 ((xSpec hp1).2.2.2.2.1.2 b (ms.2 ⟨mL bA,eq▸sp.2.2.1.1⟩))
    have hS1B : ∀ x∈L_u1++L_u2B,∃ a∈A,Single E S x a := fun x hx => (mem_append.1 hx).elim (fun h => let ⟨a,ha,e⟩ := mem_map.1 h;⟨a,(uSpec ha).1,e▸(uSpec ha).2.2.2.2.1⟩)
      (fun h => let ⟨a,ha,e⟩ := mem_map.1 h;⟨a,(uSpec (ms.1 ha).1).1,e▸(uSpec (ms.1 ha).1).2.2.2.2.2.1⟩)
    have hS1E : ∀ x∈L_u1++L_u2E,∃ a∈A,Single E S x a := fun x hx => (mem_append.1 hx).elim (fun h => let ⟨a,ha,e⟩ := mem_map.1 h;⟨a,(uSpec ha).1,e▸(uSpec ha).2.2.2.2.1⟩)
      (fun h => let ⟨a,ha,e⟩ := mem_map.1 h;⟨a,(uSpec (ms.1 ha).1).1,e▸(uSpec (ms.1 ha).1).2.2.2.2.2.1⟩)
    have ndAllB : (L_u1++L_u2B++L_x1++L_wB).Nodup := nodup_append.2 ⟨nodup_append.2 ⟨nodup_append.2 ⟨ndU1,ndU2B,disjU12 _ (fun a ha => (ms.1 ha).1)⟩,ndX1,disjAX _ hS1B⟩,ndWB,fun x hx z hz => (mem_append.1 hx).elim
          (fun h => disjAW _ hS1B _ (fun p _ a ha => (ms.1 (ms.1 (ms.1 ha).1).1).1) x h z hz)
          (fun h => disjXW _ (fun p _ a ha => (ms.1 (ms.1 (ms.1 ha).1).1).1) x h z hz)⟩
    have ndAllE : (L_u1++L_u2E++L_x1++L_wE).Nodup := nodup_append.2 ⟨nodup_append.2 ⟨nodup_append.2 ⟨ndU1,ndU2E,disjU12 _ (fun a ha => (ms.1 ha).1)⟩,ndX1,disjAX _ hS1E⟩,ndWE,fun x hx z hz => (mem_append.1 hx).elim
          (fun h => disjAW _ hS1E _ (fun p _ a ha => (ms.1 ha).1) x h z hz)
          (fun h => disjXW _ (fun p _ a ha => (ms.1 ha).1) x h z hz)⟩
    have subB : L_u1++L_u2B++L_x1++L_wB⊆select X (Bare E y1) := by
      intro z hz;simp only [mem_append] at hz
      rcases hz with ((h | h) | h) | h
      · obtain ⟨a,ha,rfl⟩ := mem_map.1 h;exact ms.2 ⟨(uSpec ha).2.1,((uSpec ha).2.2.2.2.2.2.2 y1 hy1).2.2⟩
      · obtain ⟨a,ha,rfl⟩ := mem_map.1 h;exact ms.2 ⟨(uSpec (ms.1 ha).1).2.2.1,(ms.1 ha).2⟩
      · obtain ⟨p,hp,rfl⟩ := mem_map.1 h;exact ms.2 ⟨(xSpec hp).2.1,((xSpec hp).2.2.2.2.2.2.2 y1 hy1).2.2⟩
      · obtain ⟨p,_,hz'⟩ := mem_flatMap.1 h;obtain ⟨a,ha,rfl⟩ := mem_map.1 hz'
        exact ms.2 ⟨(hW4_spec (ms.1 (ms.1 (ms.1 ha).1).1).1).1,(ms.1 ha).2⟩
    have subE : L_u1++L_u2E++L_x1++L_wE⊆nbrs E X y1 := by
      intro z hz;simp only [mem_append] at hz
      rcases hz with ((h | h) | h) | h
      · obtain ⟨a,ha,rfl⟩ := mem_map.1 h;exact ms.2 ⟨(uSpec ha).2.1,((uSpec ha).2.2.2.2.2.2.2 y1 hy1).2.2.1⟩
      · obtain ⟨a,ha,rfl⟩ := mem_map.1 h;exact ms.2 ⟨(uSpec (ms.1 ha).1).2.2.1,(ms.1 ha).2⟩
      · obtain ⟨p,hp,rfl⟩ := mem_map.1 h;exact ms.2 ⟨(xSpec hp).2.1,((xSpec hp).2.2.2.2.2.2.2 y1 hy1).2.2.1⟩
      · obtain ⟨p,_,hz'⟩ := mem_flatMap.1 h;obtain ⟨a,ha,rfl⟩ := mem_map.1 hz'
        exact ms.2 ⟨(hW4_spec (ms.1 ha).1).1,(ms.1 ha).2⟩
    have lbB := ndAllB.length_le_of_subset subB;have lbE := ndAllE.length_le_of_subset subE;simp only [L_u1,L_u2B,L_u2E,L_x1,L_wB,L_wE,length_append,length_map,length_flatMap] at lbB lbE
    change Ac.length+bU2+P_D.length+total P_1 (fun p => (select (C1 p) (fun a => Bare E y1 (hW4 p a))).length) ≤ _ at lbB
    change Ac.length+eU2+P_D.length+total P_1 (fun p => (select (A4 p) (fun a => E y1 (hW4 p a))).length) ≤ _ at lbE;exact ⟨by omega,by omega⟩
  have gap0 : total P gap=0 := by omega
  have m0Zero : P_D.length+P_1.length=3 := by omega
  have c1c2Rel (p : V) (hp : p∈P_1) :
      let s1 := (C1 p).length;let s2 := (C2 p).length;let s2pp := (C2pp p).length;let ew1 := (select (C1 p) (fun a => Bare E y1 (hW4 p a))).length;let ewAll := (select (A4 p) (fun a => E y1 (hW4 p a))).length
      s1 ≤ ew1+bU2∧s1+s2 ≤ s2pp+eU2+ewAll := by
    have ⟨_,_,hC1Y,_⟩ := singleExtraRich p hp;have ndC1 : (C1 p).Nodup := (((ndF ndAc)).sublist List.filter_sublist).sublist List.filter_sublist
    have ndC2 : (C2 p).Nodup := (((ndF ndAc)).sublist List.filter_sublist).sublist List.filter_sublist;have c1Split := length_split (C1 p) (fun a => Bare E y1 (hW4 p a))
    have c1NotLeB : (select (C1 p) (fun a => ¬ Bare E y1 (hW4 p a))).length ≤ bU2 := ((ndF ndC1)).length_le_of_subset (fun a ha =>
        ms.2 ⟨(ms.1 (ms.1 (ms.1 (ms.1 ha).1).1).1).1,(hC1Y a (ms.1 ha).1).resolve_right (ms.1 ha).2⟩)
    have u2Disj : (select (C1 p) (fun a => ¬ Bare E y1 (hW4 p a))).length+(select (C2 p) (fun a => E y1 (u2 a))).length ≤ eU2 := by
      let L1 := select (C1 p) (fun a => ¬ Bare E y1 (hW4 p a));let L2 := select (C2 p) (fun a => E y1 (u2 a))
      have nd12 : (L1++L2).Nodup := nodup_append.2 ⟨(ndF ndC1),(ndF ndC2),fun a1 h1 a2 h2 eq => (ms.1 (ms.1 h2).1).2 (eq▸(ms.1 (ms.1 h1).1).2)⟩
      have subE : L1++L2⊆select Ac (fun a => E y1 (u2 a)) := fun a ha => (mem_append.1 ha).elim (fun h => ms.2 ⟨(ms.1 (ms.1 (ms.1 (ms.1 h).1).1).1).1,((hC1Y a (ms.1 h).1).resolve_right (ms.1 h).2).1⟩)
        (fun h => ms.2 ⟨(ms.1 (ms.1 (ms.1 (ms.1 h).1).1).1).1,(ms.1 h).2⟩)
      have hl := nd12.length_le_of_subset subE;rw [length_append] at hl;exact hl
    have wDisj : (select (C1 p) (fun a => Bare E y1 (hW4 p a))).length+(select (C2 p) (fun a => E y1 (hW4 p a))).length ≤ (select (A4 p) (fun a => E y1 (hW4 p a))).length := by
      let L1 := select (C1 p) (fun a => Bare E y1 (hW4 p a));let L2 := select (C2 p) (fun a => E y1 (hW4 p a))
      have nd12 : (L1++L2).Nodup := nodup_append.2 ⟨(ndF ndC1),(ndF ndC2),fun a1 h1 a2 h2 eq => (ms.1 (ms.1 h2).1).2 (eq▸(ms.1 (ms.1 h1).1).2)⟩
      have subW : L1++L2⊆select (A4 p) (fun a => E y1 (hW4 p a)) := fun a ha => (mem_append.1 ha).elim (fun h => ms.2 ⟨(ms.1 (ms.1 (ms.1 h).1).1).1,(ms.1 h).2.1⟩) (fun h => ms.2 ⟨(ms.1 (ms.1 (ms.1 h).1).1).1,(ms.1 h).2⟩)
      have hl := nd12.length_le_of_subset subW;rw [length_append] at hl;exact hl
    have c2Cov : (C2 p).length ≤ (C2pp p).length+(select (C2 p) (fun a => E y1 (u2 a))).length+(select (C2 p) (fun a => E y1 (hW4 p a))).length := by
      have per (a : V) (_ : a∈C2 p) : 1 ≤ flag (¬ E y1 (u2 a)∧¬ E y1 (hW4 p a))+flag (E y1 (u2 a))+flag (E y1 (hW4 p a)) := by
        by_cases e1 : E y1 (u2 a) <;> by_cases e2 : E y1 (hW4 p a) <;> simp [flag,e1,e2]
      have sm := total_le (xs := C2 p) per;rw [total_const,total_add,total_add,total_flag,total_flag,total_flag] at sm;change (C2 p).length*1 ≤ (C2pp p).length+_+_ at sm;omega
    exact ⟨by omega,by omega⟩
  have bU2Eq : (select Ac (fun a => ∃ y∈Y,Bare E (u2 a) y)).length=bU2 := by
    unfold bU2 select;congr 1;apply filter_congr;intro a _;have sym : Bare E (u2 a) y1↔Bare E y1 (u2 a) := ⟨bare_symm C.graph.symm,bare_symm C.graph.symm⟩;simp only [eqY,List.mem_singleton,exists_eq_left,sym]
  by_cases hpd1 : P_D.length=1
  ·
    have hp1_2 : P_1.length=2 := by omega
    have exc0 : excess E S X=0 := by omega
    have acGe8 : 8 ≤ Ac.length := by omega
    have allA4eq (p : V) (hp : p∈P) : (A4 p).length=Ac.length := by
      have b := a4Loss p hp;have g0 : gap p=0 := by have := total_mem hp gap;omega
      have h0 : total (select H5 (fun w => Bare E w p)) (fun w => hits E w A)=0 := by
        have := total_mem hp (fun q => total (select H5 (fun w => Bare E w q)) (fun w => hits E w A));omega
      have leA : (A4 p).length ≤ Ac.length := length_filter_le ..;omega
    have exD1 := len1 hpd1;have ex12 := len2 hp1_2;obtain ⟨p0,eqD⟩ := exD1;obtain ⟨p1,p2,eq1⟩ := ex12;have dm0 := doubleMin p0 (by simp [eqD])
    have sb1 := lbSingleBasic p1 (by simp [eq1]);have sb2 := lbSingleBasic p2 (by simp [eq1]);have sr1 := singleExtraRich p1 (by simp [eq1]);have sr2 := singleExtraRich p2 (by simp [eq1])
    have cr1 := c1c2Rel p1 (by simp [eq1]);have cr2 := c1c2Rel p2 (by simp [eq1]);have a0e := allA4eq p0 (ms.1 (show p0∈P_D by simp [eqD])).1
    have a1e := allA4eq p1 (ms.1 (show p1∈P_1 by simp [eq1])).1
    have a2e := allA4eq p2 (ms.1 (show p2∈P_1 by simp [eq1])).1
    dsimp only at cr1 cr2;rw [eqD,eq1] at sumAllAc splitHelpers y1DisjointBounds;simp only [total_cons,total_nil,Nat.add_zero,length_cons,length_nil] at sumAllAc splitHelpers y1DisjointBounds;rw [hy1Len,bU2Eq] at lbY
    rw [a0e,hy1Len] at dm0
    have r1Eq : (select (A4 p1) (fun a => Bare E (pick1 p1) (u1 a)∧Bare E (pick1 p1) (u2 a))).length=Ac.length - (G1 p1).length := by
      have sp := length_split (A4 p1) (fun a => Bare E (pick1 p1) (u1 a)∧Bare E (pick1 p1) (u2 a));change _+(G1 p1).length=(A4 p1).length at sp;omega
    have r2Eq : (select (A4 p2) (fun a => Bare E (pick1 p2) (u1 a)∧Bare E (pick1 p2) (u2 a))).length=Ac.length - (G1 p2).length := by
      have sp := length_split (A4 p2) (fun a => Bare E (pick1 p2) (u1 a)∧Bare E (pick1 p2) (u2 a));change _+(G1 p2).length=(A4 p2).length at sp;omega
    rw [a1e,r1Eq] at sb1;rw [a2e,r2Eq] at sb2
    have hmaster : 2*(Ac.length*(Ac.length - 1))+2*(Ac.length+bU2)+2*(2*Ac.length+1+(Ac.length - 1)*(Ac.length - 2))+2*(Ac.length+(Ac.length - (G1 p1).length))+2*(Ac.length+(Ac.length - (G1 p2).length)) +
        (C2 p1).length*((C2 p1).length - 1)+(C2pp p1).length*((C2pp p1).length - 1) +
        (C2 p2).length*((C2 p2).length - 1)+(C2pp p2).length*((C2pp p2).length - 1) ≤
        44*Ac.length := by
      have hge2 : Ac.length ≥ 2 := by omega
      simp only [show 2 - 1=1 by decide,dblMin,if_pos hge2] at dm0
      rw [show Ac.length - 1 - 1=Ac.length - 2 by omega] at dm0
      omega
    have r1Le1 : Ac.length - (G1 p1).length ≤ 1 := a1e▸sr1.1;have r2Le1 : Ac.length - (G1 p2).length ≤ 1 := a2e▸sr2.1
    have acEU2 : Ac.length+eU2 ≤ 11 := (fun (a b c : Nat) (h : a+b+1+c ≤ 12) => by omega) _ _ _ y1DisjointBounds.2
    have sumS2 : 3*Ac.length - 10 - (Ac.length - (G1 p1).length) - (Ac.length - (G1 p2).length) - bU2 ≤ (C2 p1).length+(C2 p2).length := by
      have aux : ∀ k g1 g2 c11 c12 c21 c22 b ew11 ew12 : Nat,g1 ≤ k → g2 ≤ k → c11+c21=g1 → c12+c22=g2 → c11 ≤ ew11+b → c12 ≤ ew12+b → k+b+1+(ew11+ew12) ≤ 11 →
          3*k - 10 - (k - g1) - (k - g2) - b ≤ c21+c22 := by intros;omega
      exact aux Ac.length (G1 p1).length (G1 p2).length (C1 p1).length (C1 p2).length (C2 p1).length (C2 p2).length bU2 _ _ (a1e▸length_filter_le ..) (a2e▸length_filter_le ..) sr1.2.1 sr2.2.1 cr1.1 cr2.1 y1DisjointBounds.1
    have sumS2pp : 3*Ac.length - 11 - (Ac.length - (G1 p1).length) - (Ac.length - (G1 p2).length) - eU2 ≤ (C2pp p1).length+(C2pp p2).length := by
      have aux : ∀ k g1 g2 c11 c12 c21 c22 pp1 pp2 e ew1 ew2 : Nat,g1 ≤ k → g2 ≤ k → c11+c21=g1 → c12+c22=g2 → c11+c21 ≤ pp1+e+ew1 → c12+c22 ≤ pp2+e+ew2 → k+e+1+(ew1+ew2) ≤ 12 →
          3*k - 11 - (k - g1) - (k - g2) - e ≤ pp1+pp2 := by intros;omega
      exact aux Ac.length (G1 p1).length (G1 p2).length (C1 p1).length (C1 p2).length (C2 p1).length (C2 p2).length (C2pp p1).length (C2pp p2).length eU2 _ _ (a1e▸length_filter_le ..) (a2e▸length_filter_le ..)
        sr1.2.1 sr2.2.1 cr1.2 cr2.2 y1DisjointBounds.2
    have mono2 {a b : Nat} (h : a ≤ b) : a*(a - 2) ≤ b*(b - 2) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 2);have qS2 := Nat.le_trans (mono2 sumS2) (two_sq_sum_ge (C2 p1).length (C2 p2).length)
    have qS2pp := Nat.le_trans (mono2 sumS2pp) (two_sq_sum_ge (C2pp p1).length (C2pp p2).length);have eU2Lt5 : eU2 < 5 := (fun (a b : Nat) (h1 : 8 ≤ a) (h2 : a+b ≤ 11) => by omega) _ _ acGe8 acEU2
    have hlt := arith_d12_y1_pd1_p12 ⟨Ac.length,Nat.lt_succ_of_le acLe9⟩ ⟨Ac.length - (G1 p1).length,Nat.lt_succ_of_le r1Le1⟩ ⟨Ac.length - (G1 p2).length,Nat.lt_succ_of_le r2Le1⟩ ⟨bU2,Nat.lt_succ_of_le bU2Le1⟩ ⟨eU2,eU2Lt5⟩ acGe8 acEU2
    dsimp only at hlt
    have fin1 : ∀ a b c d e f g h i k : Nat,2*a+2*b+2*c+2*d+2*e+f+g+h+i ≤ 44*k → ∀ s2 s2p : Nat,s2 ≤ 2*(f+h) → s2p ≤ 2*(g+i) →
        88*k < 4*a+4*b+4*c+4*d+4*e+s2+s2p → False := by intros;omega
    exact fin1 _ _ _ _ _ _ _ _ _ Ac.length hmaster _ _ qS2 qS2pp hlt
  ·
    have hpd2 : P_D.length=2 := by omega
    have hp1_1 : P_1.length=1 := by omega
    have acGe7 : 7 ≤ Ac.length := by omega
    have exD2 := len2 hpd2;have ex11 := len1 hp1_1;obtain ⟨p1,p2,eqD⟩ := exD2;obtain ⟨p3,eq1⟩ := ex11;have dm1 := doubleMin p1 (by simp [eqD]);have dm2 := doubleMin p2 (by simp [eqD])
    have sb3 := lbSingleBasic p3 (by simp [eq1]);have sr3 := singleExtraRich p3 (by simp [eq1]);have cr3 := c1c2Rel p3 (by simp [eq1]);dsimp only at cr3;have hp1P := (ms.1 (show p1∈P_D by simp [eqD])).1
    have hp2P := (ms.1 (show p2∈P_D by simp [eqD])).1
    have hp3P := (ms.1 (show p3∈P_1 by simp [eq1])).1
    have permP : P.Perm [p1,p2,p3] := by
      have nd12 : ([p1,p2] : List V).Nodup := eqD▸ndPd;have p12ne : p1≠p2 := fun e => (nodup_cons.1 nd12).1 (by simp [e])
      have p13ne : p1≠p3 := fun e => (ms.1 (show p3∈P_1 by simp [eq1])).2.1 (e▸(ms.1 (show p1∈P_D by simp [eqD])).2)
      have p23ne : p2≠p3 := fun e => (ms.1 (show p3∈P_1 by simp [eq1])).2.1 (e▸(ms.1 (show p2∈P_D by simp [eqD])).2)
      refine (perm_ext_iff_of_nodup ndP (by simp [p12ne,p13ne,p23ne])).mpr (fun p => ?_)
      constructor
      · intro hp
        by_cases hd : Double E S X p
        · have m : p∈P_D := ms.2 ⟨hp,hd⟩;rw [eqD] at m;simp at m;rcases m with rfl | rfl <;> simp
        · have hs : HasSingle E S X p := by
            apply byC;intro ns
            have pos := length_pos_of_mem (ms.2 ⟨hp,ns⟩ : p∈select P (fun q => ¬ HasSingle E S X q));omega
          have m : p∈P_1 := ms.2 ⟨hp,hd,hs⟩;rw [eq1] at m;simp at m;subst m;simp
      · intro hp;simp only [mem_cons,not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
    have h5Perm : total P (fun p => total (select H5 (fun w => Bare E w p)) (fun w => hits E w A))=total (select H5 (fun w => Bare E w p1)) (fun w => hits E w A)+total (select H5 (fun w => Bare E w p2)) (fun w => hits E w A) +
        total (select H5 (fun w => Bare E w p3)) (fun w => hits E w A) := by
      have := (permP.map (fun p => total (select H5 (fun w => Bare E w p)) (fun w => hits E w A))).sum_eq;simpa [total,Nat.add_assoc] using this
    have g10 : gap p1=0 := by have := total_mem hp1P gap;omega
    have g20 : gap p2=0 := by have := total_mem hp2P gap;omega
    have g30 : gap p3=0 := by have := total_mem hp3P gap;omega
    have b1 := a4Loss p1 hp1P;have b2 := a4Loss p2 hp2P;have b3 := a4Loss p3 hp3P;have a4le (p : V) : (A4 p).length ≤ Ac.length := length_filter_le ..
    have dropSum : (Ac.length - (A4 p1).length)+(Ac.length - (A4 p2).length)+(Ac.length - (A4 p3).length) ≤ excess E S X := by
      omega
    have r3Eq : (select (A4 p3) (fun a => Bare E (pick1 p3) (u1 a)∧Bare E (pick1 p3) (u2 a))).length=(A4 p3).length - (G1 p3).length := by
      have sp := length_split (A4 p3) (fun a => Bare E (pick1 p3) (u1 a)∧Bare E (pick1 p3) (u2 a));change _+(G1 p3).length=(A4 p3).length at sp;omega
    rw [r3Eq] at sb3;rw [eqD,eq1] at sumAllAc splitHelpers y1DisjointBounds;simp only [total_cons,total_nil,Nat.add_zero,length_cons,length_nil] at sumAllAc splitHelpers y1DisjointBounds;rw [hy1Len,bU2Eq] at lbY
    rw [hy1Len] at dm1 dm2 acCardBound;simp only [show 2 - 1=1 by decide] at dm1 dm2
    have hmaster : 2*(Ac.length*(Ac.length - 1))+2*(Ac.length+bU2)+2*dblMin (A4 p1).length 1+2*dblMin (A4 p2).length 1+2*((A4 p3).length+((A4 p3).length - (G1 p3).length)) +
        (C2 p3).length*((C2 p3).length - 1)+(C2pp p3).length*((C2pp p3).length - 1) ≤
        44*Ac.length := by omega
    have s2Lo : (A4 p3).length+Ac.length - ((A4 p3).length - (G1 p3).length) - 9 ≤ (C2 p3).length := by
      have aux : ∀ a3 k g3 c1 c2 b ew1 : Nat,g3 ≤ a3 → c1+c2=g3 → c1 ≤ ew1+b → k+b+2+ew1 ≤ 11 → a3+k - (a3 - g3) - 9 ≤ c2 := by intros;omega
      exact aux _ _ _ _ _ _ _ (length_filter_le ..) sr3.2.1 cr3.1 y1DisjointBounds.1
    have s2ppLo : (A4 p3).length+Ac.length - ((A4 p3).length - (G1 p3).length) - 10 ≤ (C2pp p3).length := by
      have aux : ∀ a3 k g3 c1 c2 pp e ewA : Nat,g3 ≤ a3 → c1+c2=g3 → c1+c2 ≤ pp+e+ewA → k+e+2+ewA ≤ 12 → a3+k - (a3 - g3) - 10 ≤ pp := by intros;omega
      exact aux _ _ _ _ _ _ _ _ (length_filter_le ..) sr3.2.1 cr3.2 y1DisjointBounds.2
    have r3Le1 : (A4 p3).length - (G1 p3).length ≤ 1 := sr3.1;have mono1 {a b : Nat} (h : a ≤ b) : a*(a - 1) ≤ b*(b - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1);have qC2 := mono1 s2Lo;have qC2pp := mono1 s2ppLo
    have excLe1 : excess E S X ≤ 1 := (fun (g ex lA lP y pd p1 : Nat) (hb : 4*g+2*ex+(lA+lP) ≤ 2+2*y) (hy : y=1) (hpd : pd=2) (hp1 : p1=1) (hlP : 2*p1+3*(3 - pd - p1) ≤ lP) => by omega)
        (total P gap) (excess E S X) (total A (fun a => 8 - load a)) (total P (fun p => 8 - load p)) Y.length P_D.length P_1.length
        (splitLoss▸bud) hy1Len hpd2 hp1_1 lossPBound
    have dSumLe1 : (Ac.length - (A4 p1).length)+(Ac.length - (A4 p2).length)+(Ac.length - (A4 p3).length) ≤ 1 := Nat.le_trans dropSum excLe1
    have dSum0Of7 : Ac.length=7 → (Ac.length - (A4 p1).length)+(Ac.length - (A4 p2).length)+(Ac.length - (A4 p3).length)=0 := fun h7 =>
      (fun (g ex lA lP y pd p1 k ds : Nat) (hb : 4*g+2*ex+(lA+lP) ≤ 2+2*y) (hy : y=1) (hpd : pd=2) (hp1 : p1=1) (hk : k=7) (hlP : 2*p1+3*(3 - pd - p1) ≤ lP)
           (hac : 18 ≤ 2*k+lA+2*1) (hds : ds ≤ ex) => by omega)
        (total P gap) (excess E S X) (total A (fun a => 8 - load a)) (total P (fun p => 8 - load p)) Y.length P_D.length P_1.length Ac.length _
        (splitLoss▸bud) hy1Len hpd2 hp1_1 h7 lossPBound acCardBound dropSum
    have d1Le1 : Ac.length - (A4 p1).length ≤ 1 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) dSumLe1)
    have d2Le1 : Ac.length - (A4 p2).length ≤ 1 := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) dSumLe1)
    have d3Le1 : Ac.length - (A4 p3).length ≤ 1 := Nat.le_trans (Nat.le_add_left _ _) dSumLe1
    have hlt := arith_d12_y1_pd2_p11 ⟨Ac.length,Nat.lt_succ_of_le acLe9⟩ ⟨Ac.length - (A4 p1).length,Nat.lt_succ_of_le d1Le1⟩ ⟨Ac.length - (A4 p2).length,Nat.lt_succ_of_le d2Le1⟩
      ⟨Ac.length - (A4 p3).length,Nat.lt_succ_of_le d3Le1⟩ ⟨(A4 p3).length - (G1 p3).length,Nat.lt_succ_of_le r3Le1⟩
      acGe7 dSumLe1 dSum0Of7
    have e1 : Ac.length - (Ac.length - (A4 p1).length)=(A4 p1).length := Nat.sub_sub_self (a4le p1);have e2 : Ac.length - (Ac.length - (A4 p2).length)=(A4 p2).length := Nat.sub_sub_self (a4le p2)
    have e3 : Ac.length - (Ac.length - (A4 p3).length)=(A4 p3).length := Nat.sub_sub_self (a4le p3);dsimp only at hlt;rw [e1,e2,e3] at hlt
    have fin2 : ∀ a b c d e f g h k : Nat,2*a+2*(b+k)+2*c+2*d+2*e+f+g ≤ h → ∀ f0 g0 : Nat,f0 ≤ f → g0 ≤ g → h < 2*a+2*b+2*c+2*d+2*e+f0+g0 → False := by intros;omega
    exact fin2 _ _ _ _ _ _ _ _ _ hmaster _ _ qC2 qC2pp hlt
private theorem free_fourteen_of_exceptional_center74 {n : Nat}
    (adj : Fin n → Fin n → Prop) (symm : ∀ {a b},adj a b → adj b a) (irr : ∀ a,¬ adj a a)
    (four : ∀ {s x y b},adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
    (center : Fin n) (core extras exterior : List (Fin n))
    (world : (center :: ((core++extras)++exterior)).Nodup)
    (worldCovers : ∀ z,z∈center :: ((core++extras)++exterior))
    (order : (center :: ((core++extras)++exterior)).length=n)
    (linkEdges : Nat) (exceptional : Exceptional74 n ⟨core.length,(core++extras).length,linkEdges⟩)
    (coreLinkIncidences : 2*linkEdges ≤ total core (fun s => (nbrs adj (core++extras) s).length))
    (spokes : ∀ s∈core++extras,adj s center)
    (extV : ∀ x∈exterior,¬ adj center x)
    (hit : ∀ x∈exterior,∃ s∈core++extras,adj x s)
    (coreNonbare : ∀ s∈core,8 ≤ nonbareDegree adj (center :: ((core++extras)++exterior)) s)
    (coreSpoke : ∀ s∈core,¬ Bare adj s center)
    (kinds : ∀ p∈extras,Pure adj p∨5 ≤ nonbareDegree adj (center :: ((core++extras)++exterior)) p) :
    ∃ L : List (Fin n),L.Nodup∧L.length=14∧Free adj L := by
  classical
  apply byC;intro no
  obtain ⟨rfl,nine,d12or13,fourteen⟩ : n=74∧core.length=9∧((core++extras).length=12∨(core++extras).length=13)∧14 ≤ linkEdges := by
    simpa [Exceptional74] using exceptional
  simp only [length_cons,length_append] at order
  rcases d12or13 with twelve | thirteen
  · simp only [length_append] at twelve
    have threeP : extras.length=3 := by omega
    have outside : exterior.length=61 := by omega
    have G := neighborhood_under_no_fourteen (E := adj) symm irr four world spokes no
    have deg : ∀ s∈core++extras,(nbrs adj (center :: ((core++extras)++exterior)) s).length ≤ 13 := fun s _ => G.degree_le_cap world s
    exact no_center74_d12 (E := adj) (v := center) (A := core) (P := extras) (X := exterior) ⟨G,world,worldCovers,nine,threeP,outside,spokes,extV,hit,deg,coreNonbare,by omega,coreSpoke,kinds⟩
  · simp only [length_append] at thirteen
    have fourP : extras.length=4 := by omega
    have outside : exterior.length=60 := by omega
    have G := neighborhood_of_no_fourteen (E := adj) symm irr four world (by simp [nine,fourP]) spokes no
    have deg : ∀ s∈core++extras,(nbrs adj (center :: ((core++extras)++exterior)) s).length ≤ 13 := fun s _ => by simpa [nine,fourP] using G.degree_le_cap world s
    exact no_center74_d13 (E := adj) (v := center) (A := core) (P := extras) (X := exterior) ⟨G,world,worldCovers,nine,fourP,outside,spokes,extV,deg,coreNonbare,by omega,coreSpoke,kinds⟩
end
end Erdos151Order74
end

section
namespace Erdos151Global
open Erdos151Threshold14 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
private structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {a b},adj a b → adj b a
  irr : ∀ a,¬ adj a a
namespace Graph
variable {V : Type}
private def Sub (F G : Graph V) := ∀ ⦃a b⦄,F.adj a b → G.adj a b
private def Triangle (G : Graph V) (a b c : V) := G.adj a b∧G.adj a c∧G.adj b c
private def TriangleFree (G : Graph V) := ∀ ⦃a b c⦄,¬ G.Triangle a b c
private def FourFree (G : Graph V) :=
  ∀ ⦃s x y b⦄,G.adj s x → G.adj s y → G.adj s b → G.adj x y → G.adj x b → ¬ G.adj y b
private def HasSafe (G : Graph V) (k : Nat) := ∃ l : List V,l.Nodup∧l.length=k∧Free G.adj l
private def Independent (G : Graph V) (l : List V) := ∀ a∈l,∀ b∈l,¬ G.adj a b
private def RamseyThreshold (n k : Nat) := ∀ F : Graph (Fin n),F.TriangleFree →
  ∃ l : List (Fin n),l.Nodup∧l.length=k∧F.Independent l
private def SameEdge (a b x y : V) := (x=a∧y=b)∨(x=b∧y=a)
private theorem SameEdge.flip {a b x y : V} (h : SameEdge a b x y) : SameEdge a b y x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [SameEdge]
private def add (G : Graph V) (a b : V) (ne : a≠b) : Graph V where
  adj x y := G.adj x y∨SameEdge a b x y
  symm := fun h => h.elim (fun e => .inl (G.symm e)) (fun e => .inr e.flip)
  irr x h := by
    rcases h with old | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact G.irr x old
    · exact ne h
    · exact ne h.symm
private def erase (G : Graph V) (a b : V) : Graph V where
  adj x y := G.adj x y∧¬ SameEdge a b x y
  symm := fun h => ⟨G.symm h.1,fun eq => h.2 eq.flip⟩
  irr x h := G.irr x h.1
private theorem triangle_of_add {G : Graph V} {a b : V} (ne : a≠b)
    (apart : ¬ ∃ z,G.adj a z∧G.adj b z) {x y z : V}
    (tri : (G.add a b ne).Triangle x y z) : G.Triangle x y z := by
  let F := G.add a b ne
  have old {s t w : V} (st : F.adj s t) (sw : F.adj s w) (tw : F.adj t w) : G.adj s t := by
    have disjoint (w : V) (aw : F.adj a w) (bw : F.adj b w) : False := by
      have wa : w≠a := fun eq => F.irr a (eq▸aw);have wb : w≠b := fun eq => F.irr b (eq▸bw)
      have recover {x : V} (xw : F.adj x w) : G.adj x w :=
        xw.resolve_right (fun h => h.elim (fun e => wb e.2) (fun e => wa e.2))
      exact apart ⟨w,recover aw,recover bw⟩
    rcases st with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact False.elim (disjoint w sw tw)
    · exact False.elim (disjoint w tw sw)
  exact ⟨old tri.1 tri.2.1 tri.2.2,old tri.2.1 tri.1 (F.symm tri.2.2),old tri.2.2 (F.symm tri.1) (F.symm tri.2.1)⟩
private structure Coloring (G : Graph V) where
  red : Graph V
  blue : Graph V
  edge : ∀ {x y},G.adj x y↔red.adj x y∨blue.adj x y
  disjoint : ∀ {x y},red.adj x y → ¬ blue.adj x y
  redFree : red.TriangleFree
  blueFree : blue.TriangleFree
private def Coloring.swap {G : Graph V} (C : G.Coloring) : G.Coloring where
  red := C.blue
  blue := C.red
  edge := C.edge.trans Or.comm
  disjoint := fun hb hr => C.disjoint hr hb
  redFree := C.blueFree
  blueFree := C.redFree
private def IsRamsey (G : Graph V) := ¬ Nonempty G.Coloring
private theorem ramsey_of_counterexample {n k : Nat} (G : Graph (Fin n))
    (threshold : RamseyThreshold n k) (bad : ¬ G.HasSafe k) : G.IsRamsey := by
  rintro ⟨C⟩
  let F : Graph (Fin n) := {
    adj := fun x y => C.red.adj x y∨Bare G.adj x y
    symm := fun h => h.elim (fun r => .inl (C.red.symm r)) (fun b => .inr (bare_symm G.symm b))
    irr := fun x h => h.elim (C.red.irr x) (fun b => G.irr x b.1) }
  have sub : F.Sub G := fun ⦃_ _⦄ h => h.elim (fun r => C.edge.mpr (.inl r)) (fun b => b.1)
  have tf : F.TriangleFree := by
    intro x y z tri
    have red {a b w : Fin n} (ab : F.adj a b) (aw : F.adj a w) (bw : F.adj b w) : C.red.adj a b :=
      ab.resolve_right (fun bare => bare.2 ⟨w,sub aw,sub bw⟩)
    exact C.redFree ⟨red tri.1 tri.2.1 tri.2.2,red tri.2.1 tri.1 (F.symm tri.2.2),red tri.2.2 (F.symm tri.1) (F.symm tri.2.1)⟩
  obtain ⟨l,nd,len,ind⟩ := threshold F tf;apply bad
  refine ⟨l,nd,len,?_,?_⟩
  · intro a ha b hb ab
    apply Classical.byContradiction
    exact fun none => ind a ha b hb (.inr ⟨ab,none⟩)
  · have blue {a b : Fin n} (ha : a∈l) (hb : b∈l) (ab : G.adj a b) : C.blue.adj a b :=
      (C.edge.mp ab).resolve_left (fun red => ind a ha b hb (.inl red))
    intro a ha b hb c hc ab ac bc
    exact C.blueFree ⟨blue ha hb ab,blue ha hc ac,blue hb hc bc⟩
private def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))
private theorem mem_pairs {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x∈xs) (hy : y∈ys) : (x,y)∈pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
private def edgeCount {n : Nat} (G : Graph (Fin n)) : Nat :=
  (select (pairs (List.finRange n) (List.finRange n)) (fun e => G.adj e.1 e.2)).length
private theorem strict_count {α : Type} {xs : List α} {P Q : α → Prop}
    (incl : ∀ x,P x → Q x) {w : α} (hw : w∈xs) (qw : Q w) (pw : ¬ P w) :
    (select xs P).length < (select xs Q).length := by
  have compare (x : α) : flag (P x)+flag (x=w) ≤ flag (Q x) := by
    by_cases eq : x=w
    · subst x; simp [flag,pw,qw]
    · by_cases p : P x
      · simp [flag,eq,p,incl x p]
      · simp [flag,eq,p]
  have allRows := total_le (xs := xs) (fun x _ => compare x);rw [total_add,total_flag,total_flag,total_flag] at allRows;have pos := List.length_pos_of_mem (mem_select.mpr ⟨hw,rfl⟩ : w∈select xs (fun x => x=w));omega
private theorem edgeCount_lt {n : Nat} {F G : Graph (Fin n)} (sub : F.Sub G)
    {a b : Fin n} (old : G.adj a b) (lost : ¬ F.adj a b) : F.edgeCount < G.edgeCount :=
  strict_count (fun _ h => sub h) (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) old lost
private theorem minimize {α : Type} (P : α → Prop) (weight : α → Nat) {seed : α} (start : P seed) :
    ∃ a,P a∧∀ b,P b → weight a ≤ weight b := by
  suffices find : ∀ (k : Nat) (a : α),P a → weight a=k →
      ∃ b,P b∧∀ c,P c → weight b ≤ weight c by exact find _ seed start rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha hk
    by_cases next : ∃ b,P b∧weight b < k
    · obtain ⟨b,hb,lt⟩ := next
      exact ih _ lt b hb rfl
    · exact ⟨a,ha,fun b hb => Nat.le_of_not_gt (fun lt => next ⟨b,hb,hk▸lt⟩)⟩
private def EdgeMinimal (C : Graph V) := C.IsRamsey ∧
  ∀ F : Graph V,F.Sub C → (∃ a b,C.adj a b∧¬ F.adj a b) → Nonempty F.Coloring
private theorem exists_minimal_core {n : Nat} (G : Graph (Fin n)) (ramsey : G.IsRamsey) :
    ∃ C : Graph (Fin n),C.Sub G∧C.EdgeMinimal := by
  let P := fun F : Graph (Fin n) => F.Sub G∧F.IsRamsey;obtain ⟨C,hC,least⟩ := minimize P edgeCount (seed := G) ⟨fun ⦃_ _⦄ h => h,ramsey⟩
  refine ⟨C,hC.1,hC.2,?_⟩
  intro F sub missing
  obtain ⟨a,b,old,lost⟩ := missing;apply Classical.byContradiction
  intro h
  exact (Nat.not_le_of_lt (edgeCount_lt sub old lost)) (least F ⟨fun ⦃_ _⦄ e => hC.1 (sub e),h⟩)
private def Coloring.extendRed {G : Graph V} {a b : V} (ab : G.adj a b)
    (C : (G.erase a b).Coloring) (apart : ¬ ∃ z,C.red.adj a z∧C.red.adj b z) : G.Coloring := by
  have ne : a≠b := fun eq => G.irr b (eq▸ab)
  have existing {x y : V} (e : SameEdge a b x y) : G.adj x y := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ab
    · exact G.symm ab
  refine ⟨C.red.add a b ne,C.blue,?_,?_,?_,C.blueFree⟩
  · intro x y
    constructor
    · intro xy
      by_cases eq : SameEdge a b x y
      · exact .inl (.inr eq)
      · exact (C.edge.mp ⟨xy,eq⟩).elim (fun r => .inl (.inl r)) Or.inr
    · rintro ((red | eq) | blue)
      · exact (C.edge.mpr (.inl red)).1
      · exact existing eq
      · exact (C.edge.mpr (.inr blue)).1
  · intro x y red blue
    exact red.elim (fun old => C.disjoint old blue) (C.edge.mpr (.inr blue)).2
  · exact fun ⦃_ _ _⦄ tri => C.redFree (triangle_of_add ne apart tri)
private theorem EdgeMinimal.two_triangles {C : Graph V} (minimal : C.EdgeMinimal) {a b : V} (ab : C.adj a b) :
    ∃ r s,r≠s∧(C.adj a r∧C.adj b r)∧(C.adj a s∧C.adj b s) := by
  have lost : ¬ (C.erase a b).adj a b := fun e => e.2 (.inl ⟨rfl,rfl⟩);obtain ⟨col⟩ := minimal.2 (C.erase a b) (fun ⦃_ _⦄ e => e.1) ⟨a,b,ab,lost⟩
  have path (colors : (C.erase a b).Coloring) : ∃ z,colors.red.adj a z∧colors.red.adj b z := by
    apply Classical.byContradiction
    exact fun none => minimal.1 ⟨colors.extendRed ab none⟩
  obtain ⟨r,ar,br⟩ := path col;obtain ⟨s,as,bs⟩ := path col.swap
  exact ⟨r,s,fun eq => col.disjoint ar (eq▸as),⟨(col.edge.mpr (.inl ar)).1,(col.edge.mpr (.inl br)).1⟩,⟨(col.edge.mpr (.inr as)).1,(col.edge.mpr (.inr bs)).1⟩⟩
end Graph
end
end Erdos151Global
end
section
namespace Erdos151Global.Graph
open Erdos151Threshold14 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {n : Nat}
private def DiameterTwo (G : Graph V) :=
  ∀ a b,a≠b → ¬ G.adj a b → ∃ w,G.adj a w∧G.adj b w
private def TriangleNeighbors (G : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => G.adj v x∧¬ Bare G.adj v x)
private def HostKinds (G : Graph (Fin n)) :=
  ∀ v,Pure G.adj v∨5 ≤ (G.TriangleNeighbors v).length
private def tripleList (n : Nat) :=
  pairs (List.finRange n) (pairs (List.finRange n) (List.finRange n))
private def triangleCount (G : Graph (Fin n)) :=
  (select (tripleList n) (fun t => G.Triangle t.1 t.2.1 t.2.2)).length
private theorem four_of_triangles {F G : Graph V} (four : G.FourFree)
    (back : ∀ {a b c},F.Triangle a b c → G.Triangle a b c) : F.FourFree := by
  intro a b c d ab ac ad bc bd cd
  have abc := back ⟨ab,ac,bc⟩;have abd := back ⟨ab,ad,bd⟩;have acd := back ⟨ac,ad,cd⟩;exact four abc.1 abc.2.1 abd.2.1 abc.2.2 abd.2.2 acd.2.2
private theorem free_before_add {G : Graph V} {a b : V} (ne : a≠b)
    (apart : ¬ ∃ z,G.adj a z∧G.adj b z) {l : List V}
    (free : Free (G.add a b ne).adj l) : Free G.adj l := by
  constructor
  · intro x hx y hy xy
    obtain ⟨z,xz,yz⟩ := free.1 x hx y hy (.inl xy);exact ⟨z,(triangle_of_add ne apart ⟨.inl xy,xz,yz⟩).2⟩
  · intro x hx y hy z hz xy xz yz
    exact free.2 x hx y hy z hz (.inl xy) (.inl xz) (.inl yz)
private def prune (G : Graph V) (v : V) (D : V → Prop) : Graph V where
  adj x y := G.adj x y∧¬ (x=v∧D y)∧¬ (y=v∧D x)
  symm := fun h => ⟨G.symm h.1,h.2.2,h.2.1⟩
  irr x h := G.irr x h.1
private structure SpokeCut (G : Graph V) (v : V) (D : V → Prop) : Prop where
  nonbare : ∀ x,D x → G.adj v x∧¬ Bare G.adj v x
  independent : ∀ {x y},D x → D y → ¬ G.adj x y
  neighbors : ∀ {x y z},D x → G.adj x y → G.adj v y → G.adj v z → G.adj y z → D z
private theorem free_before_prune {G : Graph V} {v : V} {D : V → Prop}
    (cut : SpokeCut G v D) {l : List V} (free : Free (G.prune v D).adj l) : Free G.adj l := by
  let F := G.prune v D
  have noBare {x y : V} (hx : x∈l) (hy : y∈l) (bare : Bare F.adj x y) : False :=
    bare.2 (free.1 x hx y hy bare.1)
  have blocked {x y : V} (dx : D x) (vy : G.adj v y) (xy : G.adj x y) : Bare F.adj v y := by
    have kept : ¬ D y := fun dy => cut.independent dx dy xy
    refine ⟨⟨vy,fun h => kept h.2,fun h => G.irr v (h.1▸vy)⟩,?_⟩
    rintro ⟨z,vz,yz⟩
    exact vz.2.1 ⟨rfl,cut.neighbors dx xy vy vz.1 yz.1⟩
  have through {x y : V} (hv : v∈l) (hx : x∈l) (hy : y∈l)
      (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y) : False := by
    by_cases dx : D x
    · exact noBare hv hy (blocked dx vy xy)
    by_cases dy : D y
    · exact noBare hv hx (blocked dy vx (G.symm xy))
    have xv : x≠v := fun e => G.irr v (e▸vx);have yv : y≠v := fun e => G.irr v (e▸vy)
    exact free.2 v hv x hx y hy ⟨vx,fun h => dx h.2,fun h => xv h.1⟩ ⟨vy,fun h => dy h.2,fun h => yv h.1⟩ ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
  constructor
  · intro a ha b hb ab
    apply Classical.byContradiction
    intro none
    have bare : Bare G.adj a b := ⟨ab,none⟩
    have kept : F.adj a b := by
      refine ⟨ab,?_,?_⟩
      · rintro ⟨rfl,db⟩
        exact (cut.nonbare _ db).2 bare
      · rintro ⟨rfl,da⟩
        exact (cut.nonbare _ da).2 (bare_symm G.symm bare)
    obtain ⟨z,az,bz⟩ := free.1 a ha b hb kept;exact none ⟨z,az.1,bz.1⟩
  · intro a ha b hb c hc ab ac bc
    by_cases av : a=v
    · subst a; exact through ha hb hc ab ac bc
    by_cases bv : b=v
    · subst b; exact through hb ha hc (G.symm ab) bc ac
    by_cases cv : c=v
    · subst c; exact through hc ha hb (G.symm ac) (G.symm bc) ab
    have keep {x y : V} (xy : G.adj x y) (xv : x≠v) (yv : y≠v) : F.adj x y :=
      ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
    exact free.2 a ha b hb c hc (keep ab av bv) (keep ac av cv) (keep bc bv cv)
private theorem triangle_neighbor {G : Graph (Fin n)} {v x y : Fin n}
    (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y) : x∈G.TriangleNeighbors v :=
  mem_select.mpr ⟨List.mem_finRange x,vx,fun b => b.2 ⟨y,vy,xy⟩⟩
private theorem small_spoke_cut {G : Graph (Fin n)} (four : G.FourFree) {v : Fin n}
    (impure : ¬ Pure G.adj v) (small : (G.TriangleNeighbors v).length ≤ 4) :
    ∃ (D : Fin n → Prop) (x y : Fin n),SpokeCut G v D∧D x∧G.Triangle v x y := by
  let T := G.TriangleNeighbors v;have spoke {x : Fin n} (hx : x∈T) : G.adj v x∧¬ Bare G.adj v x := (mem_select.mp hx).2
  have anyTri : ∃ x y,G.Triangle v x y := by
    apply Classical.byContradiction
    intro none
    apply impure
    intro x xv
    exact ⟨xv,fun ⟨y,xy,vy⟩ => none ⟨x,y,G.symm xv,vy,xy⟩⟩
  by_cases fork : ∃ t∈T,∃ a∈T,∃ b∈T,a≠b∧G.adj t a∧G.adj t b
  · obtain ⟨t,ht,a,ha,b,hb,ab,ta,tb⟩ := fork
    let D := fun x => x∈T∧G.adj t x
    have independent {x y : Fin n} (dx : D x) (dy : D y) : ¬ G.adj x y :=
      four (spoke ht).1 (spoke dx.1).1 (spoke dy.1).1 dx.2 dy.2
    have rest {y z : Fin n} (hy : y∈T) (hz : z∈T)
        (ty : ¬ G.adj t y) (tz : ¬ G.adj t z) (yz : G.adj y z) : False := by
      have five : [t,a,b,y,z].Nodup := by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil];have irr := G.irr;have zy := G.symm yz
        grind only [irr]
      have sub : [t,a,b,y,z]⊆T := by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | no <;> first | assumption | contradiction
      have many := five.length_le_of_subset sub;change 5 ≤ (G.TriangleNeighbors v).length at many;omega
    refine ⟨D,a,t,⟨fun _ dx => spoke dx.1,fun dx dy => independent dx dy,?_⟩,⟨ha,ta⟩,(spoke ha).1,(spoke ht).1,G.symm ta⟩
    intro x y z dx xy vy vz yz
    have hy : y∈T := triangle_neighbor vy vz yz;have hz : z∈T := triangle_neighbor vz vy (G.symm yz)
    refine ⟨hz,Classical.byContradiction (fun tz => ?_)⟩
    exact rest hy hz (fun ty => independent dx ⟨hy,ty⟩ xy) tz yz
  · obtain ⟨x,y,vx,vy,xy⟩ := anyTri
    have hx := triangle_neighbor vx vy xy
    refine ⟨(·=x),x,y,⟨fun a eq => eq▸spoke hx,?_,?_⟩,rfl,vx,vy,xy⟩
    · rintro _ _ rfl rfl
      exact G.irr _
    · intro a b c eq ab vb vc bc
      subst a;apply Classical.byContradiction
      intro ne
      exact fork ⟨b,triangle_neighbor vb vc bc,c,triangle_neighbor vc vb (G.symm bc),x,hx,ne,bc,G.symm ab⟩
private theorem kinds_of_minimal_triangles {k : Nat} {G : Graph (Fin n)} (four : G.FourFree)
    (bad : ¬ G.HasSafe k) (least : ∀ F : Graph (Fin n),F.FourFree → ¬ F.HasSafe k →
      G.triangleCount ≤ F.triangleCount) : G.HostKinds := by
  intro v
  by_cases pure : Pure G.adj v
  · exact .inl pure
  refine .inr (Nat.le_of_not_gt (fun lt => ?_))
  obtain ⟨D,x,y,cut,dx,tri⟩ := small_spoke_cut four pure (by omega);let F := G.prune v D;have back {a b c : Fin n} (t : F.Triangle a b c) : G.Triangle a b c := ⟨t.1.1,t.2.1.1,t.2.2.1⟩
  have loss : ¬ F.Triangle v x y := fun t => t.1.2.1 ⟨rfl,dx⟩
  have fewer : F.triangleCount < G.triangleCount := strict_count (fun _ t => back t) (mem_pairs (List.mem_finRange v) (mem_pairs (List.mem_finRange x) (List.mem_finRange y))) tri loss
  exact (Nat.not_le_of_lt fewer) (least F (four_of_triangles four back) (fun ⟨l,nd,length,safe⟩ => bad ⟨l,nd,length,free_before_prune cut safe⟩))
private theorem exists_selected_host {k : Nat} (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe k) :
    ∃ F : Graph (Fin n),F.FourFree∧¬ F.HasSafe k∧F.DiameterTwo∧F.HostKinds := by
  let Bad := fun F : Graph (Fin n) => F.FourFree∧¬ F.HasSafe k;obtain ⟨M,hM,least⟩ := minimize Bad triangleCount (seed := G) ⟨four,bad⟩;let optimal := fun F : Graph (Fin n) => Bad F∧F.triangleCount=M.triangleCount
  let cap := (pairs (List.finRange n) (List.finRange n)).length;obtain ⟨F,hF,best⟩ := minimize optimal (fun H => cap - H.edgeCount) (seed := M) ⟨hM,rfl⟩
  have minF (H : Graph (Fin n)) (h4 : H.FourFree) (hb : ¬ H.HasSafe k) :
      F.triangleCount ≤ H.triangleCount := hF.2▸least H ⟨h4,hb⟩
  refine ⟨F,hF.1.1,hF.1.2,?_,kinds_of_minimal_triangles hF.1.1 hF.1.2 minF⟩
  intro a b ne nonedge
  apply Classical.byContradiction
  intro apart
  let J := F.add a b ne;have back {x y z : Fin n} (t : J.Triangle x y z) : F.Triangle x y z := triangle_of_add ne apart t
  have fwd {x y z : Fin n} (t : F.Triangle x y z) : J.Triangle x y z :=
    ⟨.inl t.1,.inl t.2.1,.inl t.2.2⟩
  have same : J.triangleCount=F.triangleCount := Nat.le_antisymm (select_mono (fun _ t => back t)) (select_mono (fun _ t => fwd t))
  have hJ : optimal J := ⟨⟨four_of_triangles hF.1.1 back,fun ⟨l,nd,len,safe⟩ => hF.1.2 ⟨l,nd,len,free_before_add ne apart safe⟩⟩,same.trans hF.2⟩;have compare := best J hJ
  have grew : F.edgeCount < J.edgeCount := edgeCount_lt (fun ⦃_ _⦄ h => .inl h) (.inr (.inl ⟨rfl,rfl⟩) : J.adj a b) nonedge;have limit : J.edgeCount ≤ cap := List.length_filter_le ..;omega
end
end Erdos151Global.Graph
end
section
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {n : Nat}
private def AlmostCut (G : Graph V) (L : List V) :=
  ∃ (side : V → Prop) (a b : V),∀ x∈L,∀ y∈L,G.adj x y → (side x↔side y) → SameEdge a b x y
private theorem exhaust {xs ys : List V} (nd : xs.Nodup) (sub : xs⊆ys)
    (cap : ys.length ≤ xs.length) : ys⊆xs := by
  intro x hx
  apply Classical.byContradiction
  intro missing
  have longer := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset
    (show x :: xs⊆ys by intro y hy; rcases List.mem_cons.mp hy with rfl | h; exact hx; exact sub h)
  simp only [List.length_cons] at longer;omega
private def Fork (G : Graph V) (R : List V) :=
  ∃ m∈R,∃ p∈R,∃ q∈R,p≠q∧G.adj m p∧G.adj m q
private theorem only_edge {G : Graph V} {R : List V} (cap : R.length ≤ 3)
    (noFork : ¬ Fork G R) (fallback : V) :
    ∃ a b,∀ x∈R,∀ y∈R,G.adj x y → SameEdge a b x y := by
  by_cases edge : ∃ a∈R,∃ b∈R,G.adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := edge
    have unique {w x y : V} (hw : w∈R) (hx : x∈R) (hy : y∈R)
        (wx : G.adj w x) (wy : G.adj w y) : x=y :=
      Classical.byContradiction (fun ne => noFork ⟨w,hw,x,hx,y,hy,ne,wx,wy⟩)
    refine ⟨a,b,?_⟩
    intro x hx y hy xy
    by_cases xa : x=a
    · subst x; exact .inl ⟨rfl,unique ha hy hb xy ab⟩
    by_cases xb : x=b
    · subst x; exact .inr ⟨rfl,unique hb hy ha xy (G.symm ab)⟩
    have ne : a≠b := fun e => G.irr b (e▸ab);have nd : [x,a,b].Nodup := by simp [xa,xb,ne]
    have sub : [x,a,b]⊆R := by simp [List.cons_subset,hx,ha,hb]
    have member := exhaust nd sub (by simpa using cap) hy;simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact False.elim (G.irr _ xy)
    · exact False.elim (xb (unique ha hx hb (G.symm xy) ab))
    · exact False.elim (xa (unique hb hx ha (G.symm xy) (G.symm ab)))
  · exact ⟨fallback,fallback,fun x hx y hy xy => False.elim (edge ⟨x,hx,y,hy,xy⟩)⟩
private theorem enough_degree {G : Graph V} {L : List V} (nd : L.Nodup) (size : L.length=7)
    (diam : ∀ a∈L,∀ b∈L,a≠b → ¬ G.adj a b → ∃ w∈L,G.adj a w∧G.adj b w) :
    ∃ t∈L,3 ≤ (nbrs G.adj L t).length := by
  apply Classical.byContradiction
  intro no
  have bound (t : V) (ht : t∈L) : (nbrs G.adj L t).length ≤ 2 := Nat.le_of_not_gt (fun h => no ⟨t,ht,h⟩);obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (show 0 < L.length by omega)
  let A := nbrs G.adj L t;let rest := fun a => select (nbrs G.adj L a) (·≠t)
  have one (a : V) (ha : a∈A) : (rest a).length ≤ 1 := by
    obtain ⟨inside,ta⟩ := mem_select.mp ha;have keep : t∈nbrs G.adj L a := mem_select.mpr ⟨ht,G.symm ta⟩;have count := select_omit_length (nd.sublist List.filter_sublist) keep;have two := bound a inside
    change (rest a).length+1=(nbrs G.adj L a).length at count;omega
  have cover : L⊆t :: (A++A.flatMap rest) := by
    intro x hx
    by_cases eq : x=t
    · exact List.mem_cons.mpr (.inl eq)
    by_cases near : G.adj t x
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_select.mpr ⟨hx,near⟩))
    obtain ⟨w,hw,tw,xw⟩ := diam t ht x hx (Ne.symm eq) near;exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,mem_select.mpr ⟨hw,tw⟩,mem_select.mpr ⟨mem_select.mpr ⟨hx,G.symm xw⟩,eq⟩⟩))
  have paths := total_le (xs := A) one;rw [total_const] at paths;have count := nd.length_le_of_subset cover;simp only [List.length_cons,List.length_append,List.length_flatMap] at count
  change L.length ≤ A.length+total A (fun a => (rest a).length)+1 at count;have two : A.length ≤ 2 := bound t ht;omega
private def linkRemainder (G : Graph V) (L : List V) (t : V) :=
  select (select L (fun x => ¬ G.adj t x)) (·≠t)
@[simp] private theorem mem_linkRemainder {G : Graph V} {L : List V} {t x : V} :
    x∈G.linkRemainder L t↔x∈L∧¬ G.adj t x∧x≠t := by
  simp [linkRemainder,and_assoc]
private theorem neighbors_remainder_partition {G : Graph V} {L : List V} (nd : L.Nodup) {t : V} (ht : t∈L) :
    L.Perm (nbrs G.adj L t++(t :: G.linkRemainder L t)) := by
  have ndA : (nbrs G.adj L t).Nodup := nd.sublist List.filter_sublist;have ndR : (G.linkRemainder L t).Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  have ndT := List.nodup_cons.mpr ⟨fun h => (mem_linkRemainder.mp h).2.2 rfl,ndR⟩;apply (List.perm_ext_iff_of_nodup nd (List.nodup_append.mpr ⟨ndA,ndT,?_⟩)).mpr
  · intro x
    simp only [List.mem_append,List.mem_cons,mem_linkRemainder,nbrs,mem_select]
    by_cases eq : x=t
    · subst x; simp [ht]
    · by_cases near : G.adj t x <;> simp [eq,near]
  · rintro x hx _ hy rfl
    rcases List.mem_cons.mp hy with rfl | h
    · exact G.irr _ (mem_select.mp hx).2
    · exact (mem_linkRemainder.mp h).2.1 (mem_select.mp hx).2
private theorem path_of_no_almost_cut {G : Graph V} {L : List V} {t : V} (nd : L.Nodup)
    (tf : G.TriangleFree) (blocked : ¬ G.AlmostCut L) (cap : (G.linkRemainder L t).length ≤ 3) :
    ∃ m p q,(G.linkRemainder L t).Perm [m,p,q]∧p≠q∧G.adj m p∧G.adj m q ∧
      2 ≤ (nbrs G.adj (nbrs G.adj L t) m).length := by
  let R := G.linkRemainder L t;have memR {x} : x∈R↔x∈L∧¬ G.adj t x∧x≠t := mem_linkRemainder
  have independent {x y : V} (tx : G.adj t x) (ty : G.adj t y) (xy : G.adj x y) : False :=
    tf ⟨tx,ty,xy⟩
  have fork : Fork G R := by
    apply Classical.byContradiction
    intro none
    obtain ⟨a,b,only⟩ := only_edge cap none t;apply blocked
    refine ⟨G.adj t,a,b,?_⟩
    intro x hx y hy xy same
    by_cases tx : G.adj t x
    · exact False.elim (independent tx (same.mp tx) xy)
    have ty : ¬ G.adj t y := fun h => tx (same.mpr h);exact only x (memR.mpr ⟨hx,tx,fun e => ty (e▸xy)⟩) y (memR.mpr ⟨hy,ty,fun e => tx (e▸G.symm xy)⟩) xy
  obtain ⟨m,hm,p,hp,q,hq,pq,mp,mq⟩ := fork;have ne₁ : m≠p := fun eq => G.irr p (eq▸mp);have ne₂ : m≠q := fun eq => G.irr q (eq▸mq);have triple : [m,p,q]⊆R := by simp [List.cons_subset,hm,hp,hq]
  have nd3 : [m,p,q].Nodup := by simp [ne₁,ne₂,pq]
  have cover := exhaust nd3 triple (by simpa using cap);have ndR : R.Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  refine ⟨m,p,q,(List.perm_ext_iff_of_nodup ndR nd3).mpr (fun _ => ⟨fun h => cover h,fun h => triple h⟩),pq,mp,mq,?_⟩
  apply Nat.le_of_not_gt
  intro few
  let hits := nbrs G.adj (nbrs G.adj L t) m;change hits.length < 2 at few
  have one : ∃ s,∀ x∈L,G.adj t x → G.adj m x → x=s := by
    by_cases has : ∃ s,s∈hits
    · obtain ⟨s,hs⟩ := has
      exact ⟨s,fun _ hx tx mx => of_short (xs := hits) (by omega) (mem_select.mpr ⟨mem_select.mpr ⟨hx,tx⟩,mx⟩) hs⟩
    · exact ⟨t,fun x hx tx mx => False.elim (has ⟨x,mem_select.mpr ⟨mem_select.mpr ⟨hx,tx⟩,mx⟩⟩)⟩
  have left {x y : V} (hx : x∈L) (hy : y∈L) (xy : G.adj x y)
      (tx : ¬ G.adj t x) (ty : ¬ G.adj t y) (xm : x≠m) (ym : y≠m) : False := by
    have ix := cover (memR.mpr ⟨hx,tx,fun e => ty (e▸xy)⟩);have iy := cover (memR.mpr ⟨hy,ty,fun e => tx (e▸G.symm xy)⟩);simp only [List.mem_cons,List.not_mem_nil,or_false] at ix iy
    rcases ix.resolve_left xm with rfl | rfl <;> rcases iy.resolve_left ym with rfl | rfl
    · exact G.irr _ xy
    · exact tf ⟨mp,mq,xy⟩
    · exact tf ⟨mq,mp,xy⟩
    · exact G.irr _ xy
  obtain ⟨s,only⟩ := one;let side := fun x => G.adj t x∨x=m;apply blocked
  refine ⟨side,m,s,?_⟩
  intro x hx y hy xy same
  by_cases sx : side x
  · have sy := same.mp sx
    rcases sx with tx | rfl <;> rcases sy with ty | rfl
    · exact False.elim (independent tx ty xy)
    · exact .inr ⟨only x hx tx (G.symm xy),rfl⟩
    · exact .inl ⟨rfl,only y hy ty xy⟩
    · exact False.elim (G.irr _ xy)
  · have sy : ¬ side y := fun h => sx (same.mpr h)
    exact False.elim (left hx hy xy (fun h => sx (.inl h)) (fun h => sy (.inl h)) (fun h => sx (.inr h)) (fun h => sy (.inr h)))
private theorem almost_of_saturated {G : Graph V} {L : List V} (nd : L.Nodup) (size : L.length=7)
    (tf : G.TriangleFree)
    (diam : ∀ a∈L,∀ b∈L,a≠b → ¬ G.adj a b → ∃ w∈L,G.adj a w∧G.adj b w) :
    G.AlmostCut L := by
  apply Classical.byContradiction
  intro blocked
  have pick : ∃ t∈L,4 ≤ (nbrs G.adj L t).length ∨
      (3 ≤ (nbrs G.adj L t).length∧∀ z∈L,(nbrs G.adj L z).length ≤ 3) := by
    by_cases high : ∃ t∈L,4 ≤ (nbrs G.adj L t).length
    · obtain ⟨t,ht,deg⟩ := high
      exact ⟨t,ht,.inl deg⟩
    · obtain ⟨t,ht,deg⟩ := enough_degree nd size diam
      exact ⟨t,ht,.inr ⟨deg,fun z hz => Nat.le_of_not_gt (fun lt => high ⟨z,hz,lt⟩)⟩⟩
  obtain ⟨t,ht,deg⟩ := pick;have partition := (neighbors_remainder_partition (G := G) nd ht).length_eq;simp only [List.length_append,List.length_cons] at partition
  have small : (G.linkRemainder L t).length ≤ 3 := by rcases deg with h | ⟨h,_⟩ <;> omega
  obtain ⟨m,p,q,perm,pq,mp,mq,hits⟩ := path_of_no_almost_cut nd tf blocked small;have three : (G.linkRemainder L t).length=3 := perm.length_eq
  rcases deg with high | ⟨_,low⟩
  · omega
  have members : [m,p,q]⊆G.linkRemainder L t := perm.symm.subset;have hm := mem_linkRemainder.mp (members (by simp : m∈[m,p,q]));have hp := mem_linkRemainder.mp (members (by simp : p∈[m,p,q]))
  have hq := mem_linkRemainder.mp (members (by simp : q∈[m,p,q]));let H := nbrs G.adj (nbrs G.adj L t) m;have ndH : H.Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  have off {x} (hx : ¬ G.adj t x) : x∉H := fun h => hx (mem_select.mp (mem_select.mp h).1).2;have nd4 : (p :: q :: H).Nodup := by simp [pq,off hp.2.1,off hq.2.1,ndH]
  have sub : p :: q :: H⊆nbrs G.adj L m := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨hp.1,mp⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨hq.1,mq⟩
    exact mem_select.mpr ⟨(mem_select.mp (mem_select.mp hx).1).1,(mem_select.mp hx).2⟩
  have much := nd4.length_le_of_subset sub;simp only [List.length_cons] at much;have bound := low m hm.1;change 2 ≤ H.length at hits;omega
private theorem almost_cut_seven (G : Graph (Fin n)) {L : List (Fin n)} (nd : L.Nodup) (size : L.length=7)
    (tf : G.TriangleFree) (inside : ∀ {x y},G.adj x y → x∈L∧y∈L) : G.AlmostCut L := by
  let ok := fun F : Graph (Fin n) => G.Sub F∧F.TriangleFree∧∀ ⦃x y⦄,F.adj x y → x∈L∧y∈L;let cap := (pairs (List.finRange n) (List.finRange n)).length
  obtain ⟨F,hF,best⟩ := minimize ok (fun F => cap - F.edgeCount) (seed := G) ⟨fun ⦃_ _⦄ e => e,tf,fun ⦃_ _⦄ e => inside e⟩
  have diam (a : Fin n) (ha : a∈L) (b : Fin n) (hb : b∈L) (ne : a≠b) (miss : ¬ F.adj a b) :
      ∃ w∈L,F.adj a w∧F.adj b w := by
    apply Classical.byContradiction
    intro none
    have apart : ¬ ∃ w,F.adj a w∧F.adj b w := fun ⟨w,aw,bw⟩ => none ⟨w,(hF.2.2 aw).2,aw,bw⟩;let J := F.add a b ne
    have keep : ok J := by
      refine ⟨fun ⦃_ _⦄ h => .inl (hF.1 h),fun ⦃_ _ _⦄ tri => hF.2.1 (triangle_of_add ne apart tri),?_⟩
      intro x y h
      rcases h with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hF.2.2 old
      · exact ⟨ha,hb⟩
      · exact ⟨hb,ha⟩
    have more := edgeCount_lt (F := F) (G := J) (fun ⦃_ _⦄ e => .inl e) (.inr (.inl ⟨rfl,rfl⟩)) miss;have bound : J.edgeCount ≤ cap := List.length_filter_le ..;have opt := best J keep;omega
  obtain ⟨side,a,b,cut⟩ := almost_of_saturated nd size hF.2.1 diam;exact ⟨side,a,b,fun x hx y hy e same => cut x hx y hy (hF.1 e) same⟩
end
end Erdos151Global.Graph
end
section
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type}
private def incidences (G : Graph V) (A B : List V) :=
  total A (fun a => total B (fun b => flag (G.adj a b)))
private theorem incidences_comm (G : Graph V) (A B : List V) :
    incidences G A B=incidences G B A := by
  unfold incidences;rw [total_swap];apply total_eq
  intro b _
  apply total_eq
  intro a _
  rw [show (G.adj a b)=(G.adj b a) from propext ⟨G.symm,G.symm⟩]
private theorem degree_sum_partition (G : Graph V) {L A B : List V} (part : L.Perm (A++B)) :
    total L (fun x => (nbrs G.adj L x).length) =
      incidences G A A+2*incidences G A B+incidences G B B := by
  have split (X Y Z : List V) : incidences G X (Y++Z)=incidences G X Y+incidences G X Z := by
    rw [incidences_comm G X (Y++Z),incidences_comm G X Y,incidences_comm G X Z];exact total_append ..
  have permute (X : List V) : incidences G L X=incidences G (A++B) X := (part.map (fun a => total X (fun b => flag (G.adj a b)))).sum_nat
  calc
    _=incidences G L L := total_eq (fun x _ => (total_flag L (G.adj x)).symm)
    _=incidences G (A++B) L := permute L
    _=incidences G L (A++B) := incidences_comm G _ _
    _=incidences G (A++B) (A++B) := permute _
    _=incidences G A (A++B)+incidences G B (A++B) := total_append ..
    _=_ := by rw [split,split,incidences_comm G B A]; omega
private theorem no_internal_incidences {G : Graph V} {A : List V}
    (indep : G.Independent A) : incidences G A A=0 := by
  have row (a : V) (ha : a∈A) : total A (fun b => flag (G.adj a b))=0 := by
    have zero := total_eq (xs := A) (f := fun b => flag (G.adj a b)) (g := fun _ => 0)
      (fun b hb => by simp [flag,indep a ha b hb])
    simpa only [total_const,Nat.mul_zero] using zero
  exact (total_eq row).trans (by simp [total_const])
private theorem path_cross_count {G : Graph V} {A : List V} {t m p q : V}
    (tf : G.TriangleFree) (neighbors : ∀ a∈A,G.adj t a) (mp : G.adj m p) (mq : G.adj m q) :
    incidences G A [t,m,p,q]+(nbrs G.adj A m).length ≤ A.length*3 := by
  have row (a : V) (ha : a∈A) :
      total [t,m,p,q] (fun x => flag (G.adj a x))+flag (G.adj m a) ≤ 3 := by
    have at' := G.symm (neighbors a ha)
    by_cases ma : G.adj m a
    · have ap : ¬ G.adj a p := fun e => tf ⟨ma,mp,e⟩
      have aq : ¬ G.adj a q := fun e => tf ⟨ma,mq,e⟩;simp [flag,at',G.symm ma,ap,aq,ma]
    · have am : ¬ G.adj a m := fun e => ma (G.symm e)
      by_cases ap : G.adj a p <;> by_cases aq : G.adj a q <;> simp [flag,at',am,ap,aq,ma]
  have count := total_le (xs := A) row;rw [total_add,total_flag,total_const] at count;exact count
private theorem degree_sum_le_twenty_four {G : Graph V} {L : List V} (nd : L.Nodup)
    (eight : L.length=8) (tf : G.TriangleFree) (blocked : ¬ G.AlmostCut L) :
    total L (fun x => (nbrs G.adj L x).length) ≤ 24 := by
  by_cases high : ∃ t∈L,4 ≤ (nbrs G.adj L t).length
  case neg =>
    have bound := total_le (xs := L) (f := fun x => (nbrs G.adj L x).length) (g := fun _ => 3) (fun x hx => Nat.le_of_not_gt (fun large => high ⟨x,hx,large⟩));simpa only [total_const,eight] using bound
  case pos =>
    obtain ⟨t,ht,high⟩ := high;let A := nbrs G.adj L t;have partition := neighbors_remainder_partition (G := G) nd ht;have size := partition.length_eq;simp only [List.length_append,List.length_cons] at size
    obtain ⟨m,p,q,path,_,mp,mq,hits⟩ := path_of_no_almost_cut nd tf blocked
      (show (G.linkRemainder L t).length ≤ 3 by omega)
    have three : (G.linkRemainder L t).length=3 := path.length_eq;have four : A.length=4 := by change (nbrs G.adj L t).length=4; omega
    have part : L.Perm (A++[t,m,p,q]) := partition.trans (List.Perm.append_left A (path.cons t));have inR := path.symm.subset;have tm := (mem_linkRemainder.mp (inR (by simp : m∈[m,p,q]))).2.1
    have tp := (mem_linkRemainder.mp (inR (by simp : p∈[m,p,q]))).2.1;have tq := (mem_linkRemainder.mp (inR (by simp : q∈[m,p,q]))).2.1;have pq : ¬ G.adj p q := fun e => tf ⟨mp,mq,e⟩
    have reverse {x y : V} (no : ¬ G.adj x y) : ¬ G.adj y x := fun e => no (G.symm e)
    have internal : incidences G [t,m,p,q] [t,m,p,q]=4 := by
      simp [incidences,flag,G.irr,tm,tp,tq,reverse tm,reverse tp,reverse tq,mp,mq,G.symm mp,G.symm mq,pq,reverse pq]
    have indep : G.Independent A := fun x hx y hy xy =>
      tf ⟨(mem_select.mp hx).2,(mem_select.mp hy).2,xy⟩
    have cross := path_cross_count (A := A) tf (fun _ h => (mem_select.mp h).2) mp mq;change 2 ≤ (nbrs G.adj A m).length at hits;have sum := degree_sum_partition G part;rw [no_internal_incidences indep,internal] at sum
    omega
end
end Erdos151Global.Graph
end
section
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {n : Nat}
private def fromCover (G R B : Graph V) (tfR : R.TriangleFree) (tfB : B.TriangleFree)
    (edge : ∀ {x y},G.adj x y↔R.adj x y∨B.adj x y) : G.Coloring := by
  let B' : Graph V := { adj := fun x y => B.adj x y∧¬ R.adj x y
                        symm := fun h => ⟨B.symm h.1,fun r => h.2 (R.symm r)⟩
                        irr := fun x h => B.irr x h.1 }
  refine ⟨R,B',?_,fun r b => b.2 r,tfR,fun ⦃_ _ _⦄ tri => tfB ⟨tri.1.1,tri.2.1.1,tri.2.2.1⟩⟩
  intro x y
  refine edge.trans ⟨?_,fun h => h.elim Or.inl (fun b => .inr b.1)⟩
  intro h
  by_cases r : R.adj x y
  · exact .inl r
  · exact .inr ⟨h.resolve_left r,r⟩
private def attach (H G : Graph V) (v : V) (red : V → Prop) : Graph V where
  adj x y := H.adj x y∨(x=v∧G.adj v y∧red y)∨(y=v∧G.adj v x∧red x)
  symm := fun h => h.elim (fun e => .inl (H.symm e)) (fun e => .inr e.symm)
  irr x h := by
    rcases h with old | ⟨rfl,vx,_⟩ | ⟨rfl,vx,_⟩
    · exact H.irr x old
    · exact G.irr _ vx
    · exact G.irr _ vx
private theorem tf_attach {G H : Graph V} {v : V} {red : V → Prop} (tf : H.TriangleFree)
    (isolated : ∀ x,¬ H.adj v x)
    (ok : ∀ {x y},G.adj v x → G.adj v y → red x → red y → ¬ H.adj x y) :
    (attach H G v red).TriangleFree := by
  let F := attach H G v red
  have spoke {x} (h : F.adj v x) : G.adj v x∧red x := by
    rcases h with old | ⟨_,ok⟩ | ⟨_,vv,_⟩
    · exact False.elim (isolated _ old)
    · exact ok
    · exact False.elim (G.irr v vv)
  have old {x y} (xy : F.adj x y) (xv : x≠v) (yv : y≠v) : H.adj x y :=
    xy.resolve_right (fun h => h.elim (fun e => xv e.1) (fun e => yv e.1))
  have atV {x y} (vx : F.adj v x) (vy : F.adj v y) (xy : F.adj x y) : False :=
    ok (spoke vx).1 (spoke vy).1 (spoke vx).2 (spoke vy).2 (old xy (fun e => F.irr v (e▸vx)) (fun e => F.irr v (e▸vy)))
  intro a b c tri
  obtain ⟨ab,ac,bc⟩ := tri
  by_cases av : a=v
  · subst a; exact atV ab ac bc
  by_cases bv : b=v
  · subst b; exact atV (F.symm ab) bc ac
  by_cases cv : c=v
  · subst c; exact atV (F.symm ac) (F.symm bc) ab
  exact tf ⟨old ab av bv,old ac av cv,old bc bv cv⟩
private theorem extend_over_cut {G : Graph V} {v : V}
    (col : (G.prune v (fun _ => True)).Coloring) (side : V → Prop) (a b : V)
    (cut : ∀ {x y},G.adj v x → G.adj v y → G.adj x y →
      (side x↔side y) → SameEdge a b x y) : Nonempty G.Coloring := by
  classical
  let red := fun x => (side x↔side a)↔¬ col.red.adj a b
  have parity {x y} (eq : red x↔red y) : side x↔side y := by
    change (((side x↔side a)↔¬ col.red.adj a b)↔((side y↔side a)↔¬ col.red.adj a b)) at eq
    grind only
  have redOk {x y} (vx : G.adj v x) (vy : G.adj v y) (rx : red x) (ry : red y) (xy : col.red.adj x y) : False := by
    have eq := cut vx vy (col.edge.mpr (.inl xy)).1 (parity ⟨fun _ => ry,fun _ => rx⟩)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rx.mp Iff.rfl xy
    · exact ry.mp Iff.rfl (col.red.symm xy)
  have blueOk {x y} (vx : G.adj v x) (vy : G.adj v y) (bx : ¬ red x) (by' : ¬ red y) (xy : col.blue.adj x y) : False := by
    have eq := cut vx vy (col.edge.mpr (.inr xy)).1 (parity ⟨fun r => False.elim (bx r),fun r => False.elim (by' r)⟩)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bx ⟨fun _ r => col.disjoint r xy,fun _ => Iff.rfl⟩
    · exact by' ⟨fun _ r => col.disjoint r (col.blue.symm xy),fun _ => Iff.rfl⟩
  have oldIso {x} (edge : (G.prune v (fun _ => True)).adj v x) : False := edge.2.1 ⟨rfl,trivial⟩;let R := attach col.red G v red;let B := attach col.blue G v (fun x => ¬ red x)
  refine ⟨fromCover G R B (tf_attach col.redFree (fun _ h => oldIso (col.edge.mpr (.inl h))) redOk) (tf_attach col.blueFree (fun _ h => oldIso (col.edge.mpr (.inr h))) blueOk) ?_⟩
  intro x y
  constructor
  · intro xy
    by_cases xv : x=v
    · subst x
      by_cases h : red y
      · exact .inl (.inr (.inl ⟨rfl,xy,h⟩))
      · exact .inr (.inr (.inl ⟨rfl,xy,h⟩))
    by_cases yv : y=v
    · subst y
      by_cases h : red x
      · exact .inl (.inr (.inr ⟨rfl,G.symm xy,h⟩))
      · exact .inr (.inr (.inr ⟨rfl,G.symm xy,h⟩))
    have kept : (G.prune v (fun _ => True)).adj x y := ⟨xy,fun h => xv h.1,fun h => yv h.1⟩;exact (col.edge.mp kept).elim (fun r => .inl (.inl r)) (fun b => .inr (.inl b))
  · rintro ((old | ⟨rfl,e,_⟩ | ⟨rfl,e,_⟩) | (old | ⟨rfl,e,_⟩ | ⟨rfl,e,_⟩))
    · exact (col.edge.mpr (.inl old)).1
    · exact e
    · exact G.symm e
    · exact (col.edge.mpr (.inr old)).1
    · exact e
    · exact G.symm e
private def link (G : Graph V) (v : V) : Graph V where
  adj x y := G.adj v x∧G.adj v y∧G.adj x y
  symm := fun h => ⟨h.2.1,h.1,G.symm h.2.2⟩
  irr x h := G.irr x h.2.2
private theorem triangleFree_link {G : Graph V} (four : G.FourFree) (v : V) : (G.link v).TriangleFree :=
  fun ⦃_ _ _⦄ tri => four tri.1.1 tri.1.2.1 tri.2.1.2.1 tri.1.2.2 tri.2.1.2.2 tri.2.2.2.2
private theorem EdgeMinimal.no_almost_cut_link {G : Graph V} (minimal : G.EdgeMinimal) {v : V}
    (active : ∃ w,G.adj v w) {L : List V} (inL : ∀ {x},G.adj v x → x∈L) :
    ¬ (G.link v).AlmostCut L := by
  rintro ⟨side,a,b,cut⟩
  obtain ⟨w,vw⟩ := active;obtain ⟨col⟩ := minimal.2 (G.prune v (fun _ => True)) (fun ⦃_ _⦄ e => e.1) ⟨v,w,vw,fun e => e.2.1 ⟨rfl,trivial⟩⟩
  exact minimal.1 (extend_over_cut col side a b (fun vx vy xy same => cut _ (inL vx) _ (inL vy) ⟨vx,vy,xy⟩ same))
private theorem EdgeMinimal.degree_at_least_eight {G : Graph (Fin n)} (minimal : G.EdgeMinimal)
    (four : G.FourFree) (order : 7 ≤ n) {v : Fin n} (active : ∃ w,G.adj v w) :
    8 ≤ (nbrs G.adj (List.finRange n) v).length := by
  apply Nat.le_of_not_gt
  intro small
  let A := nbrs G.adj (List.finRange n) v;change A.length < 8 at small;let rest := select (List.finRange n) (fun x => ¬ G.adj v x);let L := A++rest.take (7 - A.length);have sizeA : A.length ≤ 7 := by omega
  have both := length_split (List.finRange n) (G.adj v);change A.length+rest.length=_ at both;rw [List.length_finRange] at both
  have size : L.length=7 := by
    simp only [L,List.length_append,List.length_take,Nat.min_eq_left (show 7-A.length ≤ rest.length by omega)]
    omega
  have ndA : A.Nodup := (List.nodup_finRange n).sublist List.filter_sublist;have ndRest : rest.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have nd : L.Nodup := List.nodup_append.mpr ⟨ndA,ndRest.sublist (List.take_sublist ..),by
    rintro x hx _ hy rfl
    exact (mem_select.mp (List.mem_of_mem_take hy)).2 (mem_select.mp hx).2⟩
  have inL {x} (vx : G.adj v x) : x∈L := List.mem_append_left _ (mem_select.mpr ⟨List.mem_finRange x,vx⟩)
  exact minimal.no_almost_cut_link active inL (almost_cut_seven (G.link v) nd size (triangleFree_link four v) (fun h => ⟨inL h.1,inL h.2.1⟩))
end
end Erdos151Global.Graph
end
section
namespace Erdos151Global.Graph
open Erdos151Threshold14 Erdos151PivotLoss Erdos151MarkerExchange Erdos151Order74
open Erdos151GraphRows (Bare)
noncomputable section
variable {n : Nat} {F C : Graph (Fin n)}
private def neighbors (G : Graph (Fin n)) (v : Fin n) := nbrs G.adj (List.finRange n) v
private def extras (F C : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => F.adj v x∧¬ C.adj v x)
private def exterior (F : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => x≠v∧¬ F.adj v x)
private def anchors (F C : Graph (Fin n)) (v : Fin n) := C.neighbors v++F.extras C v
private def world (F C : Graph (Fin n)) (v : Fin n) := v :: (F.anchors C v++F.exterior v)
@[simp] private theorem mem_neighbors {G : Graph (Fin n)} {v x : Fin n} :
    x∈G.neighbors v↔G.adj v x := by simp [neighbors,nbrs,List.mem_finRange]
@[simp] private theorem mem_extras {v x : Fin n} :
    x∈F.extras C v↔F.adj v x∧¬ C.adj v x := by simp [extras,List.mem_finRange]
@[simp] private theorem mem_exterior {v x : Fin n} :
    x∈F.exterior v↔x≠v∧¬ F.adj v x := by simp [exterior,List.mem_finRange]
private theorem mem_anchors (sub : C.Sub F) {v x : Fin n} : x∈F.anchors C v↔F.adj v x := by
  simp only [anchors,List.mem_append,mem_neighbors,mem_extras]
  exact ⟨fun h => h.elim (fun e => sub e) And.left,fun e => by
    by_cases c : C.adj v x
    · exact .inl c
    · exact .inr ⟨e,c⟩⟩
private theorem world_covers (sub : C.Sub F) (v x : Fin n) : x∈F.world C v := by
  by_cases eq : x=v
  · simp [world,eq]
  by_cases adj : F.adj v x
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((mem_anchors sub).mpr adj))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_exterior.mpr ⟨eq,adj⟩))
private theorem world_nodup (sub : C.Sub F) (v : Fin n) : (F.world C v).Nodup := by
  have core : (C.neighbors v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist;have extra : (F.extras C v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have out : (F.exterior v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have split : (F.anchors C v).Nodup := List.nodup_append.mpr ⟨core,extra,by
    rintro x hx _ hy rfl
    exact (mem_extras.mp hy).2 (mem_neighbors.mp hx)⟩
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_append.mpr ⟨split,out,?_⟩⟩
  · intro hv
    rcases List.mem_append.mp hv with h | h
    · exact F.irr v ((mem_anchors sub).mp h)
    · exact (mem_exterior.mp h).1 rfl
  · rintro x hx _ hy rfl
    exact (mem_exterior.mp hy).2 ((mem_anchors sub).mp hx)
private theorem world_order (sub : C.Sub F) (v : Fin n) : (F.world C v).length=n := by
  have upper := (world_nodup sub v).length_le_of_subset (fun x _ => List.mem_finRange x);have lower := (List.nodup_finRange n).length_le_of_subset (fun x _ => world_covers sub v x)
  simp only [List.length_finRange] at upper lower;omega
private def linkEdges (C : Graph (Fin n)) (v : Fin n) :=
  total (C.neighbors v) (fun a => (select (C.neighbors v) (fun b => a < b∧C.adj a b)).length)
private theorem link_double_count (C : Graph (Fin n)) (v : Fin n) :
    2*C.linkEdges v=total (C.neighbors v) (fun a => (nbrs C.adj (C.neighbors v) a).length) := by
  let ns := C.neighbors v;let up := fun (a b : Fin n) => flag (a < b∧C.adj a b)
  have split (a b : Fin n) : flag (C.adj a b)=up a b+up b a := by
    by_cases e : C.adj a b
    · have ne : a≠b := fun eq => C.irr b (eq▸e)
      by_cases lt : a < b
      · simp [up,flag,e,lt,show ¬ b < a by omega]
      · simp [up,flag,e,C.symm e,lt,show b < a by omega]
    · have back : ¬ C.adj b a := fun h => e (C.symm h)
      simp [up,flag,e,back]
  have row (a : Fin n) : (nbrs C.adj ns a).length=total ns (up a)+total ns (fun b => up b a) := by
    rw [← total_add];exact (total_flag ns (C.adj a)).symm.trans (total_eq (fun b _ => split a b))
  have count := total_eq (xs := ns) (fun a _ => row a);rw [total_add,total_swap ns ns (fun a b => up b a)] at count
  have oriented : C.linkEdges v=total ns (fun a => total ns (up a)) := total_eq (fun a _ => (total_flag ns (fun b => a < b∧C.adj a b)).symm);change 2*C.linkEdges v=total ns (fun a => (nbrs C.adj ns a).length)
  rw [oriented,Nat.two_mul];exact count.symm
private theorem EdgeMinimal.link_edges_le_twelve (minimal : C.EdgeMinimal) (four : C.FourFree)
    {v : Fin n} (eight : (C.neighbors v).length=8) : C.linkEdges v ≤ 12 := by
  let L := C.neighbors v;have nd : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist;obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (C.neighbors v).length by omega)
  have blocked : ¬ (C.link v).AlmostCut L := minimal.no_almost_cut_link ⟨w,mem_neighbors.mp hw⟩ (fun e => mem_neighbors.mpr e);have bound := degree_sum_le_twenty_four nd eight (triangleFree_link four v) blocked
  have same (a : Fin n) (ha : a∈L) : nbrs (C.link v).adj L a=nbrs C.adj L a := by
    apply List.filter_congr
    intro b hb
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq];exact ⟨fun e => e.2.2,fun e => ⟨mem_neighbors.mp ha,mem_neighbors.mp hb,e⟩⟩
  have degrees := total_eq (xs := L) (fun a ha => congrArg List.length (same a ha));have twice := link_double_count C v;change 2*C.linkEdges v=total L (fun a => (nbrs C.adj L a).length) at twice
  change total L (fun a => (nbrs (C.link v).adj L a).length) ≤ 24 at bound;omega
private def centerData (F C : Graph (Fin n)) (v : Fin n) : Center :=
  ⟨(C.neighbors v).length,(F.anchors C v).length,C.linkEdges v⟩
private theorem link_le_host_core (sub : C.Sub F) (v : Fin n) :
    2*C.linkEdges v ≤ total (C.neighbors v) (fun a => (nbrs F.adj (F.anchors C v) a).length) := by
  rw [link_double_count]
  have row (a : Fin n) : (nbrs C.adj (C.neighbors v) a).length ≤ (nbrs F.adj (F.anchors C v) a).length := by
    have nd : (C.neighbors v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist;apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro b hb
    obtain ⟨inCore,ab⟩ := mem_select.mp hb;exact mem_select.mpr ⟨List.mem_append_left _ inCore,sub ab⟩
  exact total_le (xs := C.neighbors v) (fun a _ => row a)
private theorem link_le_host (sub : C.Sub F) (v : Fin n) :
    2*C.linkEdges v ≤ total (F.anchors C v) (fun a => (nbrs F.adj (F.anchors C v) a).length) := by
  have rows := link_le_host_core sub v;change _ ≤ total (C.neighbors v++F.extras C v) _;rw [total_append];omega
private theorem core_edges_nonbare (sub : C.Sub F) (minimal : C.EdgeMinimal) {a b : Fin n} (ab : C.adj a b) :
    ¬ Bare F.adj a b := by
  obtain ⟨z,_,_,⟨az,bz⟩,_⟩ := minimal.two_triangles ab;exact fun bare => bare.2 ⟨z,sub az,sub bz⟩
private def CoreMinEight (C : Graph (Fin n)) :=
  ∀ v,(∃ w,C.adj v w) → 8 ≤ (C.neighbors v).length
private theorem sub_four (sub : C.Sub F) (four : F.FourFree) : C.FourFree := by
  intro a b c d ab ac ad bc bd cd
  exact four (sub ab) (sub ac) (sub ad) (sub bc) (sub bd) (sub cd)
private theorem local_nonbare (sub : C.Sub F) (minimal : C.EdgeMinimal) (v s : Fin n) :
    (C.neighbors s).length ≤ nonbareDegree F.adj (F.world C v) s := by
  have nd : (C.neighbors s).Nodup := (List.nodup_finRange n).sublist List.filter_sublist;apply nd.length_le_of_subset
  intro x hx
  have e := mem_neighbors.mp hx;exact mem_select.mpr ⟨world_covers sub v x,sub e,core_edges_nonbare sub minimal e⟩
private theorem local_kinds (sub : C.Sub F) (kinds : F.HostKinds) (v x : Fin n) :
    Pure F.adj x∨5 ≤ nonbareDegree F.adj (F.world C v) x := by
  rcases kinds x with pure | five
  · exact .inl pure
  · apply Or.inr
    apply Nat.le_trans five
    have nd : (F.TriangleNeighbors x).Nodup := (List.nodup_finRange n).sublist List.filter_sublist;exact nd.length_le_of_subset (fun z hz => mem_select.mpr ⟨world_covers sub v z,(mem_select.mp hz).2⟩)
private theorem safe_of_exceptional_core_center14 (four : F.FourFree) (sub : C.Sub F)
    (minimal : C.EdgeMinimal) (radius : F.DiameterTwo) (kinds : F.HostKinds)
    (v : Fin n) (exceptional : Exceptional74 n (F.centerData C v)) : F.HasSafe 14 := by
  have order : 7 ≤ n := by
    have := exceptional.1; omega
  apply free_fourteen_of_exceptional_center74 F.adj F.symm F.irr (fun h => four h) v (C.neighbors v) (F.extras C v) (F.exterior v) (world_nodup sub v) (world_covers sub v) (world_order sub v)
    (C.linkEdges v) exceptional (link_le_host_core sub v)
    (fun _ hs => F.symm ((mem_anchors sub).mp hs))
    (fun _ hx => (mem_exterior.mp hx).2)
    (fun x hx => by
      have out := mem_exterior.mp hx;obtain ⟨s,vs,xs⟩ := radius v x (Ne.symm out.1) out.2;exact ⟨s,(mem_anchors sub).mpr vs,xs⟩)
  · intro s hs
    exact Nat.le_trans (minimal.degree_at_least_eight (sub_four sub four) order ⟨v,C.symm (mem_neighbors.mp hs)⟩) (local_nonbare sub minimal v s)
  · exact fun _ hs => core_edges_nonbare sub minimal (C.symm (mem_neighbors.mp hs))
  · exact fun p _ => local_kinds sub kinds v p
private structure ReducedCore14 (F C : Graph (Fin n)) : Prop where
  four : F.FourFree
  bad : ¬ F.HasSafe 14
  radius : F.DiameterTwo
  kinds : F.HostKinds
  sub : C.Sub F
  minimal : C.EdgeMinimal
private theorem exists_reduced_core14 (threshold : RamseyThreshold n 14)
    (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe 14) :
    ∃ F C : Graph (Fin n),ReducedCore14 F C := by
  obtain ⟨F,h4,hbad,radius,kinds⟩ := exists_selected_host G four bad;obtain ⟨C,sub,minimal⟩ := exists_minimal_core F (ramsey_of_counterexample F threshold hbad);exact ⟨F,C,h4,hbad,radius,kinds,sub,minimal⟩
private theorem ReducedCore14.min_eight (h : ReducedCore14 F C) (order : 7 ≤ n) : C.CoreMinEight :=
  fun _ hv => h.minimal.degree_at_least_eight (sub_four h.sub h.four) order hv
private theorem ReducedCore14.eight_link (h : ReducedCore14 F C) {v : Fin n}
    (eight : (C.neighbors v).length=8) : C.linkEdges v ≤ 12 :=
  h.minimal.link_edges_le_twelve (sub_four h.sub h.four) eight
private theorem ReducedCore14.nonexceptional (h : ReducedCore14 F C) (v : Fin n) :
    ¬ Exceptional74 n (F.centerData C v) :=
  fun e => h.bad (safe_of_exceptional_core_center14 h.four h.sub h.minimal h.radius h.kinds v e)
private theorem ReducedCore14.degree_bound (h : ReducedCore14 F C) (v : Fin n) :
    (F.anchors C v).length ≤ 13 := by
  have G := neighborhood_under_no_fourteen (E := F.adj) F.symm F.irr (fun e => h.four e) (world_nodup h.sub v) (fun _ hx => F.symm ((mem_anchors h.sub).mp hx)) h.bad;exact G.cap _ G.distinct G.safe
private def activeVertices (C : Graph (Fin n)) :=
  select (List.finRange n) (fun v => ∃ w,C.adj v w)
private def centers (F C : Graph (Fin n)) := (C.activeVertices).map (F.centerData C)
private structure CoreBounds14 (F C : Graph (Fin n)) : Prop where
  rank : total C.activeVertices (fun v => 3*(C.neighbors v).length) ≤ total C.activeVertices (fun v => 2*C.linkEdges v)
  notRegular : ∃ v∈C.activeVertices,(C.neighbors v).length≠8
  pivot : ∀ v∈C.activeVertices,9 ≤ (F.anchors C v).length → 2*C.linkEdges v+7*(C.neighbors v).length+4*(n - 1 - (F.anchors C v).length) ≤ 24*(F.anchors C v).length+allowance14 (F.anchors C v).length
private theorem safe_fourteen_of_core_bounds (order : n=74) (threshold : RamseyThreshold n 14)
    (counts : ∀ F C : Graph (Fin n),ReducedCore14 F C → CoreBounds14 F C)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 14 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨F,C,h⟩ := exists_reduced_core14 threshold G four bad;have H := counts F C h;apply centerContradiction (F.centers C)
  · simpa only [centers,List.map_map,Function.comp_def,centerData,total] using H.rank
  · obtain ⟨v,hv,other⟩ := H.notRegular
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,other⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp;apply centerBound14 _ order (h.min_eight (by omega) v (mem_select.mp hv).2) _ (h.degree_bound v) (fun eight => h.eight_link eight) (H.pivot v hv) (h.nonexceptional v)
    simp [centerData,anchors]
end
end Erdos151Global.Graph
end
section
namespace Erdos151Incidence
private def dot {V : Type} (xs : List V) (a w : V → Int) : Int :=
  (xs.map (fun x => a x*w x)).sum
private theorem dot_elim {V : Type} (xs : List V) (a b w : V → Int) (p q : Int) :
    dot xs (fun x => p*b x - q*a x) w=p*dot xs b w - q*dot xs a w := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    change (p*b x - q*a x)*w x+dot xs (fun z => p*b z - q*a z) w=p*(b x*w x+dot xs b w) - q*(a x*w x+dot xs a w);rw [ih]
    grind only
private theorem dot_scaled {V : Type} (xs : List V) (a b w : V → Int) (p : Int)
    (h : ∀ x∈xs,b x=p*w x) : dot xs a b=p*dot xs a w := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    change a x*b x+dot xs a b=p*(a x*w x+dot xs a w);rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]
    grind only
private theorem sum_perm {l m : List Int} (p : l.Perm m) : l.sum=m.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ a b => exact a.trans b
private theorem kernel_of_fewer {V : Type} (xs : List V) (nd : xs.Nodup) (rows : List (V → Int))
    (short : rows.length < xs.length) :
    ∃ w : V → Int,(∃ x∈xs,w x≠0)∧∀ a∈rows,dot xs a w=0 := by
  classical
  generalize lenEq : rows.length=k
  induction k generalizing xs rows with
  | zero =>
    have empty := List.length_eq_zero_iff.mp lenEq;subst rows;obtain ⟨x,mem⟩ := List.length_pos_iff_exists_mem.mp short;exact ⟨fun _ => 1,⟨x,mem,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨a,rows,rfl⟩ := List.exists_cons_of_ne_nil (show rows≠[] by rintro rfl; simp at lenEq)
    have sizeRows : rows.length=k := by simpa using lenEq
    by_cases pivot : ∃ x∈xs,a x≠0
    · obtain ⟨x,mem,nonzero⟩ := pivot
      let rest := xs.erase x;have perm : xs.Perm (x :: rest) := List.perm_cons_erase mem;have clean := List.nodup_cons.mp (perm.nodup_iff.mp nd);let eliminate := fun (b : V → Int) y => a x*b y - b x*a y
      have size := perm.length_eq;simp only [List.length_cons] at size short;obtain ⟨w,⟨y,hy,wy⟩,zero⟩ := ih rest clean.2 (rows.map eliminate) (by simp; omega) (by simpa using sizeRows)
      let w' := fun z => if z=x then -(dot rest a w) else a x*w z
      have outside : ∀ z∈rest,w' z=a x*w z := fun z hz => by
        have ne : z≠x := fun eq => clean.1 (eq▸hz);simp [w',ne]
      refine ⟨w',⟨y,perm.symm.subset (by simp [hy]),?_⟩,?_⟩
      · rw [outside y hy]
        exact Int.mul_ne_zero nonzero wy
      · intro b hb
        have order := sum_perm (perm.map (fun z => b z*w' z));change dot xs b w'=b x*w' x+dot rest b w' at order;rw [order,dot_scaled rest b w' w (a x) outside,show w' x=-(dot rest a w) by simp [w']]
        rcases List.mem_cons.mp hb with rfl | tail
        · grind only
        · have h := zero (eliminate b) (List.mem_map.mpr ⟨b,tail,rfl⟩)
          change dot rest (fun z => a x*b z - b x*a z) w=0 at h;rw [dot_elim] at h
          grind only
    · obtain ⟨w,pos,zero⟩ := ih xs nd rows (by simp at short; omega) sizeRows
      refine ⟨w,pos,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | tail
      · have allZero : ∀ x∈xs,b x*w x=0 := fun x hx => by
          rw [show b x=0 from Classical.byContradiction (fun n => pivot ⟨x,hx,n⟩),Int.zero_mul]
        unfold dot;rw [List.map_congr_left (g := fun _ => (0 : Int)) allZero];simp [List.map_const']
      · exact zero b tail
end Erdos151Incidence
end
section
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange Erdos151Incidence
noncomputable section
variable {n : Nat} {C : Graph (Fin n)}
private abbrev EdgeKey (n : Nat) := Fin n × Fin n
private abbrev TriKey (n : Nat) := Fin n × Fin n × Fin n
private def key (a b : Fin n) : EdgeKey n := if a < b then (a,b) else (b,a)
private theorem key_comm (a b : Fin n) : key a b=key b a := by
  by_cases eq : a=b
  · subst b; rfl
  · by_cases lt : a < b <;> simp [key,lt,show (b < a)=(¬ a < b) by apply propext; omega]
private theorem key_lt {a b : Fin n} (h : a < b) : key a b=(a,b) := by
  simp [key,h]
private def edgeKeys (C : Graph (Fin n)) :=
  select (pairs (List.finRange n) (List.finRange n)) (fun e => e.1 < e.2∧C.adj e.1 e.2)
private def triKeys (C : Graph (Fin n)) :=
  let vs := List.finRange n
  select (pairs vs (pairs vs vs)) (fun t => t.1 < t.2.1∧t.2.1 < t.2.2∧C.Triangle t.1 t.2.1 t.2.2)
@[simp] private theorem edgeKeys_mem {a b : Fin n} : (a,b)∈C.edgeKeys↔a < b∧C.adj a b :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨mem_pairs (List.mem_finRange a) (List.mem_finRange b),h⟩⟩
@[simp] private theorem triKeys_mem {a b c : Fin n} : (a,b,c)∈C.triKeys↔a < b∧b < c∧C.Triangle a b c :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨mem_pairs (List.mem_finRange a) (mem_pairs (List.mem_finRange b) (List.mem_finRange c)),h⟩⟩
private theorem pairs_nodup {V W : Type} {xs : List V} {ys : List W} (a : xs.Nodup) (b : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have clean := List.nodup_cons.mp a;apply List.nodup_append.mpr
    refine ⟨?_,ih clean.2,?_⟩
    · refine List.Nodup.map (f := fun y => (x,y)) ?_ b
      intro a c eq
      exact (Prod.mk.inj eq).2
    · rintro _ ha _ hb rfl
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha;obtain ⟨z,hz,other⟩ := List.mem_flatMap.mp hb;obtain ⟨_,_,eq⟩ := List.mem_map.mp other;exact clean.1 ((Prod.mk.inj eq).1▸hz)
private theorem edgeKeys_nodup (C : Graph (Fin n)) : C.edgeKeys.Nodup :=
  (pairs_nodup (List.nodup_finRange n) (List.nodup_finRange n)).sublist List.filter_sublist
private theorem total_pairs {V W : Type} (xs : List V) (ys : List W) (f : V × W → Nat) :
    total (pairs xs ys) f=total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (ys.map (fun y => (x,y))++pairs xs ys) f=total ys (fun y => f (x,y))+total xs (fun z => total ys (fun y => f (z,y)));rw [total_append,ih];simp [total,List.map_map,Function.comp_def]
private theorem select_weight {V : Type} (xs : List V) (P : V → Prop) (f : V → Nat) :
    total (select xs P) f=total xs (fun x => @ite Nat (P x) (Classical.propDecidable _) (f x) 0) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : P x <;> simp [select,hx] at*<;> omega
private def pairSum (f : Fin n → Fin n → Nat) := total (List.finRange n) fun a => total (List.finRange n) (f a)
private def tripleSum (f : Fin n → Fin n → Fin n → Nat) := total (List.finRange n) fun a => pairSum (f a)
private theorem pair_symm (f : Fin n → Fin n → Nat) : pairSum (fun a b => f b a)=pairSum f := total_swap ..
private theorem triple_12 (f : Fin n → Fin n → Fin n → Nat) : tripleSum (fun a b c => f b a c)=tripleSum f :=
  total_swap _ _ (fun a b => total (List.finRange n) (f b a))
private theorem triple_23 (f : Fin n → Fin n → Fin n → Nat) : tripleSum (fun a b c => f a c b)=tripleSum f :=
  total_eq (fun a _ => pair_symm (f a))
private theorem pair_add (f g : Fin n → Fin n → Nat) :
    pairSum (fun a b => f a b+g a b)=pairSum f+pairSum g := by
  unfold pairSum; simp only [total_add]
private theorem triple_add (f g : Fin n → Fin n → Fin n → Nat) :
    tripleSum (fun a b c => f a b c+g a b c)=tripleSum f+tripleSum g := by
  unfold tripleSum; simp only [pair_add,total_add]
private theorem count_degrees (C : Graph (Fin n)) :
    total C.activeVertices (fun v => (C.neighbors v).length)=2*C.edgeKeys.length := by
  let vs := List.finRange n;let f := fun (a b : Fin n) => flag (a < b∧C.adj a b);have count : C.edgeKeys.length=pairSum f := (total_flag ..).symm.trans (total_pairs vs vs _)
  have h (a b : Fin n) : flag (C.adj a b)=f a b+f b a := by
    by_cases ab : C.adj a b
    · have ne : a≠b := fun e => C.irr b (e▸ab)
      by_cases lt : a < b <;> simp [f,flag,ab,C.symm ab,lt,show (b < a)=(¬ a < b) by apply propext; omega]
    · have ba : ¬ C.adj b a := fun e => ab (C.symm e)
      simp [f,flag,ab,ba]
  have active := total_select vs (fun a => ∃ w,C.adj a w) (fun a => (C.neighbors a).length) (fun a _ no => List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr (fun b hb => no ⟨b,mem_neighbors.mp hb⟩)))
  change total vs _=total C.activeVertices _ at active;rw [←active,count,Nat.two_mul]
  calc
    _=pairSum (fun a b => f a b+f b a) := total_eq (fun a _ =>
      (total_flag vs (C.adj a)).symm.trans (total_eq (fun b _ => h a b)))
    _=_ := by rw [pair_add,pair_symm]
private theorem count_links (C : Graph (Fin n)) :
    total C.activeVertices C.linkEdges=3*C.triKeys.length := by
  classical
  let vs := List.finRange n;let f := fun (a b c : Fin n) => flag (a < b∧b < c∧C.Triangle a b c)
  have cnt : C.triKeys.length=tripleSum f := by
    rw [triKeys,←total_flag,total_pairs];exact total_eq (fun a _ => total_pairs vs vs _)
  have row (v : Fin n) : C.linkEdges v=pairSum (fun a b => flag (a < b∧C.Triangle v a b)) := by
    unfold linkEdges neighbors nbrs pairSum;rw [select_weight];apply total_eq
    intro a _
    rw [←total_flag,select_weight]
    by_cases va : C.adj v a
    · simp only [va,ite_true]
      apply total_eq; intro b _
      by_cases vb : C.adj v b <;> simp [flag,Triangle,va,vb,and_comm]
    · simp [va,flag,Triangle,total_const]
  have split (v a b : Fin n) : flag (a < b∧C.Triangle v a b)=f v a b+f a v b+f a b v := by
    by_cases tri : C.Triangle v a b
    · obtain ⟨va,vb,ab⟩ := tri
      have ne₁ : v≠a := fun e => C.irr a (e▸va);have ne₂ : v≠b := fun e => C.irr b (e▸vb);simp only [f,Triangle,va,vb,ab,C.symm va,C.symm vb,and_true,flag]
      split <;> split <;> split <;> split <;> omega
    · have t₁ : ¬ C.Triangle a v b := fun t => tri ⟨C.symm t.1,t.2.2,t.2.1⟩
      have t₂ : ¬ C.Triangle a b v := fun t => tri ⟨C.symm t.2.1,C.symm t.2.2,t.1⟩;simp [f,flag,tri,t₁,t₂]
  have active := total_select vs (fun a => ∃ w,C.adj a w) C.linkEdges (fun a _ no => by
    have empty : C.neighbors a=[] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb => no ⟨b,mem_neighbors.mp hb⟩);simp [linkEdges,empty])
  change total vs _=total C.activeVertices _ at active;rw [←active,cnt]
  calc
    _=tripleSum (fun v a b => f v a b+f a v b+f a b v) :=
      total_eq (fun v _ => (row v).trans (total_eq (fun a _ => total_eq (fun b _ => split v a b))))
    _=_ := by
      rw [triple_add,triple_add,triple_12 f,triple_12 (fun a b c => f a c b),triple_23 f];omega
private theorem coloring_of_bits {V : Type} (G : Graph V) (color : V → V → Bool)
    (flip : ∀ a b,color a b=color b a)
    (mixed : ∀ {a b c},G.Triangle a b c → color a b=color a c → color a b≠color b c) :
    Nonempty G.Coloring := by
  let part (q : Bool) : Graph V := {
    adj := fun a b => G.adj a b∧color a b=q
    symm := fun {a b} h => ⟨G.symm h.1,(flip b a).trans h.2⟩
    irr := fun a h => G.irr a h.1 }
  have tf (q : Bool) : (part q).TriangleFree := fun ⦃_ _ _⦄ ⟨h,k,l⟩ =>
    mixed ⟨h.1,k.1,l.1⟩ (h.2.trans k.2.symm) (h.2.trans l.2.symm)
  refine ⟨part true,part false,?_,fun r b => Bool.noConfusion (r.2.symm.trans b.2),tf _,tf _⟩
  intro x y
  exact ⟨fun e => by cases h : color x y <;> simp [part,e,h],fun h => h.elim And.left And.left⟩
private theorem EdgeMinimal.zero_weights (minimal : C.EdgeMinimal) (w : EdgeKey n → Int)
    (zero : ∀ {a b c},C.Triangle a b c → w (key a b)+w (key a c)+w (key b c)=0)
    {a b : Fin n} (ab : C.adj a b) : w (key a b)=0 := by
  classical
  apply Classical.byContradiction
  intro nonzero
  let val := fun a b => w (key a b);have flip (x y : Fin n) : val x y=val y x := congrArg w (key_comm x y)
  let F : Graph (Fin n) := {
    adj := fun x y => C.adj x y∧val x y=0
    symm := fun {x y} h => ⟨C.symm h.1,(flip y x).trans h.2⟩
    irr := fun x h => C.irr x h.1 }
  obtain ⟨col⟩ := minimal.2 F (fun ⦃_ _⦄ h => h.1) ⟨a,b,ab,fun h => nonzero h.2⟩;let color := fun x y => decide (0 < val x y∨(val x y=0∧col.red.adj x y));apply minimal.1 (coloring_of_bits C color ?_ ?_)
  · intro x y
    simp only [color,flip x y,show col.red.adj x y=col.red.adj y x from propext ⟨col.red.symm,col.red.symm⟩]
  · intro x y z tri eq₁ eq₂
    have sum := zero tri;change val x y+val x z+val y z=0 at sum
    by_cases red : color x y=true
    · have get {i j} (h : color i j=true) : 0 < val i j∨(val i j=0∧col.red.adj i j) := of_decide_eq_true h
      have p := get red;have q := get (eq₁▸red);have r := get (eq₂▸red);exact col.redFree ⟨(p.resolve_left (by omega)).2,(q.resolve_left (by omega)).2,(r.resolve_left (by omega)).2⟩
    · have get {i j} (h : color i j≠true) : val i j ≤ 0∧(val i j=0 → ¬ col.red.adj i j) := by
        have no : ¬ (0 < val i j∨(val i j=0∧col.red.adj i j)) := fun yes => h (decide_eq_true yes);exact ⟨by omega,fun eq e => no (.inr ⟨eq,e⟩)⟩
      have p := get red;have q := get (eq₁▸red);have r := get (eq₂▸red)
      have blue {i j} (e : C.adj i j) (eq : val i j=0) (nr : val i j=0 → ¬ col.red.adj i j) :=
        (col.edge.mp (show F.adj i j from ⟨e,eq⟩)).resolve_left (nr eq)
      exact col.blueFree ⟨blue tri.1 (by omega) p.2,blue tri.2.1 (by omega) q.2,blue tri.2.2 (by omega) r.2⟩
private def indicator {V : Type} [DecidableEq V] (x y : V) : Int := if y=x then 1 else 0
private theorem dot_unit {V : Type} [DecidableEq V] (xs : List V) (nd : xs.Nodup) (x : V) (w : V → Int) :
    dot xs (indicator x) w=if x∈xs then w x else 0 := by
  induction xs with
  | nil => simp [dot]
  | cons y ys ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd;change indicator x y*w y+dot ys (indicator x) w=_;rw [ih tail]
    by_cases eq : y=x
    · subst y; simp [indicator,outside]
    · by_cases mem : x∈ys <;> simp [indicator,eq,Ne.symm eq,mem]
private def incidence (t : TriKey n) (e : EdgeKey n) : Int :=
  indicator (t.1,t.2.1) e+indicator (t.1,t.2.2) e+indicator (t.2.1,t.2.2) e
private theorem dot_add {V : Type} (xs : List V) (a b w : V → Int) :
    dot xs (fun x => a x+b x) w=dot xs a w+dot xs b w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (a x+b x)*w x+dot xs (fun y => a y+b y) w=(a x*w x+dot xs a w)+(b x*w x+dot xs b w);rw [ih]; grind only
private theorem triangle_row {a b c : Fin n} (h : (a,b,c)∈C.triKeys) (w : EdgeKey n → Int) :
    dot C.edgeKeys (incidence (a,b,c)) w=w (key a b)+w (key a c)+w (key b c) := by
  obtain ⟨lt,gt,ab,ac,bc⟩ := triKeys_mem.mp h;have outer : a < c := by omega
  change dot C.edgeKeys (fun e => indicator (a,b) e+indicator (a,c) e+indicator (b,c) e) w=_;rw [dot_add,dot_add];simp [dot_unit _ (edgeKeys_nodup C),lt,gt,outer,ab,ac,bc,key_lt]
private theorem EdgeMinimal.trivial_kernel (minimal : C.EdgeMinimal) (w : EdgeKey n → Int)
    (zero : ∀ t∈C.triKeys,dot C.edgeKeys (incidence t) w=0) :
    ∀ e∈C.edgeKeys,w e=0 := by
  have inc (a b c : Fin n) (ab : a < b) (bc : b < c) (t : C.Triangle a b c) := (triangle_row (triKeys_mem.mpr ⟨ab,bc,t⟩) w).symm.trans (zero _ (triKeys_mem.mpr ⟨ab,bc,t⟩))
  have full {a b c : Fin n} (t : C.Triangle a b c) : w (key a b)+w (key a c)+w (key b c)=0 := by
    obtain ⟨ab,ac,bc⟩ := t;have ne {i j} (h : C.adj i j) : i≠j := fun e => C.irr j (e▸h);have := ne ab; have := ne ac; have := ne bc
    have perm : (a < b∧b < c)∨(a < c∧c < b)∨(b < a∧a < c)∨(b < c∧c < a)
       ∨(c < a∧a < b)∨(c < b∧b < a) := by omega
    have kab := key_comm a b; have kac := key_comm a c; have kbc := key_comm b c
    rcases perm with h|h|h|h|h|h
    · exact inc _ _ _ h.1 h.2 ⟨ab,ac,bc⟩
    · have := inc _ _ _ h.1 h.2 ⟨ac,ab,C.symm bc⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm ab,bc,ac⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨bc,C.symm ab,C.symm ac⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm ac,C.symm bc,ab⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm bc,C.symm ac,C.symm ab⟩; grind only
  rintro ⟨a,b⟩ mem
  obtain ⟨lt,ab⟩ := edgeKeys_mem.mp mem;simpa [key_lt lt] using minimal.zero_weights w full ab
private theorem EdgeMinimal.edges_le_triangles (minimal : C.EdgeMinimal) : C.edgeKeys.length ≤ C.triKeys.length := by
  apply Nat.le_of_not_gt
  intro fewer
  obtain ⟨w,⟨e,mem,ne⟩,zero⟩ := kernel_of_fewer C.edgeKeys (edgeKeys_nodup C) (C.triKeys.map incidence) (by simpa using fewer);exact ne (minimal.trivial_kernel w (fun t ht => zero _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) e mem)
private theorem EdgeMinimal.incidence_inequality (minimal : C.EdgeMinimal) :
    total C.activeVertices (fun v => 3*(C.neighbors v).length) ≤ total C.activeVertices (fun v => 2*C.linkEdges v) := by
  rw [total_scale,total_scale,count_degrees,count_links];have := minimal.edges_le_triangles;omega
end
end Erdos151Global.Graph
end
section
namespace Erdos151LinkForms
open Erdos151PivotLoss Erdos151MarkerExchange
private abbrev I := Fin 8
private abbrev K := Fin 28
private abbrev Word := K → Bool
private def slots : List (I × I) := [(6,7),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(4,5),(3,5),(2,5),(1,5),(0,5),(3,4),(2,4),(1,4),(0,4),(2,3),(1,3),(0,3),(1,2),(0,2),(0,1)]
private def ends (k : K) : I × I := slots[k.val]'(by exact k.isLt)
private def index (i j : I) : K :=
  ⟨27 - (max i.val j.val*(max i.val j.val - 1) / 2+min i.val j.val),by omega⟩
private def read (w : Word) (i j : I) : Bool := (i != j) && w (index i j)
private def bits (n : Nat) : Word := fun k => n.testBit k.val
private def card (w : Word) := ((List.finRange 28).filter w).length
private def inside (w : Word) (s : Nat) : Word := fun k =>
  w k && (s.testBit (ends k).1.val == s.testBit (ends k).2.val)
private def score (w : Word) := total (List.finRange 28) fun k => if w k then 2^k.val else 0
private def permWord (w : Word) (p : I → I) : Word := fun k => read w (p (ends k).1) (p (ends k).2)
private def swap (a b x : I) : I := if x=a then b else if x=b then a else x
private def ladder (i j : I) : Bool := decide ((i.val+1) % 8=j.val ∨
  (j.val+1) % 8=i.val∨(i.val+4) % 8=j.val)
private def other (i j : I) : Bool :=
  [(0,1),(0,2),(0,3),(0,4),(5,6),(5,7),(5,1),(5,2),(3,6),(3,7),(4,6),(4,7)].any (fun (e : I × I) => (i,j) == e || (j,i) == e)
private structure Perm8 where
  f : I → I
  inv : I → I
  leftInv : ∀ i,inv (f i)=i
  rightInv : ∀ i,f (inv i)=i
private def Perm8.transpose (a b : I) : Perm8 :=
  ⟨swap a b,swap a b,by intro x; unfold swap; split <;> split <;> grind,by intro x; unfold swap; split <;> split <;> grind⟩
private structure Admissible (w : Word) : Prop where
  twelve : card w=12
  triangle : ∀ i j k,read w i j=true → read w i k=true → read w j k≠true
  cut : ∀ s,2 ≤ card (inside w s)
  lex : ∀ a b,score (permWord w (swap a b)) ≤ score w
private def Fits (w : Word) (shape : I → I → Bool) := ∃ p : Perm8,∀ i j,read w (p.f i) (p.f j)=shape i j
private def Below (a b : Word) := ∀ i,a i=true → b i=true
private theorem card_mono {a b : Word} (h : Below a b) : card a ≤ card b :=
  ((List.nodup_finRange 28).sublist List.filter_sublist).length_le_of_subset (fun i hi => List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1,h i (List.mem_filter.mp hi).2⟩)
private theorem read_mono {a b : Word} (h : Below a b) {i j : I} (e : read a i j=true) :
    read b i j=true := by
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp e).1,h _ (Bool.and_eq_true_iff.mp e).2⟩
private theorem score_mono {a b : Word} (h : Below a b) : score a ≤ score b :=
  total_le (fun i _ => by
    by_cases v : a i=true
    · simp [v,h i v]
    · simp [v])
private inductive Trace where
  | count
  | triangle (i j k : I)
  | cut (mask : Nat)
  | order (a b : I)
  | form (second : Bool) (perm : Nat)
  | branch (bit : K) (yes no : Trace)
private def target (b : Bool) := if b then other else ladder
private def accept (perms : Nat → Perm8) (lo hi : Nat) : Trace → Bool
  | .count => decide (12 < card (bits lo)∨card (bits hi) < 12)
  | .triangle i j k => read (bits lo) i j && read (bits lo) i k && read (bits lo) j k
  | .cut s => decide (card (inside (bits hi) s) < 2)
  | .order a b => decide (score (bits hi) < score (permWord (bits lo) (swap a b)))
  | .form q p => decide (∀ i j,read (bits lo) ((perms p).f i) ((perms p).f j)=target q i j ∧
      read (bits hi) ((perms p).f i) ((perms p).f j)=target q i j)
  | .branch k y n => accept perms (lo ||| 2^k.val) hi y && accept perms lo (hi &&& (2^28-1-2^k.val)) n
private theorem clear_mask : ∀ i j : K,(2^28-1-2^i.val : Nat).testBit j.val=decide (i≠j) := by decide
private theorem sound (perms : Nat → Perm8) (w : Word) (ok : Admissible w) (t : Trace) (lo hi : Nat)
    (low : Below (bits lo) w) (high : Below w (bits hi)) (valid : accept perms lo hi t=true) :
    Fits w ladder∨Fits w other := by
  induction t generalizing lo hi with
  | count =>
    have h : 12 < card (bits lo)∨card (bits hi) < 12 := of_decide_eq_true valid;have := card_mono low; have := card_mono high; have := ok.twelve; omega
  | triangle i j k =>
    obtain ⟨both,c⟩ := Bool.and_eq_true_iff.mp valid;obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both;exact False.elim (ok.triangle i j k (read_mono low a) (read_mono low b) (read_mono low c))
  | cut s =>
    have h : card (inside (bits hi) s) < 2 := of_decide_eq_true valid
    have le := card_mono (a := inside w s) (b := inside (bits hi) s) (fun i e =>
      Bool.and_eq_true_iff.mpr ⟨high i (Bool.and_eq_true_iff.mp e).1,(Bool.and_eq_true_iff.mp e).2⟩)
    have := ok.cut s; omega
  | order a b =>
    have h : score (bits hi) < score (permWord (bits lo) (swap a b)) := of_decide_eq_true valid;have le := score_mono (a := permWord (bits lo) (swap a b)) (b := permWord w (swap a b)) (fun _ e => read_mono low e)
    have := score_mono high; have := ok.lex a b; omega
  | form q p =>
    have h : ∀ i j,read (bits lo) ((perms p).f i) ((perms p).f j)=target q i j ∧
        read (bits hi) ((perms p).f i) ((perms p).f j)=target q i j := of_decide_eq_true valid
    have fit : Fits w (target q) := by
      refine ⟨perms p,fun i j => ?_⟩
      have ⟨l,r⟩ := h i j
      cases c : target q i j with
      | true => exact read_mono low (l.trans c)
      | false => exact Bool.eq_false_iff.mpr (fun yes => by rw [read_mono high yes,c] at r; contradiction)
    cases q <;> simp [target] at fit <;> grind only
  | branch k y n iy iN =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp valid
    by_cases h : w k=true
    · apply iy _ _ ?_ high p
      intro i ei
      simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ei
      rcases ei with old | same
      · exact low i old
      · exact (Fin.ext same)▸h
    · apply iN _ _ low ?_ q
      intro i ei
      have ne : k≠i := fun eq => h (eq▸ei);simp only [bits,Nat.testBit_and];exact Bool.and_eq_true_iff.mpr ⟨high i ei,(clear_mask k i).trans (decide_eq_true ne)⟩
end Erdos151LinkForms
end
section
namespace Erdos151LinkForms
private def p0 : Perm8 := ⟨fun i => #[0,3,4,1,2,7,5,6][i.val],fun i => #[0,3,4,1,2,6,7,5][i.val],by decide,by decide⟩
private def p1 : Perm8 := ⟨fun i => #[0,1,2,3,4,5,6,7][i.val],fun i => #[0,1,2,3,4,5,6,7][i.val],by decide,by decide⟩
private def p2 : Perm8 := ⟨fun i => #[3,6,7,0,4,5,1,2][i.val],fun i => #[3,6,7,0,4,5,1,2][i.val],by decide,by decide⟩
private def p3 : Perm8 := ⟨fun i => #[1,5,6,0,4,7,2,3][i.val],fun i => #[3,0,6,7,4,1,2,5][i.val],by decide,by decide⟩
private def p4 : Perm8 := ⟨fun i => #[0,2,6,5,1,4,7,3][i.val],fun i => #[0,4,1,7,5,3,2,6][i.val],by decide,by decide⟩
private def p5 : Perm8 := ⟨fun i => #[0,1,5,6,2,4,7,3][i.val],fun i => #[0,1,4,7,5,2,3,6][i.val],by decide,by decide⟩
private def p6 : Perm8 := ⟨fun i => #[1,0,3,4,5,2,6,7][i.val],fun i => #[1,0,5,2,3,4,6,7][i.val],by decide,by decide⟩
private def witnesses (i : Nat) : Perm8 :=
  match i with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | _ => p0
set_option maxRecDepth 16000 in
private def node0 : Trace := (.branch 14 (.triangle 0 3 5) (.branch 13 (.triangle 0 4 5) (.branch 12 (.branch 11 (.triangle 0 1 6) (.branch 10 (.triangle 0 2 6) (.branch 9 (.triangle 0 3 6) (.branch 8 (.triangle 0 4 6) (.branch 7 (.triangle 0 5 6) (.cut 126)))))) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 6 7) (.cut 62)) (.branch 6 (.order 6 7) (.cut 62))) (.branch 7 (.order 4 5) (.branch 6 (.order 6 7) (.cut 62)))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 6 7) (.cut 62))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.order 2 5) (.branch 6 (.order 6 7) (.cut 62)))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.order 1 5) (.cut 126)))))))))
set_option maxRecDepth 16000 in
private def node1 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.branch 7 .count (.branch 6 .count (.branch 5 .count (.branch 4 .count (.branch 3 .count (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 .count (.branch 3 .count (.branch 2 .count (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.cut 97))))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 30))) (.branch 2 (.order 3 4) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)) (.cut 97)))))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.order 2 4) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97))) (.branch 3 (.order 2 3) (.cut 97))))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.order 0 5) (.branch 6 (.order 5 7) (.cut 94)))))))) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.cut 97))))))) (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 30))) (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 6 7) (.branch 1 (.triangle 1 5 7) (.cut 30)))) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 1 5 7) (.cut 30))) (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.cut 30)) (.cut 97)) (.cut 97)))))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.cut 97))) (.branch 3 (.order 2 3) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.order 6 7) .count))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.order 2 3) .count)))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) (.cut 94))))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 (.order 5 7) (.branch 2 (.order 3 4) (.branch 1 (.triangle 1 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.branch 1 (.triangle 1 5 7) .count)) (.branch 2 (.order 3 4) .count))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.form true 0) .count) .count) .count) .count))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 1 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 30)) (.cut 30)) (.cut 97)) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 1 5 7) .count)) (.branch 2 (.branch 1 (.triangle 1 5 7) .count) .count))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count)))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count) .count) .count))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.form true 1)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.branch 2 (.order 3 4) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) (.cut 94))))))))))
set_option maxRecDepth 16000 in
private def node2 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.order 2 4) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 5 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 30))) (.branch 1 (.branch 0 .count (.cut 60)) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.order 3 4) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.order 2 3) (.branch 2 (.order 2 4) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.cut 30)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.order 3 4) .count)) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node3 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.order 1 4) (.branch 12 (.order 5 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.branch 6 (.order 5 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node4 : Trace := (.branch 19 (.triangle 0 2 4) (.branch 18 (.triangle 0 3 4) (.branch 17 (.branch 16 (.triangle 0 1 5) (.branch 15 (.triangle 0 2 5) node0)) (.branch 16 (.branch 15 node1 node2) (.branch 15 (.order 1 2) node3)))))
set_option maxRecDepth 16000 in
private def node5 : Trace := (.branch 14 (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 .count (.branch 7 .count (.branch 6 .count (.branch 5 .count (.branch 4 .count (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 .count (.branch 3 .count (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 0 4) (.branch 7 (.order 0 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113))))))))))) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 14)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.branch 0 .count (.form true 2)) (.cut 78))) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113)))))) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113))))))))))))
set_option maxRecDepth 16000 in
private def node6 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 2 3) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.form true 3) .count) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 14)))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 .count (.cut 46)) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.order 2 3) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.order 6 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.branch 0 (.triangle 5 6 7) .count) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.cut 113)) (.cut 113))))))) (.branch 9 (.order 2 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))))))))))
set_option maxRecDepth 16000 in
private def node7 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.order 0 4) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.cut 110))))))))))
set_option maxRecDepth 16000 in
private def node8 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.order 4 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.branch 3 (.order 4 7) (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14)))) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 57))) (.branch 1 (.order 4 5) (.cut 78))) (.branch 2 (.branch 1 (.branch 0 .count (.cut 49)) (.branch 0 (.triangle 4 6 7) .count)) (.branch 1 (.order 4 5) .count)))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.cut 113)))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113)))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) .count)))))))))))
set_option maxRecDepth 16000 in
private def node9 : Trace := (.branch 14 (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.form false 4) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.cut 113)) (.cut 113))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 113)))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))))))))) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 5 7) .count)) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) .count) .count) .count))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 .count (.cut 46)) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.form false 5)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.order 6 7) .count)) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 5 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 57)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node10 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.cut 110))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.cut 110)))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node11 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 4 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 60))) (.branch 1 (.order 4 5) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.branch 0 .count (.cut 60)) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.order 4 5) .count))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node12 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 28)))) (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 28))) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.triangle 4 5 7) (.branch 0 (.triangle 4 6 7) .count)) (.cut 97))))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.order 2 3) (.cut 113))))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 4 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 6 7) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 5 7) (.branch 1 (.triangle 2 5 7) .count)) (.cut 113)) (.cut 113)))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 5 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 5 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node13 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.cut 110))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 4 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node14 : Trace := (.branch 19 (.branch 18 (.branch 17 (.order 4 5) (.branch 16 (.branch 15 node5 node6) (.branch 15 (.order 1 2) node7))) (.branch 17 (.order 4 5) (.branch 16 (.branch 15 node8 node9) (.branch 15 (.order 1 2) node10)))) (.branch 18 (.order 2 3) (.branch 17 (.order 4 5) (.branch 16 (.branch 15 (.order 4 5) node11) (.branch 15 node12 node13)))))
set_option maxRecDepth 16000 in
private def node15 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) .count)) (.branch 7 (.order 4 5) .count)))))) (.branch 12 (.order 4 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 5 6) .count)))))))
set_option maxRecDepth 16000 in
private def node16 : Trace := (.branch 23 (.triangle 0 1 3) (.branch 22 (.triangle 0 2 3) (.branch 21 (.branch 20 (.triangle 0 1 4) node4) (.branch 20 node14 (.branch 19 (.order 1 2) (.branch 18 (.order 1 3) (.branch 17 (.order 4 5) (.branch 16 (.order 4 5) (.branch 15 (.order 1 2) node15)))))))))
set_option maxRecDepth 16000 in
private def node17 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 6)))) (.cut 121)) (.cut 121)))))) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 6 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.order 0 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))))))))
set_option maxRecDepth 16000 in
private def node18 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 5 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.cut 121)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))))))))
set_option maxRecDepth 16000 in
private def node19 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.order 0 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node20 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 4 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 4 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.branch 0 .count (.form true 6)) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.order 4 5) .count))) (.branch 3 (.order 0 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.order 6 7) .count) .count)) (.cut 121))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node21 : Trace := (.branch 14 (.triangle 2 3 5) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.order 0 3) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.order 6 7) .count)) (.cut 121))))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 0 3) .count))))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 0 3) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node22 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 0 3) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node23 : Trace := (.branch 19 (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 node17 node18) (.branch 15 (.order 1 2) node19)))) (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 (.order 4 5) node20) (.branch 15 node21 node22)))))
set_option maxRecDepth 16000 in
private def node24 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 5 6) (.branch 7 (.order 4 5) .count))))))))
set_option maxRecDepth 16000 in
private def node25 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 3 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 3 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 60))) (.branch 1 (.order 4 5) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.order 3 4) (.branch 1 (.order 3 5) .count))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 57)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.order 4 5) .count)) (.branch 2 (.order 3 4) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.order 3 4) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node26 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 28)))) (.branch 2 (.order 3 4) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 28))) (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count))) (.branch 2 (.order 3 4) (.cut 98))))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count))))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 3 4) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.order 3 4) .count)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 5 7) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count)))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node27 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node28 : Trace := (.branch 19 (.order 3 4) (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 (.order 3 5) node25) (.branch 15 node26 node27)))))
set_option maxRecDepth 16000 in
private def node29 : Trace := (.branch 14 (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113))))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) .count)) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count))))))) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count)))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))))))))) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.order 5 7) .count) .count)))))) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node30 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node31 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.order 4 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node32 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node33 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.cut 118)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 4 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node34 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 4 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) .count)) (.branch 7 (.order 4 5) .count)))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 4 6) (.branch 8 (.order 5 6) .count)))))))
set_option maxRecDepth 16000 in
private def node35 : Trace := (.branch 19 (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 node29 node30))) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 node31 node32)))) (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 4 5) node33))) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 4 5) node34)))))
set_option maxRecDepth 16000 in
private def node36 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) .count))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 3 7) .count)) (.branch 6 (.order 3 7) .count)) (.branch 7 (.order 4 5) .count))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) .count)))))))
set_option maxRecDepth 16000 in
private def node37 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.order 4 6) .count))))))
set_option maxRecDepth 16000 in
private def node38 : Trace := (.branch 19 (.order 1 2) (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 3 5) (.branch 15 (.order 1 2) node36))) (.branch 17 (.order 3 5) (.branch 16 (.order 3 5) (.branch 15 (.order 1 2) node37)))))
set_option maxRecDepth 16000 in
private def node39 : Trace := (.branch 23 (.branch 22 (.branch 21 (.order 3 4) (.branch 20 node23 (.branch 19 (.order 1 2) (.branch 18 (.order 0 3) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 1 2) node24))))))) (.branch 21 (.order 3 4) (.branch 20 node28 node35))) (.branch 22 (.order 1 2) (.branch 21 (.order 3 4) (.branch 20 (.order 3 4) node38))))
set_option maxRecDepth 16000 in
private def node40 : Trace := (.branch 14 (.triangle 2 3 5) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 2 7) .count)))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 2 7) .count))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) .count))))))))
set_option maxRecDepth 16000 in
private def node41 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.order 2 5) (.branch 6 (.order 2 7) .count))))))) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) .count))) (.branch 8 (.branch 7 (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count)) (.branch 6 (.order 2 7) .count)) (.branch 7 (.branch 6 (.order 2 7) .count) .count))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) .count)))))))
set_option maxRecDepth 16000 in
private def node42 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) .count) .count))))) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) .count))))))
set_option maxRecDepth 16000 in
private def node43 : Trace := (.branch 19 (.branch 18 (.triangle 2 3 4) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 node40 node41)))) (.branch 18 (.order 2 3) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 (.order 4 5) node42)))))
set_option maxRecDepth 16000 in
private def node44 : Trace := (.branch 19 (.order 3 4) (.branch 18 (.order 2 3) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 (.order 3 5) (.branch 14 (.order 2 3) (.branch 13 (.order 2 4) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 3 6) .count))))))))))
set_option maxRecDepth 16000 in
private def node45 : Trace := (.branch 23 (.order 0 1) (.branch 22 (.branch 21 (.order 2 4) (.branch 20 (.order 0 1) node43)) (.branch 21 (.order 2 4) (.branch 20 (.order 0 1) node44))))
set_option maxRecDepth 16000 in
private def node46 : Trace := (.branch 19 (.order 0 2) (.branch 18 (.order 0 3) (.branch 17 (.order 1 5) (.branch 16 (.order 0 1) (.branch 15 (.order 0 2) (.branch 14 (.order 0 3) (.branch 13 (.order 0 4) (.cut 63))))))))
set_option maxRecDepth 16000 in
private def tree : Trace := (.branch 27 (.branch 26 (.branch 25 (.triangle 0 1 2) (.branch 24 node16 node39)) (.branch 25 (.order 0 1) (.branch 24 (.order 2 3) node45))) (.branch 26 (.order 1 2) (.branch 25 (.order 0 1) (.branch 24 (.order 1 3) (.branch 23 (.order 0 1) (.branch 22 (.order 0 2) (.branch 21 (.order 1 4) (.branch 20 (.order 0 1) node46))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem checked : accept witnesses 0 (2^28-1) tree=true := by decide
private theorem classify (w : Word) (a : Admissible w) : Fits w ladder∨Fits w other :=
  sound witnesses w a tree _ _ (fun i h => by simp [bits] at h)
    (fun i _ => (Nat.testBit_two_pow_sub_one 28 i.val).trans (decide_eq_true i.isLt)) checked
end Erdos151LinkForms
end
section
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {v : Fin n}
private structure Frame (C : Graph (Fin n)) (v : Fin n) where
  pt : I → Fin n
  inj : ∀ {i j},pt i=pt j → i=j
  covers : ∀ x,C.adj v x↔∃ i,pt i=x
private structure LinkModel (C : Graph (Fin n)) (v : Fin n) (shape : I → I → Bool) extends Frame C v where
  adj : ∀ i j,C.adj (pt i) (pt j)↔shape i j=true
private theorem Frame.near (f : Frame C v) (i : I) : C.adj v (f.pt i) := (f.covers _).mpr ⟨i,rfl⟩
private theorem exists_frame (h : (C.neighbors v).length=8) : Nonempty (Frame C v) := by
  let L := C.neighbors v;have nd : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist;let pt := fun (i : I) => L[i.val]'(by have := i.isLt; change L.length=8 at h; omega)
  refine ⟨pt,fun {i j} eq => Fin.ext ((List.getElem_inj nd).mp eq),?_⟩
  intro x
  rw [←mem_neighbors,List.mem_iff_getElem];exact ⟨fun ⟨i,lt,eq⟩ => ⟨⟨i,by omega⟩,eq⟩,fun ⟨i,eq⟩ => ⟨i.val,by have := i.isLt; omega,eq⟩⟩
private def Frame.word (f : Frame C v) : Word := fun k => @decide (C.adj (f.pt (ends k).1) (f.pt (ends k).2)) (Classical.propDecidable _)
private theorem ends_index : ∀ i j : I,i≠j → ends (index i j)=(i,j)∨ends (index i j)=(j,i) := by decide
private theorem index_ends : ∀ k : K,index (ends k).1 (ends k).2=k := by decide
private theorem index_flip : ∀ i j : I,index i j=index j i := by decide
private theorem Frame.read_word (f : Frame C v) (i j : I) : read f.word i j=true↔C.adj (f.pt i) (f.pt j) := by
  by_cases eq : i=j
  · subst j; simp [Erdos151LinkForms.read,C.irr]
  · rcases ends_index i j eq with h|h
    · simp [Erdos151LinkForms.read,eq,Frame.word,h]
    · simp [Erdos151LinkForms.read,eq,Frame.word,h,show C.adj (f.pt j) (f.pt i)↔C.adj (f.pt i) (f.pt j) from ⟨C.symm,C.symm⟩]
private def Frame.relabel (f : Frame C v) (p : Perm8) : Frame C v where
  pt := fun i => f.pt (p.f i)
  inj := fun {i j} h => (p.leftInv i).symm.trans ((congrArg p.inv (f.inj h)).trans (p.leftInv j))
  covers x := (f.covers x).trans ⟨fun ⟨j,e⟩ => ⟨p.inv j,by simpa [p.rightInv] using e⟩,fun ⟨i,e⟩ => ⟨_,e⟩⟩
private theorem Frame.permuted (f : Frame C v) (p : Perm8) : (f.relabel p).word=permWord f.word p.f := by
  classical
  funext k
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (f.read_word _ _).symm
private theorem Frame.card_word (f : Frame C v) : card f.word=C.linkEdges v := by
  classical
  let L := C.neighbors v;let S := select (pairs L L) (fun e => e.1 < e.2∧C.adj e.1 e.2);let T := (List.finRange 28).filter f.word;let edge := fun k : K => key (f.pt (ends k).1) (f.pt (ends k).2)
  have count : S.length=C.linkEdges v := by
    rw [show S.length=total (pairs L L) (fun e => flag (e.1 < e.2∧C.adj e.1 e.2)) from (total_flag ..).symm,total_pairs];exact total_eq (fun a _ => total_flag L _)
  have matchKey {a b d e : Fin n} (h : key a b=key d e) : (a=d∧b=e)∨(a=e∧b=d) := by
    simp only [key] at h
    split at h <;> split at h <;> grind only [Prod.mk.inj]
  have inj {k l : K} (eq : edge k=edge l) : k=l := by
    rcases matchKey eq with h|h
    · rw [←index_ends k,←index_ends l,f.inj h.1,f.inj h.2]
    · rw [←index_ends k,←index_ends l,f.inj h.1,f.inj h.2,index_flip]
  have ndT : T.Nodup := (List.nodup_finRange 28).sublist List.filter_sublist;have ndE : (T.map edge).Nodup := List.Nodup.map (f := edge) (fun {_ _} h => inj h) ndT
  have ndL : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist;have ndS : S.Nodup := (pairs_nodup ndL ndL).sublist List.filter_sublist
  have eq : (T.map edge).Perm S := by
    apply (List.perm_ext_iff_of_nodup ndE ndS).mpr
    rintro ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨k,mem,eq⟩ := List.mem_map.mp h;let x := f.pt (ends k).1;let y := f.pt (ends k).2;have xy : C.adj x y := of_decide_eq_true (List.mem_filter.mp mem).2;have hx : x∈L := mem_neighbors.mpr (f.near _)
      have hy : y∈L := mem_neighbors.mpr (f.near _);have ne : x≠y := fun e => C.irr y (e▸xy);change (if x < y then (x,y) else (y,x))=(a,b) at eq
      split at eq
      · rw [←eq]; exact mem_select.mpr ⟨mem_pairs hx hy,by assumption,xy⟩
      · have yx : y < x := by omega
        rw [←eq]; exact mem_select.mpr ⟨mem_pairs hy hx,yx,C.symm xy⟩
    · intro mem
      obtain ⟨m,lt,ab⟩ := mem_select.mp mem;obtain ⟨x,hx,bs⟩ := List.mem_flatMap.mp m;obtain ⟨y,hy,eq⟩ := List.mem_map.mp bs
      cases eq
      obtain ⟨i,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hx);obtain ⟨j,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hy);have ne : i≠j := fun h => C.irr _ (h▸ab)
      refine List.mem_map.mpr ⟨index i j,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,?_⟩
      · exact (Bool.and_eq_true_iff.mp ((f.read_word i j).mpr ab)).2
      · rcases ends_index i j ne with h|h
        · simp [edge,h,key_lt lt]
        · simp [edge,h,key_comm (f.pt j) (f.pt i),key_lt lt]
  simpa [card,T] using eq.length_eq.trans count
private theorem Frame.cut_bound (f : Frame C v) (minimal : C.EdgeMinimal) (s : Nat) :
    2 ≤ card (inside f.word s) := by
  classical
  apply Nat.le_of_not_gt
  intro few
  let cutEdges := (List.finRange 28).filter (inside f.word s);have short : cutEdges.length ≤ 1 := by change cutEdges.length < 2 at few; omega
  obtain ⟨k,hk⟩ : ∃ k : K,∀ l∈cutEdges,l=k := by
    cases e : cutEdges with
    | nil => exact ⟨0,by simp⟩
    | cons k rest =>
      have : rest=[] := List.length_eq_zero_iff.mp (by rw [e] at short; simp only [List.length_cons] at short; omega);subst rest; exact ⟨k,by simp⟩
  let side := fun x => ∃ i : I,f.pt i=x∧s.testBit i.val=true;have idxSide (i : I) : side (f.pt i)↔s.testBit i.val=true := ⟨fun ⟨j,eq,yes⟩ => f.inj eq▸yes,fun yes => ⟨i,rfl,yes⟩⟩
  apply minimal.no_almost_cut_link ⟨f.pt 0,f.near 0⟩ (fun e => mem_neighbors.mpr e)
  refine ⟨side,f.pt (ends k).1,f.pt (ends k).2,?_⟩
  intro x hx y hy e same
  obtain ⟨i,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hx);obtain ⟨j,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hy);have ab := e.2.2;have ne : i≠j := fun eq => C.irr _ (eq▸ab)
  have sides : s.testBit i.val=s.testBit j.val := Bool.eq_iff_iff.mpr ((idxSide i).symm.trans (same.trans (idxSide j)))
  have mem : index i j∈cutEdges := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ((f.read_word i j).mpr ab)).2,?_⟩⟩
    rcases ends_index i j ne with h|h <;> simp [h,sides]
  rw [←hk _ mem]
  rcases ends_index i j ne with h|h <;> simp [h,SameEdge]
private theorem saturated_models (minimal : C.EdgeMinimal) (four : C.FourFree)
    (eight : (C.neighbors v).length=8) (tight : C.linkEdges v=12) :
    Nonempty (LinkModel C v ladder)∨Nonempty (LinkModel C v other) := by
  obtain ⟨initial⟩ := exists_frame eight;obtain ⟨f,_,opt⟩ := minimize (fun _ : Frame C v => True) (fun f => 268435455 - score f.word) (seed := initial) trivial
  have cap (w : Word) : score w ≤ 268435455 := by
    have h : score w ≤ score (fun _ => true) := total_le (fun i _ => by cases w i <;> simp)
    exact Nat.le_trans h (by decide)
  have ok : Admissible f.word := {
    twelve := f.card_word.trans tight
    triangle := fun i j k a b c => four (f.near i) (f.near j) (f.near k) ((f.read_word _ _).mp a) ((f.read_word _ _).mp b) ((f.read_word _ _).mp c)
    cut := f.cut_bound minimal
    lex := fun a b => by
      have h := opt (f.relabel (.transpose a b)) trivial;rw [f.permuted] at h;change 268435455 - score f.word ≤ 268435455 - score (permWord f.word (swap a b)) at h
      have := cap f.word; have := cap (permWord f.word (swap a b)); omega }
  have convert {g} (h : Fits f.word g) : Nonempty (LinkModel C v g) := by
    obtain ⟨p,good⟩ := h;exact ⟨f.relabel p,fun i j => (f.read_word _ _).symm.trans (by rw [good])⟩
  exact (classify f.word ok).elim (fun h => .inl (convert h)) (fun h => .inr (convert h))
end
end Erdos151Global.Graph
end
section
namespace Erdos151Global.Graph
open Erdos151Incidence Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)}
private def RegularEight (C : Graph (Fin n)) := ∀ v∈C.activeVertices,(C.neighbors v).length=8
private theorem tight_rows {V : Type} {xs : List V} {f g : V → Nat}
    (le : ∀ x∈xs,f x ≤ g x) (ge : total xs g ≤ total xs f) : ∀ x∈xs,f x=g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hd := le x (by simp);have tail : ∀ y∈xs,f y ≤ g y := fun y hy => le y (by simp [hy]);have ht := total_le tail;simp only [total_cons] at ge
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · omega
    · exact ih tail (by omega) y mem
private theorem EdgeMinimal.saturation (minimal : C.EdgeMinimal) (four : C.FourFree) (regular : C.RegularEight) :
    (∀ v∈C.activeVertices,C.linkEdges v=12)∧C.triKeys.length=C.edgeKeys.length := by
  have localLe (v) (hv : v∈C.activeVertices) : 2*C.linkEdges v ≤ 3*(C.neighbors v).length := by
    have h := regular v hv;have := minimal.link_edges_le_twelve four h;omega
  have rank := minimal.incidence_inequality;have point := tight_rows localLe rank
  refine ⟨fun v hv => by have := point v hv; have := regular v hv; omega,?_⟩
  have back := total_le localLe;rw [total_scale,total_scale,count_degrees,count_links] at back;have := minimal.edges_le_triangles;omega
private def sorted (a b c : Fin n) : TriKey n :=
  if a < b then if b < c then (a,b,c) else if a < c then (a,c,b) else (c,a,b)
  else if a < c then (b,a,c) else if b < c then (b,c,a) else (c,b,a)
private theorem sorted_vertices (a b c x : Fin n) :
    x∈[(sorted a b c).1,(sorted a b c).2.1,(sorted a b c).2.2]↔x∈[a,b,c] := by
  unfold sorted
  split <;> split <;> (try split) <;> simp [or_left_comm,or_comm]
private theorem sorted_face {a b c : Fin n} (t : C.Triangle a b c) :
    sorted a b c∈C.triKeys∧∀ w : EdgeKey n → Int,
    dot C.edgeKeys (incidence (sorted a b c)) w=w (key a b)+w (key a c)+w (key b c) := by
  obtain ⟨ab,ac,bc⟩ := t;have ne {i j} (h : C.adj i j) : i≠j := fun e => C.irr j (e▸h);have := ne ab; have := ne ac; have := ne bc;have ba := C.symm ab; have ca := C.symm ac; have cb := C.symm bc
  have e₁ := key_comm a b; have e₂ := key_comm a c; have e₃ := key_comm b c;unfold sorted
  split <;> split <;> (try split) <;> constructor
  all_goals first
    | exact triKeys_mem.mpr ⟨by omega,by omega,by assumption,by assumption,by assumption⟩
    | intro w
      rw [triangle_row (triKeys_mem.mpr ⟨by omega,by omega,by assumption,by assumption,by assumption⟩)] <;> grind only
private structure Octahedron (C : Graph (Fin n)) where
  p : Bool → Fin n
  q : Bool → Fin n
  r : Bool → Fin n
  pNe : p false≠p true
  qNe : q false≠q true
  rNe : r false≠r true
  pq : ∀ i j,C.adj (p i) (q j)
  pr : ∀ i k,C.adj (p i) (r k)
  qr : ∀ j k,C.adj (q j) (r k)
private theorem EdgeMinimal.no_octahedron (minimal : C.EdgeMinimal) (square : C.triKeys.length ≤ C.edgeKeys.length)
    (o : Octahedron C) : False := by
  classical
  let face := fun i j k => sorted (o.p i) (o.q j) (o.r k);have tri (i j k : Bool) : C.Triangle (o.p i) (o.q j) (o.r k) := ⟨o.pq i j,o.pr i k,o.qr j k⟩;have mem (i j k : Bool) := (sorted_face (tri i j k)).1
  let t := face false false false;let rest := C.triKeys.erase t
  have shorter : (rest.map incidence).length < C.edgeKeys.length := by
    have len := (List.perm_cons_erase (mem false false false)).length_eq;change C.triKeys.length=(t :: rest).length at len;simp only [List.length_cons,List.length_map] at *;omega
  obtain ⟨w,⟨e,he,nonzero⟩,ann⟩ := kernel_of_fewer C.edgeKeys (edgeKeys_nodup C) (rest.map incidence) shorter
  have off (s : TriKey n) (hs : s∈C.triKeys) (ne : s≠t) : dot C.edgeKeys (incidence s) w=0 := ann _ (List.mem_map.mpr ⟨s,(List.mem_erase_of_ne ne).mpr hs,rfl⟩)
  have distinct {x y} (edge : C.adj x y) : x≠y := fun h => C.irr y (h▸edge)
  have missing (i j k : Bool) (different : i=true∨j=true∨k=true) : face i j k≠t := by
    intro same
    have inside (x : Fin n) (h : x∈[o.p i,o.q j,o.r k]) : x∈[o.p false,o.q false,o.r false] := by
      have prev := (sorted_vertices _ _ _ x).mpr h;change x∈[(face i j k).1,(face i j k).2.1,(face i j k).2.2] at prev;rw [same] at prev;exact (sorted_vertices _ _ _ x).mp prev
    rcases different with rfl|rfl|rfl
    · have h := inside (o.p true) (by simp)
      simp [Ne.symm o.pNe,distinct (o.pq true false),distinct (o.pr true false)] at h
    · have h := inside (o.q true) (by simp)
      simp [Ne.symm o.qNe,Ne.symm (distinct (o.pq false true)),distinct (o.qr true false)] at h
    · have h := inside (o.r true) (by simp)
      simp [Ne.symm o.rNe,Ne.symm (distinct (o.pr false true)),Ne.symm (distinct (o.qr false true))] at h
  have known (i j k : Bool) (d : i=true∨j=true∨k=true) :
      w (key (o.p i) (o.q j))+w (key (o.p i) (o.r k))+w (key (o.q j) (o.r k))=0 :=
    ((sorted_face (tri i j k)).2 w).symm.trans (off _ (mem i j k) (missing i j k d))
  have last : dot C.edgeKeys (incidence t) w=0 := by
    rw [(sorted_face (tri false false false)).2 w];have := known false false true (by simp);have := known false true false (by simp);have := known true false false (by simp);have := known false true true (by simp)
    have := known true false true (by simp);have := known true true false (by simp);have := known true true true (by simp);omega
  exact nonzero (minimal.trivial_kernel w (fun s hs => by
    by_cases eq : s=t
    · exact eq▸last
    · exact off s hs eq) e he)
end
end Erdos151Global.Graph
end
section
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {v : Fin n}
private def codegree (C : Graph (Fin n)) (u v : Fin n) :=
  (select (List.finRange n) (fun z => C.adj u z∧C.adj v z)).length
private theorem codegree_symm (C : Graph (Fin n)) (u v : Fin n) : C.codegree u v=C.codegree v u := by
  have eq : (fun z => C.adj u z∧C.adj v z)=(fun z => C.adj v z∧C.adj u z) := funext (fun _ => propext And.comm);simp only [codegree,eq]
private def formDegree (g : I → I → Bool) (i : I) := ((List.finRange 8).filter (g i)).length
private theorem LinkModel.codegree {g} (m : LinkModel C v g) (i : I) :
    C.codegree v (m.pt i)=formDegree g i := by
  let ix := (List.finRange 8).filter (g i);let ns := select (List.finRange n) (fun z => C.adj v z∧C.adj (m.pt i) z);have clean : ix.Nodup := (List.nodup_finRange 8).sublist List.filter_sublist
  have nd : (ix.map m.pt).Nodup :=
    List.Nodup.map (f := m.pt) (fun {_ _} h => m.inj h) clean
  have nds : ns.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have perm : ns.Perm (ix.map m.pt) := by
    apply (List.perm_ext_iff_of_nodup nds nd).mpr
    intro z
    constructor
    · intro hz
      obtain ⟨vz,iz⟩ := (mem_select.mp hz).2;obtain ⟨j,rfl⟩ := (m.covers z).mp vz;exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,(m.adj _ _).mp iz⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz;exact mem_select.mpr ⟨List.mem_finRange _,m.near _,(m.adj _ _).mpr (List.mem_filter.mp hj).2⟩
  change ns.length=ix.length;simpa only [List.length_map] using perm.length_eq
private def DegreeRules (g : I → I → Bool) := ∀ i j,g i j=true →
  (formDegree g i=2 → formDegree g j=4)∧(formDegree g i=4 → formDegree g j≠4)
private theorem rules_ladder : DegreeRules ladder := by unfold DegreeRules; decide
private theorem rules_other : DegreeRules other := by unfold DegreeRules; decide
private theorem EdgeMinimal.ladder_links (minimal : C.EdgeMinimal) (four : C.FourFree) (reg : C.RegularEight)
    {v : Fin n} (active : v∈C.activeVertices) : Nonempty (LinkModel C v ladder) := by
  let forms := fun (z : Fin n) (hz : z∈C.activeVertices) =>
    saturated_models minimal four (reg z hz) ((minimal.saturation four reg).1 z hz)
  have rules {z x y : Fin n} (zx : C.adj z x) (zy : C.adj z y) (xy : C.adj x y) :
      (C.codegree z x=2 → C.codegree z y=4)∧(C.codegree z x=4 → C.codegree z y≠4) := by
    have lift {g} (m : LinkModel C z g) (r : DegreeRules g) :
        (C.codegree z x=2 → C.codegree z y=4)∧(C.codegree z x=4 → C.codegree z y≠4) := by
      obtain ⟨i,hi⟩ := (m.covers _).mp zx;obtain ⟨j,hj⟩ := (m.covers _).mp zy
      exact (show (C.codegree z x=2 → C.codegree z y=4)∧(C.codegree z x=4 → C.codegree z y≠4) by
        rw [←hi,←hj,m.codegree,m.codegree];exact r i j ((m.adj _ _).mp (hi.symm▸hj.symm▸xy)))
    rcases forms z (mem_select.mpr ⟨List.mem_finRange _,x,zx⟩) with hm | hm
    · exact hm.elim (fun m => lift m rules_ladder)
    · exact hm.elim (fun m => lift m rules_other)
  rcases forms v active with good | hm
  · exact good
  · obtain ⟨m⟩ := hm
    let x := m.pt 1;let z := m.pt 0;have vx : C.adj v x := m.near _;have vz : C.adj v z := m.near _;have xz : C.adj x z := (m.adj 1 0).mpr (by decide);have two : C.codegree v x=2 := (m.codegree 1).trans (by decide)
    have a := (rules vx vz xz).1 two;have b := (rules (C.symm vx) xz vz).1 ((codegree_symm C x v).trans two)
    exact False.elim ((rules (C.symm vz) (C.symm xz) vx).2 ((codegree_symm C z v).trans a) ((codegree_symm C z x).trans b))
end
end Erdos151Global.Graph
end
section
namespace Erdos151LinkForms
private abbrev Port := Fin 3
private abbrev Family := Fin 4
private def port (i : Port) : I := #[1,4,7][i.val]
private def sideEdge (i : Fin 9) : I × I := #[(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,5),(2,6),(3,7)][i.val]
private def mixed (a b c : Bool) : Bool := !((a == b) && (a == c))
private def portColor (f : Family) (t : Bool) (i : Port) : Bool :=
  let first := if f.val < 2 then f.val == 1 else t
  if i.val == 0 then first else if i.val == 1 then (if f.val < 2 then t else f.val == 3) else !first
private def table : Array Nat := #[
  46424,46424,23253,46544,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  46424,46424,23403,23403,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  46424,46424,23253,23253,46408,46408,46408,46408,23133,23189,23189,23189,12106,19274,19274,19274,
  46424,46424,23403,23403,46408,46408,46408,46408,7709,23189,23189,23189,3914,19274,19274,19274,
  46424,46424,23403,46544,46408,46408,46408,46408,54616,54616,23189,53648,54600,54600,54600,53576,
  38232,38232,23339,23339,38216,38216,38216,38216,38168,38168,23189,38288,38152,38152,38152,38152,
  46424,46424,23403,23403,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  38232,38232,23339,23339,38216,38216,38216,38216,38168,38168,23189,23189,38152,38152,38152,38152,
  46424,46416,23253,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  46424,46416,14933,45392,46408,46408,46408,45376,23125,23125,23125,23125,11082,11082,11082,11074,
  46424,46416,6741,45392,46408,46408,46408,45376,6677,6677,6677,6677,2890,2890,2890,2882,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,55632,23189,53584,19274,19274,19274,53568,
  38232,38224,23339,37200,38216,38216,38216,37184,38168,38160,23189,37136,38152,38152,38152,37120,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  38232,38224,6955,37200,38216,38216,38216,37184,38168,38160,6677,37136,38152,38152,38152,37120,
  22229,23253,21205,21205,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  13917,23253,14037,21205,46408,46408,46408,46408,22109,23189,21141,21141,22093,19274,21069,21125,
  5725,23403,5995,21355,46408,46408,46408,46408,5661,23189,5781,21141,5645,19274,5645,21125,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,54600,54600,54600,53576,
  22315,23339,21291,21291,38216,38216,38216,38216,22165,23189,21141,21141,38152,38152,38152,38152,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  5931,23339,5931,21291,38216,38216,38216,38216,5661,23189,5781,21141,38152,38152,38152,38152,
  23253,23253,21205,21205,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  13909,14933,12885,12885,46408,46408,46408,45376,23125,23125,21077,21077,10058,11082,21061,21061,
  5717,6741,4693,4693,46408,46408,46408,45376,5653,6677,4629,4629,5645,2890,4613,4613,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,53568,
  23339,23339,21291,21283,38216,38216,38216,37184,23189,23189,21141,21141,38152,38152,38152,37120,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  5931,6955,4907,4899,38216,38216,38216,37184,5653,6677,4629,4629,38152,38152,38152,37120]
set_option maxRecDepth 16000 in
private def entry (b : Fin 512) := table[b.val]'(by exact b.isLt)
private def family (b : Fin 512) : Family := ⟨entry b % 4,Nat.mod_lt _ (by decide)⟩
private def spoke (b : Fin 512) (t : Bool) (i : I) :=
  let w := if t then entry b / 512 else entry b / 4
  w.testBit (i.val-1)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem valid_spokes : ∀ (b : Fin 512) (t : Bool),
    (∀ i : Fin 9,mixed (spoke b t (sideEdge i).1) (spoke b t (sideEdge i).2) (b.val.testBit i.val)=true) ∧
    (∀ i : Port,spoke b t (port i)=portColor (family b) t i) := by decide
private def permutationAt (a b c : Port) (i : Port) : Port := #[a,b,c][i.val]
private theorem align_ports : ∀ (a b c : Port),a≠b → a≠c → b≠c → b≠1 →
    ∀ f g : Family,∃ t u z : Bool,∀ i : Port,mixed z (portColor f t i) (portColor g u (permutationAt a b c i))=true := by decide
private theorem edge_covered : ∀ i j : I,i≠0 → j≠0 → ladder i j=true →
    ∃ k : Fin 9,sideEdge k=(i,j)∨sideEdge k=(j,i) := by decide
private theorem at_zero : ∀ i : I,ladder 0 i=true↔∃ j : Port,port j=i := by decide
private theorem port_inj : ∀ i j : Port,port i=port j → i=j := by decide
private def encodeNine (f : Fin 9 → Bool) : Fin 512 :=
  let b := BitVec.ofBoolListLE (List.ofFn f)
  ⟨b.toNat,by have h := b.isLt; simpa [b] using h⟩
private theorem encodeNine_bit (f : Fin 9 → Bool) (k : Fin 9) : (encodeNine f).val.testBit k.val=f k := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD k.val=_;rw [BitVec.getLsbD_ofBoolListLE];have lt : k.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using k.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_ofFn]
end Erdos151LinkForms
end
section
namespace Erdos151Global.Graph
open Erdos151LinkForms
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {u v : Fin n}
private theorem mix₁ : ∀ a b c : Bool,mixed a b c=mixed b a c := by decide
private theorem mix₂ : ∀ a b c : Bool,mixed a b c=mixed a c b := by decide
private theorem mix₃ : ∀ a b c : Bool,mixed a b c=mixed c b a := by decide
private def Coloring.bit {G : Graph (Fin n)} (col : G.Coloring) (x y : Fin n) :=
  @decide (col.red.adj x y) (Classical.propDecidable _)
private theorem Coloring.bit_symm {G : Graph (Fin n)} (col : G.Coloring) (x y : Fin n) : col.bit x y=col.bit y x := by
  classical
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((show col.red.adj x y↔col.red.adj y x from ⟨col.red.symm,col.red.symm⟩).trans decide_eq_true_iff.symm))
private theorem Coloring.bit_mixed {G : Graph (Fin n)} (col : G.Coloring) {x y z : Fin n} (h : G.Triangle x y z) :
    mixed (col.bit x y) (col.bit x z) (col.bit y z)=true := by
  classical
  have red {a b} (h : col.bit a b=true) : col.red.adj a b := of_decide_eq_true h
  have blue {a b} (edge : G.adj a b) (no : col.bit a b=false) : col.blue.adj a b :=
    (col.edge.mp edge).resolve_left (fun r => Bool.noConfusion (no.symm.trans (decide_eq_true r)))
  cases a : col.bit x y <;> cases b : col.bit x z <;> cases c : col.bit y z <;> try rfl
  · exact False.elim (col.blueFree ⟨blue h.1 a,blue h.2.1 b,blue h.2.2 c⟩)
  · exact False.elim (col.redFree ⟨red a,red b,red c⟩)
private theorem glue {u v : Fin n} (uv : C.adj u v) (col : (C.erase u v).Coloring)
    (f g : Fin n → Bool) (z : Bool)
    (left : ∀ {a b},C.Triangle u a b → a≠v → b≠v → mixed (f a) (f b) (col.bit a b)=true)
    (right : ∀ {a b},C.Triangle v a b → a≠u → b≠u → mixed (g a) (g b) (col.bit a b)=true)
    (both : ∀ {a},C.adj u a → C.adj v a → mixed z (f a) (g a)=true) : Nonempty C.Coloring := by
  let color := fun x y => if x=u then (if y=v then z else f y) else if y=u then (if x=v then z else f x) else if x=v then g y else if y=v then g x else col.bit x y
  have ne {a b} (ab : C.adj a b) : a≠b := fun eq => C.irr b (eq▸ab);have un := ne uv
  have flip (a b : Fin n) : color a b=color b a := by
    by_cases au : a=u <;> by_cases bu : b=u <;> by_cases av : a=v <;> by_cases bv : b=v <;>
      simp [color,au,bu,av,bv,un,Ne.symm un,col.bit_symm a b] at *
  have atU {a b : Fin n} (tri : C.Triangle u a b) :
      mixed (color u a) (color u b) (color a b)=true := by
    obtain ⟨ua,ub,ab⟩ := tri;have au := Ne.symm (ne ua); have bu := Ne.symm (ne ub)
    by_cases av : a=v
    · subst a
      simpa [color,un,Ne.symm un,bu,Ne.symm (ne ab)] using both ub ab
    by_cases bv : b=v
    · subst b
      simpa [color,un,Ne.symm un,au,av,mix₁ (f a) z] using both ua (C.symm ab)
    simpa [color,au,bu,av,bv] using left ⟨ua,ub,ab⟩ av bv
  have atV {a b : Fin n} (tri : C.Triangle v a b) (au : a≠u) (bu : b≠u) :
      mixed (color v a) (color v b) (color a b)=true := by
    simpa [color,Ne.symm un,au,bu,Ne.symm (ne tri.1),Ne.symm (ne tri.2.1)] using right tri au bu
  apply coloring_of_bits C color flip
  intro a b c tri e₁ e₂
  have contradiction (ok : mixed (color a b) (color a c) (color b c)=true) : False := by
    simp [mixed,←e₁,←e₂] at ok
  apply contradiction
  obtain ⟨ab,ac,bc⟩ := tri
  by_cases au : a=u
  · subst a; exact atU ⟨ab,ac,bc⟩
  by_cases bu : b=u
  · subst b; rw [flip a u,mix₂]; exact atU ⟨C.symm ab,bc,ac⟩
  by_cases cu : c=u
  · subst c; rw [flip a u,flip b u,mix₃,mix₁]; exact atU ⟨C.symm ac,C.symm bc,ab⟩
  by_cases av : a=v
  · subst a; exact atV ⟨ab,ac,bc⟩ bu cu
  by_cases bv : b=v
  · subst b; rw [flip a v,mix₂]; exact atV ⟨C.symm ab,bc,ac⟩ au cu
  by_cases cv : c=v
  · subst c; rw [flip a v,flip b v,mix₃,mix₁]; exact atV ⟨C.symm ac,C.symm bc,ab⟩ au bu
  have kept {a b : Fin n} (e : C.adj a b) (hu : a≠u) (hv : a≠v) : (C.erase u v).adj a b :=
    ⟨e,fun h => h.elim (fun z => hu z.1) (fun z => hv z.1)⟩
  simpa [color,au,bu,cu,av,bv,cv] using col.bit_mixed ⟨kept ab au av,kept ac au av,kept bc bu bv⟩
private def boundary {x : Fin n} (m : LinkModel C x ladder) (base : Fin n → Fin n → Bool) : Fin 512 :=
  encodeNine (fun k => base (m.pt (sideEdge k).1) (m.pt (sideEdge k).2))
private theorem local_paint {x : Fin n} (m : LinkModel C x ladder) (base : Fin n → Fin n → Bool)
    (sym : ∀ a b,base a b=base b a) (t : Bool) :
    ∃ f : Fin n → Bool,(∀ {a b},C.Triangle x a b → a≠m.pt 0 → b≠m.pt 0 → mixed (f a) (f b) (base a b)=true) ∧
      ∀ i : Port,f (m.pt (port i))=portColor (family (boundary m base)) t i := by
  classical
  let b := boundary m base;let f := fun z => if h : ∃ i,m.pt i=z then spoke b t (Classical.choose h) else false
  have actual (i : I) : f (m.pt i)=spoke b t i := by
    have h : ∃ j,m.pt j=m.pt i := ⟨i,rfl⟩;simp [f,h,m.inj (Classical.choose_spec h)]
  refine ⟨f,?_,fun i => (actual _).trans ((valid_spokes b t).2 i)⟩
  intro a c tri a0 c0
  obtain ⟨i,rfl⟩ := (m.covers _).mp tri.1;obtain ⟨j,rfl⟩ := (m.covers _).mp tri.2.1;have ni : i≠0 := fun h => a0 (congrArg m.pt h);have nj : j≠0 := fun h => c0 (congrArg m.pt h)
  obtain ⟨k,h⟩ := edge_covered i j ni nj ((m.adj _ _).mp tri.2.2);have val := (valid_spokes b t).1 k;have encoded : b.val.testBit k.val=base (m.pt (sideEdge k).1) (m.pt (sideEdge k).2) := encodeNine_bit _ _
  rw [encoded] at val;rw [actual,actual]
  rcases h with h|h
  · simpa [h] using val
  · simpa [h,sym (m.pt j) (m.pt i),mix₁ (spoke b t j) (spoke b t i)] using val
private theorem port_cover (m : LinkModel C u ladder) (root : m.pt 0=v) {a : Fin n}
    (ua : C.adj u a) (va : C.adj v a) : ∃ i : Port,m.pt (port i)=a := by
  obtain ⟨i,rfl⟩ := (m.covers _).mp ua;obtain ⟨k,hk⟩ := (at_zero i).mp ((m.adj 0 i).mp (root.symm▸va));exact ⟨k,congrArg m.pt hk⟩
private theorem EdgeMinimal.chords_agree (minimal : C.EdgeMinimal)
    (m : LinkModel C u ladder) (l : LinkModel C v ladder) (hm : m.pt 0=v) (hl : l.pt 0=u) :
    m.pt 4=l.pt 4 := by
  classical
  apply Classical.byContradiction
  intro diff
  have uv : C.adj u v := hm▸m.near 0;obtain ⟨col⟩ := minimal.2 (C.erase u v) (fun ⦃_ _⦄ h => h.1) ⟨u,v,uv,fun h => h.2 (.inl ⟨rfl,rfl⟩)⟩
  have find (i : Port) : ∃ j : Port,l.pt (port j)=m.pt (port i) := by
    apply port_cover l hl
    · rw [←hm]; exact (m.adj _ _).mpr ((at_zero _).mpr ⟨i,rfl⟩)
    · exact m.near _
  let p := fun i => Classical.choose (find i);have spec (i : Port) : l.pt (port (p i))=m.pt (port i) := Classical.choose_spec (find i)
  have inj {i j : Port} (eq : p i=p j) : i=j :=
    port_inj _ _ (m.inj ((spec i).symm.trans ((congrArg (fun k => l.pt (port k)) eq).trans (spec j))))
  have different : p 1≠1 := fun eq => diff (by simpa [eq,port] using (spec 1).symm)
  obtain ⟨t,s,z,join⟩ := align_ports (p 0) (p 1) (p 2) (fun e => (by decide : (0:Port)≠1) (inj e)) (fun e => (by decide : (0:Port)≠2) (inj e)) (fun e => (by decide : (1:Port)≠2) (inj e)) different
    (family (boundary m col.bit)) (family (boundary l col.bit))
  obtain ⟨f,goodF,portsF⟩ := local_paint m col.bit col.bit_symm t;obtain ⟨g,goodG,portsG⟩ := local_paint l col.bit col.bit_symm s;apply minimal.1 (glue uv col f g z (hm▸goodF) (hl▸goodG) ?_)
  intro a ua va
  obtain ⟨i,rfl⟩ := port_cover m hm ua va;rw [portsF,←spec i,portsG]
  have eq : permutationAt (p 0) (p 1) (p 2) i=p i := by
    have h := (by decide : ∀ k : Port,k=0∨k=1∨k=2) i
    rcases h with rfl|rfl|rfl <;> rfl
  simpa only [eq] using join i
end
end Erdos151Global.Graph
end
section
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange Erdos151Threshold14
noncomputable section
variable {n : Nat} {C F : Graph (Fin n)} {v : Fin n}
private def rot (i j : I) : I := ⟨(i.val+j.val)%8,Nat.mod_lt _ (by decide)⟩
private def back (i j : I) : I := ⟨(j.val+8-i.val)%8,Nat.mod_lt _ (by decide)⟩
private def opp (i : I) := rot i 4
private theorem rotations : ∀ i j : I,back i (rot i j)=j∧rot i (back i j)=j := by decide
private theorem preserves : ∀ i j k : I,ladder (rot i j) (rot i k)=ladder j k := by decide
private theorem opp_preserves : ∀ i j : I,ladder (opp i) (opp j)=ladder i j := by decide
private theorem opp_twice : ∀ i : I,opp (opp i)=i := by decide
private theorem rot_zero : ∀ i : I,rot i 0=i := by decide
private def LinkModel.rotate (m : LinkModel C v ladder) (i : I) : LinkModel C v ladder :=
  let p : Perm8 := ⟨rot i,back i,fun j => (rotations i j).1,fun j => (rotations i j).2⟩
  ⟨m.toFrame.relabel p,fun j k => (m.adj _ _).trans (by rw [preserves])⟩
private theorem mates (minimal : C.EdgeMinimal) {u v : Fin n} (m : LinkModel C u ladder) (l : LinkModel C v ladder)
    {i j : I} (a : m.pt i=v) (b : l.pt j=u) : m.pt (opp i)=l.pt (opp j) := by
  apply minimal.chords_agree (m.rotate i) (l.rotate j)
  · change m.pt (rot i 0)=v; rwa [rot_zero]
  · change l.pt (rot j 0)=u; rwa [rot_zero]
private theorem regular_octahedron (minimal : C.EdgeMinimal) (four : C.FourFree) (reg : C.RegularEight) :
    Nonempty (Octahedron C) := by
  have edge : ∃ u v,C.adj u v := by
    apply Classical.byContradiction
    intro none
    exact minimal.1 (coloring_of_bits C (fun _ _ => false) (fun _ _ => rfl) (fun {a b c} tri => False.elim (none ⟨a,b,tri.1⟩)))
  obtain ⟨v,w,vw⟩ := edge
  have model {x y} (e : C.adj x y) :=
    minimal.ladder_links four reg (mem_select.mpr ⟨List.mem_finRange _,y,e⟩)
  obtain ⟨h⟩ := model vw;let a := h.pt 0;let b := h.pt 1;let c := h.pt 4;let d := h.pt 5;have va : C.adj v a := h.near _;have vb : C.adj v b := h.near _;have vc : C.adj v c := h.near _;have vd : C.adj v d := h.near _
  have ab : C.adj a b := (h.adj 0 1).mpr (by decide);have ac : C.adj a c := (h.adj 0 4).mpr (by decide);have bd : C.adj b d := (h.adj 1 5).mpr (by decide);have cd : C.adj c d := (h.adj 4 5).mpr (by decide)
  obtain ⟨ma⟩ := model (C.symm va);obtain ⟨mb⟩ := model (C.symm vb);obtain ⟨i,hi⟩ := (ma.covers _).mp (C.symm va);obtain ⟨j,hj⟩ := (ma.covers _).mp ab;obtain ⟨s,hs⟩ := (mb.covers _).mp (C.symm vb)
  obtain ⟨t,ht⟩ := (mb.covers _).mp (C.symm ab);have cpos : ma.pt (opp i)=c := mates minimal ma h hi (j := 0) rfl;have dpos : mb.pt (opp s)=d := mates minimal mb h hs (j := 1) rfl;let k := ma.pt (opp j)
  have kpos : k=mb.pt (opp t) := mates minimal ma mb hj ht;have ak : C.adj a k := ma.near _;have bk : C.adj b k := kpos▸mb.near (opp t)
  have parallel {x : Fin n} (m : LinkModel C x ladder) (i j : I) (e : C.adj (m.pt i) (m.pt j)) :
      C.adj (m.pt (opp i)) (m.pt (opp j)) := (m.adj _ _).mpr ((opp_preserves _ _).trans ((m.adj _ _).mp e))
  have ck : C.adj c k := cpos▸parallel ma i j (by rw [hi,hj]; exact vb);have dk : C.adj d k := by rw [←dpos,kpos]; exact parallel mb s t (by rw [hs,ht]; exact va)
  have vk : v≠k := by
    intro eq
    have ij : i=opp j := ma.inj (hi.trans eq);have cb : c=b := cpos.symm.trans ((congrArg (fun l => ma.pt (opp l)) ij).trans (by rw [opp_twice,hj]));exact (by decide : (4:I)≠1) (h.inj cb)
  let p := fun z : Bool => if z then k else v;let q := fun z : Bool => if z then d else a;let r := fun z : Bool => if z then c else b
  refine ⟨p,q,r,vk,fun eq => (by decide : (0:I)≠5) (h.inj eq),fun eq => (by decide : (1:I)≠4) (h.inj eq),?_,?_,?_⟩
  all_goals intro x y; cases x <;> cases y <;> simp only [p,q,r,Bool.false_eq_true,ite_false,ite_true] <;>
    first | assumption | apply C.symm; assumption
private theorem EdgeMinimal.not_eight_regular (minimal : C.EdgeMinimal) (four : C.FourFree) : ¬ C.RegularEight := by
  intro regular
  obtain ⟨o⟩ := regular_octahedron minimal four regular;exact minimal.no_octahedron (Nat.le_of_eq (minimal.saturation four regular).2) o
private theorem EdgeMinimal.exists_degree_ne_eight (minimal : C.EdgeMinimal) (four : C.FourFree) :
    ∃ v∈C.activeVertices,(C.neighbors v).length≠8 := by
  apply Classical.byContradiction
  intro none
  exact minimal.not_eight_regular four (fun v hv => Classical.byContradiction (fun ne => none ⟨v,hv,ne⟩))
private def PivotBounds14 (F C : Graph (Fin n)) := ∀ v∈C.activeVertices,9 ≤ (F.anchors C v).length →
  2*C.linkEdges v+7*(C.neighbors v).length+4*(n - 1 - (F.anchors C v).length) ≤ 24*(F.anchors C v).length+allowance14 (F.anchors C v).length
private theorem ReducedCore14.bounds_of_pivots (h : ReducedCore14 F C) (pivot : PivotBounds14 F C) :
    CoreBounds14 F C :=
  ⟨h.minimal.incidence_inequality,h.minimal.exists_degree_ne_eight (fun ⦃_ _ _ _⦄ ab ac ad bc bd cd =>
    h.four (h.sub ab) (h.sub ac) (h.sub ad) (h.sub bc) (h.sub bd) (h.sub cd)),pivot⟩
private theorem safe_fourteen_of_pivot_bounds (order : n=74) (threshold : RamseyThreshold n 14)
    (pivots : ∀ F C : Graph (Fin n),ReducedCore14 F C → PivotBounds14 F C)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 14 :=
  safe_fourteen_of_core_bounds order threshold (fun F C h => h.bounds_of_pivots (pivots F C h)) G four
end
end Erdos151Global.Graph
end
section
namespace Erdos151Global.Graph
open Erdos151Threshold14 Erdos151PivotLoss Erdos151MarkerExchange Erdos151OutsiderPivots14
open Erdos151GraphRows (Bare)
noncomputable section
variable {n : Nat} {F C : Graph (Fin n)}
private theorem incidence_cost14 (h : ReducedCore14 F C) (v : Fin n) (order : 7 ≤ n)
    (G : Neighborhood F.adj (F.anchors C v) (F.exterior v) 13) :
    total (F.exterior v) (cost F.adj (F.anchors C v))+2*C.linkEdges v+7*(C.neighbors v).length ≤
      24*(F.anchors C v).length := by
  let A := C.neighbors v;let P := F.extras C v;let S := F.anchors C v;let X := F.exterior v;have spoke {s : Fin n} (hs : s∈S) := F.symm ((mem_anchors h.sub).mp hs)
  have deg (s : Fin n) := G.degree_le_cap (world_nodup h.sub v) s;have ordinary := total_le (xs := S) (fun s hs => exterior_degree13 S X (spoke hs) (deg s));rw [total_add,total_const] at ordinary
  have core := total_le (xs := A) (fun a ha => core_bare13 S X (deg a) (Nat.le_trans (h.min_eight order a ⟨v,C.symm (mem_neighbors.mp ha)⟩) (local_nonbare h.sub h.minimal v a)));rw [total_const] at core
  have extra := total_le (xs := P) (f := fun p => (select X (Bare F.adj p)).length) (g := fun _ => 12) (by
    intro p hp
    have bd := exterior_degree13 S X (spoke (List.mem_append_right A hp)) (deg p);have sub := select_mono (xs := X) (p := Bare F.adj p) (q := F.adj p) (fun _ b => b.1)
    change (select X (Bare F.adj p)).length ≤ (nbrs F.adj X p).length at sub;omega)
  rw [total_const] at extra;have count := total_cost_by_anchor (E := F.adj) F.symm S X;change _=_+total (A++P) (fun s => (select X (Bare F.adj s)).length) at count;rw [total_append] at count
  have internal : 2*C.linkEdges v ≤ total S (fun a => (nbrs F.adj S a).length) := link_le_host h.sub v;have size : S.length=A.length+P.length := List.length_append
  change total X (cost F.adj S)+2*C.linkEdges v+7*A.length ≤ 24*S.length;omega
private theorem ReducedCore14.pivot_bounds14 (h : ReducedCore14 F C) : PivotBounds14 F C := by
  intro v _ lo
  let S := F.anchors C v;let X := F.exterior v;have order := world_order h.sub v;change (v :: (S++X)).length=n at order;simp only [List.length_cons,List.length_append] at order;have d : 9 ≤ S.length := lo
  have G : Neighborhood F.adj S X 13 := neighborhood_under_no_fourteen (E := F.adj) F.symm F.irr (fun e => h.four e) (world_nodup h.sub v) (fun _ hs => F.symm ((mem_anchors h.sub).mp hs)) h.bad
  have deficit := outsider_deficit14 G d (h.degree_bound v) (by
    intro x hx
    have outside := mem_exterior.mp hx;obtain ⟨s,vs,xs⟩ := h.radius v x (Ne.symm outside.1) outside.2;exact ⟨s,(mem_anchors h.sub).mpr vs,xs⟩)
  have costBound := incidence_cost14 h v (by omega) G;change total X (cost F.adj S)+2*C.linkEdges v+7*(C.neighbors v).length ≤ 24*S.length at costBound
  have pay := total_le (xs := X) (f := fun _ => 4)
    (g := fun x => cost F.adj S x+(4 - cost F.adj S x)) (fun _ _ => by omega)
  rw [total_add,total_const] at pay;change 2*C.linkEdges v+7*(C.neighbors v).length+4*(n-1-S.length) ≤ 24*S.length+allowance14 S.length;omega
private theorem safe_fourteen_of_threshold_74 (order : n=74) (threshold : RamseyThreshold n 14)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 14 :=
  safe_fourteen_of_pivot_bounds order threshold (fun _ _ h => h.pivot_bounds14) G four
end
end Erdos151Global.Graph
end
section
open Finset SimpleGraph
open Erdos151Global.Graph
private def fromSimple {n : Nat} (G : SimpleGraph (Fin n)) : Erdos151Global.Graph (Fin n) where
  adj := G.Adj
  symm := fun h => h.symm
  irr := fun _ h => G.irrefl h
private def toSimple {n : Nat} (F : Erdos151Global.Graph (Fin n)) : SimpleGraph (Fin n) where
  Adj := F.adj
  symm := ⟨fun _ _ h => F.symm h⟩
  loopless := ⟨F.irr⟩
private theorem threshold14 {n : Nat} (h : Erdos151.H n=14) : RamseyThreshold n 14 := by
  classical
  intro F tf
  have three : (toSimple F).CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp ht;exact tf (a := a) (b := b) (c := c) ⟨ab,ac,bc⟩
  have hmem : Erdos151.H n ∈
      {k | ∀ G : SimpleGraph (Fin n),G.CliqueFree 3 → ∃ s,G.IsNIndepSet k s} :=
    Nat.sSup_mem ⟨0,fun _ _ => ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
      ⟨Fintype.card (Fin n),fun _ hk => let ⟨s,hs⟩ := hk (toSimple F) three; hs.2▸s.card_le_univ⟩
  obtain ⟨I,hI⟩ := hmem (toSimple F) three
  refine ⟨I.toList,I.nodup_toList,by rw [Finset.length_toList,hI.2,h],?_⟩
  intro a ha b hb ab
  have ne : a≠b := by rintro rfl; exact F.irr a ab
  exact hI.1 (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) ne ab
private theorem transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n))
    (hTri : ∀ a∈S,∀ b∈S,∀ c∈S,¬ (G.Adj a b∧G.Adj a c∧G.Adj b c))
    (hLone : ∀ a∈S,∀ b∈S,G.Adj a b → ∃ z,G.Adj z a∧G.Adj z b) :
    cliqueTransversalNumber G ≤ n - S.card := by
  classical
  have htrans : G.IsCliqueTransversal Sᶜ := by
    intro K ⟨hMax,hCard⟩
    by_contra hnone
    push Not at hnone
    have hKS : K⊆S := fun v hv => by
      have := hnone v hv;simpa using this
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card);have hG_ab : G.Adj a b := hMax.prop ha hb hab
    by_cases hK2 : K.card=2
    · obtain ⟨z,hza,hzb⟩ := hLone a (hKS ha) b (hKS hb) hG_ab
      have hKeq : K={a,b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hK2,card_pair hab]
      have hzK : z∉K := by
        rw [hKeq];simp only [mem_insert,mem_singleton,not_or];exact ⟨hza.ne,hzb.ne⟩
      have hcl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
        rw [hKeq]
        intro x hx y hy hxy
        simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hza
        · exact hzb
        · exact hza.symm
        · exact absurd rfl hxy
        · exact hG_ab
        · exact hzb.symm
        · exact hG_ab.symm
        · exact absurd rfl hxy
      have hle := hMax.le_of_ge hcl (subset_insert z K);exact hzK (hle (mem_insert_self z K))
    · have hK3 : 3 ≤ K.card := by omega
      have hpos : 0 < ((K.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩),card_erase_of_mem ha];omega
      obtain ⟨c,hc⟩ := card_pos.mp hpos;have hcb : c≠b := (mem_erase.mp hc).1;have hca : c≠a := (mem_erase.mp (mem_erase.mp hc).2).1;have hcK : c∈K := (mem_erase.mp (mem_erase.mp hc).2).2
      exact hTri a (hKS ha) b (hKS hb) c (hKS hcK) ⟨hG_ab,hMax.prop ha hcK hca.symm,hMax.prop hb hcK hcb.symm⟩
  refine Nat.sInf_le ⟨Sᶜ,htrans,?_⟩
  rw [Finset.card_compl,Fintype.card_fin]
private theorem bound_74 {n : ℕ} (order : n=74) (h : Erdos151.H n=14)
    (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4) :
    cliqueTransversalNumber G ≤ n - 14 := by
  classical
  have f4 : (fromSimple G).FourFree := by
    intro s a b c sa sb sc ab ac bc
    have hcl : G.IsNClique 4 ({s,a,b,c} : Finset (Fin n)) := by
      have hsa : s≠a := sa.ne;have hsb : s≠b := sb.ne;have hsc : s≠c := sc.ne;have hab : a≠b := ab.ne;have hac : a≠c := ac.ne;have hbc : b≠c := bc.ne
      refine ⟨?_,?_⟩
      · intro x hx y hy hxy
        simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact sa
        · exact sb
        · exact sc
        · exact sa.symm
        · exact absurd rfl hxy
        · exact ab
        · exact ac
        · exact sb.symm
        · exact ab.symm
        · exact absurd rfl hxy
        · exact bc
        · exact sc.symm
        · exact ac.symm
        · exact bc.symm
        · exact absurd rfl hxy
      · rw [card_insert_of_notMem (by simp [hsa,hsb,hsc]),
            card_insert_of_notMem (by simp [hab,hac]),
            card_pair hbc]
    exact four ({s,a,b,c} : Finset (Fin n)) hcl
  obtain ⟨L,nd,size,safe⟩ := safe_fourteen_of_threshold_74 order (threshold14 h) (fromSimple G) f4
  have htr := transversal_of_free (G := G) L.toFinset (fun a ha b hb c hc ⟨ab,ac,bc⟩ =>
      safe.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) ab ac bc)
    (fun a ha b hb ab => by
      obtain ⟨z,az,bz⟩ := safe.1 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) ab;exact ⟨z,(show G.Adj a z from az).symm,(show G.Adj b z from bz).symm⟩)
  rwa [List.toFinset_card_of_nodup nd,size] at htr
end


open Finset SimpleGraph
open scoped Classical

/-- Boundary order n = 73 of the residual lone-edge K_4-free H(n) = 14 target. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 14 → n = 73 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 14) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 14) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 14 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 66 ≤ C.card ∧
      ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card → (∀ t, 20 * m0 ≤ 27 * 13 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) →
    cliqueTransversalNumber G ≤ n - 14

/-- Remaining 6 lower orders 67 <= n <= 72 of the residual lone-edge K_4-free H(n) = 14 target. -/
def H2 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 14 → 67 ≤ n → n ≤ 72 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 14) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 14) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 14 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 66 ≤ C.card ∧
      ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card → (∀ t, 20 * m0 ≤ 27 * 13 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) →
    cliqueTransversalNumber G ≤ n - 14

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h73 hsmall n hH hlo hhi G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov
  by_cases h74 : n = 74
  · exact bound_74 h74 hH G h4
  · by_cases h73' : n = 73
    · exact h73 n hH h73' G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov
    · exact hsmall n hH hlo (by omega) G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

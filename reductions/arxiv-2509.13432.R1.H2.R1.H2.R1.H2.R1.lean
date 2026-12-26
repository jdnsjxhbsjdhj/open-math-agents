import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1
import Mathlib

-- Reduction arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1 of step arxiv-2509.13432.R1.H2.R1.H2.R1.H2
-- Credit: @TheBeems

namespace FaberR51Helpers

open scoped BigOperators

/-- The additive specialization of R50's noncommutative checksum.
Every choice of all but one coordinate extends uniquely to sum zero. -/
theorem checksum {r d : ℕ} (o : Fin (r+1)) (f : Fin (r+1) → ZMod d) :
    ∃! c : {a : Fin (r+1) → ZMod d // ∑ i, a i=0},
      ∀ i, i≠o → c.val i=f i := by
  classical
  let S := (Finset.univ : Finset (Fin (r+1))).erase o
  have hnot : o∉S := by simp [S]
  have hinsert : insert o S=(Finset.univ : Finset (Fin (r+1))) := by
    exact Finset.insert_erase (Finset.mem_univ o)
  have split : ∀ a : Fin (r+1) → ZMod d,
      (∑ i, a i)=a o+∑ i ∈ S, a i := by
    intro a
    calc
      (∑ i, a i) = ∑ i ∈ insert o S, a i := by rw [hinsert]
      _ = _ := Finset.sum_insert hnot
  let g : Fin (r+1) → ZMod d := fun i => if i=o then -(∑ k ∈ S, f k) else f i
  have hg : ∀ i, i≠o → g i=f i := by intro i hi; simp [g,hi]
  have hsum : (∑ i ∈ S, g i)=∑ i ∈ S, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hg i (Finset.mem_erase.mp hi).1
  have hg0 : (∑ i,g i)=0 := by
    rw [split,hsum]
    simp [g]
  let c : {a : Fin (r+1) → ZMod d // ∑ i,a i=0} := ⟨g,hg0⟩
  refine ⟨c,hg,?_⟩
  intro a ha
  have hsum' : (∑ i ∈ S,a.val i)=∑ i ∈ S,f i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ha i (Finset.mem_erase.mp hi).1
  have h0 := a.property
  rw [split,hsum'] at h0
  have h1 := hg0
  rw [split,hsum] at h1
  have he : a.val o=g o := add_right_cancel (h0.trans h1.symm)
  apply Subtype.ext
  funext i
  change a.val i=g i
  by_cases hi : i=o
  · subst i
    exact he
  · exact (ha i hi).trans (hg i hi).symm

/-- A strong color chart gives one common checksum row for prescribed
local strip parameters at all coordinates of a phase. -/
theorem checksumRead {k r s d : ℕ}
    (cl : Fin k → Fin r → Fin s) (color : Fin s → Fin (r+1))
    (chart : ∀ x, ∃ o : Fin (r+1),
      (∀ j, color (cl x j)≠o) ∧
      (∀ c, c≠o → ∃! j, color (cl x j)=c))
    (x : Fin k) (v : Fin r → ZMod d) :
    ∃! a : {b : Fin (r+1) → ZMod d // ∑ i,b i=0},
      ∀ j, a.val (color (cl x j))=v j := by
  classical
  obtain ⟨o,ho,hcover⟩ := chart x
  let f : Fin (r+1) → ZMod d := fun c =>
    if h : c≠o then v (Classical.choose (hcover c h)) else 0
  have hf : ∀ j, f (color (cl x j))=v j := by
    intro j
    let c := color (cl x j)
    have hn : c≠o := ho j
    have h := Classical.choose_spec (hcover c hn)
    have hj : Classical.choose (hcover c hn)=j := (h.2 j rfl).symm
    change f c=v j
    unfold f
    rw [dif_pos hn,hj]
  obtain ⟨a,ha,hu⟩ := checksum o f
  refine ⟨a,fun j => (ha _ (ho j)).trans (hf j),?_⟩
  intro a' ha'
  apply hu a'
  intro c hc
  obtain ⟨j,hj,_⟩ := hcover c hc
  rw [←hj]
  exact (ha' j).trans (hf j).symm

/-- The graph-level independent-strip hypothesis yields actual
generated kernel rows sharp on every projection fiber, retaining 1.
The coordinates of each strip parameter are read simultaneously. -/
theorem stripKernel {n k r s d : ℕ}
    (e : Fin n ≃ Fin k × (Fin r → ZMod d))
    (G : Subgroup (Equiv.Perm (Fin n)))
    (cl : Fin k → Fin r → Fin s) (color : Fin s → Fin (r+1))
    (chart : ∀ x, ∃ o : Fin (r+1),
      (∀ j, color (cl x j)≠o) ∧
      (∀ c, c≠o → ∃! j, color (cl x j)=c))
    (U : Fin k → Fin r → ZMod d → Equiv.Perm (ZMod d))
    (zeroU : ∀ x j, U x j 0=1)
    (sharpU : ∀ x j z w, ∃! t, U x j t z=w)
    (indep : ∀ a : Fin s → ZMod d, ∃ g∈G, ∀ v,
      e (g v)=((e v).1,fun j => U (e v).1 j (a (cl (e v).1 j)) ((e v).2 j))) :
    ∃ P : {a : Fin (r+1) → ZMod d // ∑ i,a i=0} → Equiv.Perm (Fin n),
      (∀ i, P i∈G) ∧
      (∀ i v, (e (P i v)).1=(e v).1) ∧
      (∀ v w, (e v).1=(e w).1 → ∃! i, P i v=w) ∧
      (1 : Equiv.Perm (Fin n))∈Set.range P := by
  classical
  let C := {a : Fin (r+1) → ZMod d // ∑ i,a i=0}
  let z : C := ⟨fun _ => 0,by simp⟩
  have avail : ∀ c : C, ∃ g∈G, ∀ v,
      e (g v)=((e v).1,fun j =>
        U (e v).1 j (c.val (color (cl (e v).1 j))) ((e v).2 j)) :=
    fun c => indep (fun i => c.val (color i))
  let P : C → Equiv.Perm (Fin n) := fun c =>
    if c=z then 1 else Classical.choose (avail c)
  have hm : ∀ c, P c∈G := by
    intro c
    by_cases h : c=z
    · simp [P,h]
    · simpa only [P,if_neg h] using (Classical.choose_spec (avail c)).1
  have hp : ∀ c v, e (P c v)=((e v).1,fun j =>
      U (e v).1 j (c.val (color (cl (e v).1 j))) ((e v).2 j)) := by
    intro c v
    by_cases h : c=z
    · subst c
      have hh : P z=1 := by simp [P]
      rw [hh]
      apply Prod.ext
      · rfl
      · funext j
        change (e v).2 j=U (e v).1 j 0 ((e v).2 j)
        rw [zeroU] <;> rfl
    · simpa only [P,if_neg h] using (Classical.choose_spec (avail c)).2 v
  refine ⟨P,hm,fun i v => by rw [hp],?_,⟨z,by simp [P]⟩⟩
  intro v w hphase
  let t : Fin r → ZMod d := fun j =>
    Classical.choose (sharpU (e v).1 j ((e v).2 j) ((e w).2 j))
  have ht : ∀ j, U (e v).1 j (t j) ((e v).2 j)=(e w).2 j :=
    fun j => (Classical.choose_spec (sharpU (e v).1 j ((e v).2 j) ((e w).2 j))).1
  obtain ⟨c,hc,hu⟩ := checksumRead cl color chart (e v).1 t
  refine ⟨c,?_,?_⟩
  · apply e.injective
    rw [hp]
    apply Prod.ext
    · exact hphase
    · funext j
      change U (e v).1 j (c.val (color (cl (e v).1 j))) ((e v).2 j) = (e w).2 j
      rw [hc j]
      exact ht j
  · intro c' h
    apply hu c'
    intro j
    have hh := congrArg (fun q : Fin k × (Fin r → ZMod d) => q.2 j)
      ((hp c' v).symm.trans (congrArg e h))
    exact (Classical.choose_spec (sharpU (e v).1 j ((e v).2 j)
      ((e w).2 j))).2 _ hh

/-- Actual compatible smaller quotient lifts with prescribed rows
assemble with a simultaneous local sharp family. Each retained
product is in the generated group; no upstairs sharp family assumed. -/
theorem assembleLifted {n k : ℕ} (hn : 0<n) {I : Type*}
    (π : Fin n → Fin k) (G : Subgroup (Equiv.Perm (Fin n)))
    (A B : Equiv.Perm (Fin n))
    (P : I → Equiv.Perm (Fin n)) (pMem : ∀ i, P i∈G)
    (pProj : ∀ i x, π (P i x)=π x)
    (pSharp : ∀ x y, π x=π y → ∃! i, P i x=y)
    (pI : (1 : Equiv.Perm (Fin n))∈Set.range P)
    (Q : Fin k → Equiv.Perm (Fin k)) (qSharp : ∀ x y, ∃! j, Q j x=y)
    (L : Fin k → Equiv.Perm (Fin n)) (lm : ∀ j, L j∈G)
    (lp : ∀ j x, π (L j x)=Q j (π x))
    (li : (1 : Equiv.Perm (Fin n))∈Set.range L)
    (la : A∈Set.range L) (lb : B∈Set.range L) :
    ∃ T : Fin n → Equiv.Perm (Fin n), (∀ i, T i∈G) ∧
      (∀ x y, ∃! i, T i x=y) ∧ (1 : Equiv.Perm (Fin n))∈Set.range T ∧
      A∈Set.range T ∧ B∈Set.range T := by
  classical
  obtain ⟨jI,lI⟩ := li
  obtain ⟨jA,lA⟩ := la
  obtain ⟨jB,lB⟩ := lb
  let rows : I × Fin k → Equiv.Perm (Fin n) := fun a => P a.1*L a.2
  have sharp : ∀ x y : Fin n, ∃! a, rows a x=y := by
    intro x y
    obtain ⟨j,hj,hu⟩ := qSharp (π x) (π y)
    obtain ⟨i,hi,hiu⟩ := pSharp (L j x) y ((lp j x).trans hj)
    refine ⟨(i,j),hi,?_⟩
    rintro ⟨i',j'⟩ he
    change P i' (L j' x)=y at he
    have hh := congrArg π he
    rw [pProj,lp] at hh
    have hjj := hu j' hh
    subst j'
    exact Prod.ext (hiu _ he) rfl
  let base : Fin n := ⟨0,hn⟩
  have bij : Function.Bijective (fun a => rows a base) := by
    constructor
    · intro a b h
      obtain ⟨c,hc,hu⟩ := sharp base (rows b base)
      exact (hu a h).trans (hu b rfl).symm
    · intro y
      obtain ⟨a,ha,_⟩ := sharp base y
      exact ⟨a,ha⟩
  let index := Equiv.ofBijective _ bij
  let T : Fin n → Equiv.Perm (Fin n) := fun x => rows (index.symm x)
  have hr : ∀ i j, P i*L j∈Set.range T := by
    intro i j
    refine ⟨index (i,j),?_⟩
    change rows (index.symm (index (i,j)))=P i*L j
    rw [index.symm_apply_apply] <;> rfl
  obtain ⟨i0,hi0⟩ := pI
  refine ⟨T,fun x => G.mul_mem (pMem (index.symm x).1) (lm (index.symm x).2),?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨a,ha,hu⟩ := sharp x y
    refine ⟨index a,?_,?_⟩
    · change rows (index.symm (index a)) x=y
      rwa [index.symm_apply_apply]
    · intro b hb
      change rows (index.symm b) x=y at hb
      have h := congrArg index (hu _ hb)
      simpa only [index.apply_symm_apply] using h
  · simpa only [hi0,lI,one_mul] using hr i0 jI
  · simpa only [hi0,lA,one_mul] using hr i0 jA
  · simpa only [hi0,lB,one_mul] using hr i0 jB

end FaberR51Helpers


namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2509_13432

-- The two residuals retain all old graph premises and exclude the
-- constructively solved transport/strip branch. The split distinguishes
-- existence of a proper invariant block projection for some legal factor
-- pair from absence of such a projection for every legal factor pair.
def H1 : Prop :=
  ∀ n:ℕ,0 < n→∀ E:Fin n→Fin n→Prop,let V (F:Fin 2→Equiv.Perm (Fin n)):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u→∃! i,F i v = u); let G (F:Fin 2→Equiv.Perm (Fin n)):= Subgroup.closure (Set.range F); (∀ v,¬ E v v)→(∀ x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∀ v,{u | E v u}.ncard = 2)→(¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:Fin n ≃ ZMod m × (ZMod k→ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0→(e u).2 i = (e v).2 (i+1))→(∃ v u,E v u ∧ ¬ E u v)→(¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y)→(¬ Nat.Prime n)→(¬ (∃ F:Fin 2→Equiv.Perm (Fin n),V F ∧ ∃ k m:ℕ,0 < m ∧ ∃ e:Fin n ≃ Fin k × ZMod m,∃ (σ:Fin 3→Equiv.Perm (Fin k)) (sh:Fin 3→Fin k→ZMod m),(∀ u,Function.Injective (fun i => (σ i u,sh i u))) ∧ ∃ gen:Fin 3→Equiv.Perm (Fin n),(gen 0 = 1) ∧ (gen 1 = F 0) ∧ (gen 2 = F 1) ∧ (∀ i v,e (gen i v) = (σ i (e v).1,(e v).2+sh i (e v).1)) ∧ (∀ (σ':Equiv.Perm (Fin k)) (s:Fin k→ZMod m),∃ g ∈ G F,∀ v,e (g v) = (σ' (e v).1,(e v).2+s (e v).1))))→(¬ ∃ F:Fin 2→Equiv.Perm (Fin n),V F ∧ ∃ k r d s:ℕ,3≤k ∧ k<n ∧ 0<r ∧ 2≤d ∧ ∃ e:Fin n ≃ Fin k × (Fin r→ZMod d),∃ Q:Fin k→Equiv.Perm (Fin k),∃ L:Fin k→Equiv.Perm (Fin n),(∀ x y,∃! j,Q j x=y) ∧ (∀ j,L j∈G F) ∧ (∀ j x,(e (L j x)).1=Q j (e x).1) ∧ (1:Equiv.Perm (Fin n))∈Set.range L ∧ F 0∈Set.range L ∧ F 1∈Set.range L ∧ ∃ cl:Fin k→Fin r→Fin s,∃ color:Fin s→Fin (r+1),(∀ x,∃ o:Fin (r+1),(∀ j,color (cl x j)≠o) ∧ (∀ c,c≠o→∃! j,color (cl x j)=c)) ∧ ∃ U:Fin k→Fin r→ZMod d→Equiv.Perm (ZMod d),(∀ x j,U x j 0=1) ∧ (∀ x j z w,∃! t,U x j t z=w) ∧ (∀ a:Fin s→ZMod d,∃ g∈G F,∀ v,e (g v)=((e v).1,fun j => U (e v).1 j (a (cl (e v).1 j)) ((e v).2 j))))→(∃ F:Fin 2→Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n→Fin k,Function.Surjective π ∧ ∃ σ:Fin 2→Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x))→∃ F:Fin 2→Equiv.Perm (Fin n),V F ∧ ∃ P:Fin n→Equiv.Perm (Fin n),(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:Equiv.Perm (Fin n)) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

def H2 : Prop :=
  ∀ n:ℕ,0 < n→∀ E:Fin n→Fin n→Prop,let V (F:Fin 2→Equiv.Perm (Fin n)):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u→∃! i,F i v = u); let G (F:Fin 2→Equiv.Perm (Fin n)):= Subgroup.closure (Set.range F); (∀ v,¬ E v v)→(∀ x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∀ v,{u | E v u}.ncard = 2)→(¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:Fin n ≃ ZMod m × (ZMod k→ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0→(e u).2 i = (e v).2 (i+1))→(∃ v u,E v u ∧ ¬ E u v)→(¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y)→(¬ Nat.Prime n)→(¬ (∃ F:Fin 2→Equiv.Perm (Fin n),V F ∧ ∃ k m:ℕ,0 < m ∧ ∃ e:Fin n ≃ Fin k × ZMod m,∃ (σ:Fin 3→Equiv.Perm (Fin k)) (sh:Fin 3→Fin k→ZMod m),(∀ u,Function.Injective (fun i => (σ i u,sh i u))) ∧ ∃ gen:Fin 3→Equiv.Perm (Fin n),(gen 0 = 1) ∧ (gen 1 = F 0) ∧ (gen 2 = F 1) ∧ (∀ i v,e (gen i v) = (σ i (e v).1,(e v).2+sh i (e v).1)) ∧ (∀ (σ':Equiv.Perm (Fin k)) (s:Fin k→ZMod m),∃ g ∈ G F,∀ v,e (g v) = (σ' (e v).1,(e v).2+s (e v).1))))→(¬ ∃ F:Fin 2→Equiv.Perm (Fin n),V F ∧ ∃ k r d s:ℕ,3≤k ∧ k<n ∧ 0<r ∧ 2≤d ∧ ∃ e:Fin n ≃ Fin k × (Fin r→ZMod d),∃ Q:Fin k→Equiv.Perm (Fin k),∃ L:Fin k→Equiv.Perm (Fin n),(∀ x y,∃! j,Q j x=y) ∧ (∀ j,L j∈G F) ∧ (∀ j x,(e (L j x)).1=Q j (e x).1) ∧ (1:Equiv.Perm (Fin n))∈Set.range L ∧ F 0∈Set.range L ∧ F 1∈Set.range L ∧ ∃ cl:Fin k→Fin r→Fin s,∃ color:Fin s→Fin (r+1),(∀ x,∃ o:Fin (r+1),(∀ j,color (cl x j)≠o) ∧ (∀ c,c≠o→∃! j,color (cl x j)=c)) ∧ ∃ U:Fin k→Fin r→ZMod d→Equiv.Perm (ZMod d),(∀ x j,U x j 0=1) ∧ (∀ x j z w,∃! t,U x j t z=w) ∧ (∀ a:Fin s→ZMod d,∃ g∈G F,∀ v,e (g v)=((e v).1,fun j => U (e v).1 j (a (cl (e v).1 j)) ((e v).2 j))))→(¬ ∃ F:Fin 2→Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n→Fin k,Function.Surjective π ∧ ∃ σ:Fin 2→Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x))→∃ F:Fin 2→Equiv.Perm (Fin n),V F ∧ ∃ P:Fin n→Equiv.Perm (Fin n),(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:Equiv.Perm (Fin n)) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hnowreath
  let Good : Prop := ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v=u) ∧
      ∃ k r d s : ℕ, 3≤k ∧ k<n ∧ 0<r ∧ 2≤d ∧
      ∃ e : Fin n ≃ Fin k × (Fin r → ZMod d),
      ∃ Q : Fin k → Equiv.Perm (Fin k),
      ∃ L : Fin k → Equiv.Perm (Fin n),
        (∀ x y, ∃! j, Q j x=y) ∧
        (∀ j, L j∈Subgroup.closure (Set.range F)) ∧
        (∀ j x, (e (L j x)).1=Q j (e x).1) ∧
        (1 : Equiv.Perm (Fin n))∈Set.range L ∧
        F 0∈Set.range L ∧ F 1∈Set.range L ∧
      ∃ cl : Fin k → Fin r → Fin s,
      ∃ color : Fin s → Fin (r+1),
        (∀ x, ∃ o : Fin (r+1),
          (∀ j, color (cl x j)≠o) ∧
          (∀ c, c≠o → ∃! j, color (cl x j)=c)) ∧
      ∃ U : Fin k → Fin r → ZMod d → Equiv.Perm (ZMod d),
        (∀ x j, U x j 0=1) ∧
        (∀ x j z w, ∃! t, U x j t z=w) ∧
        (∀ a : Fin s → ZMod d, ∃ g∈Subgroup.closure (Set.range F), ∀ v,
          e (g v)=((e v).1,fun j =>
            U (e v).1 j (a (cl (e v).1 j)) ((e v).2 j)))
  let BlockFactor : Prop := ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v=u) ∧
      ∃ k : ℕ, 1<k ∧ k<n ∧
      ∃ π : Fin n → Fin k, Function.Surjective π ∧
      ∃ σ : Fin 2 → Equiv.Perm (Fin k),
        ∀ i x, π (F i x)=σ i (π x)
  by_cases hGood : Good
  · obtain ⟨F,hF1,hF2,k,r,d,s,hk,hkn,hr,hd,e,Q,L,qsharp,lm,lp,lI,lA,lB,
      cl,color,chart,U,zeroU,sharpU,indep⟩ := hGood
    let G := Subgroup.closure (Set.range F)
    obtain ⟨P,pm,pp,ps,pI⟩ :=
      FaberR51Helpers.stripKernel e G cl color chart U zeroU sharpU indep
    exact ⟨F,hF1,hF2,FaberR51Helpers.assembleLifted hn (fun x => (e x).1)
      G (F 0) (F 1) P pm pp ps pI Q qsharp L lm lp lI lA lB⟩
  · by_cases hBlock : BlockFactor
    · simpa only [and_assoc] using h1 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime (by simpa only [and_assoc] using hnowreath) (by simpa only [Good, and_assoc] using hGood) (by simpa only [BlockFactor, and_assoc] using hBlock)
    · simpa only [and_assoc] using h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime (by simpa only [and_assoc] using hnowreath) (by simpa only [Good, and_assoc] using hGood) (by simpa only [BlockFactor, and_assoc] using hBlock)

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1

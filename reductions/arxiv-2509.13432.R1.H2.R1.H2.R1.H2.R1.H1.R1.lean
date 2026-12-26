import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @TheBeems

/-! Candidate reduction: cyclic collision chart with a regular subgroup on equal-size fibers. A common regular deck group containing the difference provides sharp fiber rows, and connectivity of the quotient gives sharp quotient powers. -/
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1
open OMA.S_arxiv_2509_13432

private theorem assemble_all {α β I J : Type*} [Nonempty α]
    (π : α → β) (G : Subgroup (Equiv.Perm α))
    (P : I → Equiv.Perm α) (pm : ∀ i, P i∈G)
    (pp : ∀ i x, π (P i x)=π x)
    (ps : ∀ x y, π x=π y → ∃! i, P i x=y)
    (Q : J → Equiv.Perm β) (qs : ∀ x y, ∃! j, Q j x=y)
    (L : J → Equiv.Perm α) (lm : ∀ j,L j∈G)
    (lp : ∀ j x, π (L j x)=Q j (π x)) :
    ∃ T : α → Equiv.Perm α, (∀ i, T i∈G) ∧ (∀ x y, ∃! i, T i x=y) ∧
      Set.range T=Set.range (fun a : I×J => P a.1*L a.2) := by
  classical
  let rows : I×J → Equiv.Perm α := fun a => P a.1*L a.2
  have sharp : ∀ x y : α, ∃! a, rows a x=y := by
    intro x y
    obtain ⟨j,hj,hu⟩ := qs (π x) (π y)
    obtain ⟨i,hi,hiu⟩ := ps (L j x) y ((lp j x).trans hj)
    refine ⟨(i,j),hi,?_⟩
    rintro ⟨i',j'⟩ he
    change P i' (L j' x)=y at he
    have hh := congrArg π he
    rw [pp,lp] at hh
    have hjj := hu j' hh
    subst j'
    exact Prod.ext (hiu _ he) rfl
  let base : α := Nonempty.some inferInstance
  have bij : Function.Bijective (fun a => rows a base) := by
    constructor
    · intro a b h
      obtain ⟨c,hc,hu⟩ := sharp base (rows b base)
      exact (hu a h).trans (hu b rfl).symm
    · intro y
      obtain ⟨a,ha,_⟩ := sharp base y
      exact ⟨a,ha⟩
  let index := Equiv.ofBijective _ bij
  let T : α → Equiv.Perm α := fun x => rows (index.symm x)
  refine ⟨T,fun x => G.mul_mem (pm (index.symm x).1) (lm (index.symm x).2),?_,?_⟩
  · intro x y
    obtain ⟨a,ha,hu⟩ := sharp x y
    refine ⟨index a,?_,?_⟩
    · change rows (index.symm (index a)) x=y
      rwa [index.symm_apply_apply]
    · intro b hb
      change rows (index.symm b) x=y at hb
      have h := congrArg index (hu _ hb)
      simpa only [index.apply_symm_apply] using h
  · ext g
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨index.symm x,hx⟩
    · rintro ⟨a,ha⟩
      refine ⟨index a,?_⟩
      change rows (index.symm (index a))=g
      rw [index.symm_apply_apply]
      exact ha

private theorem orbit_of_projected_edges {α β : Type*} (E : α→α→Prop)
    (π : α→β) (q : Equiv.Perm β)
    (edge : ∀ a b,E a b → π b=π a ∨ π b=q (π a))
    {a b : α} (h : Relation.ReflTransGen E a b) :
    ∃ t : ℕ,(q^t) (π a)=π b := by
  induction h with
  | refl => exact ⟨0,by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t,ht⟩ := ih
    rcases edge b c hbc with he|he
    · exact ⟨t,ht.trans he.symm⟩
    · refine ⟨1+t,?_⟩
      rw [pow_add,pow_one,Equiv.Perm.mul_apply,ht,he]

private theorem projected_orbit_transitive {α β : Type*} (E : α→α→Prop)
    (π : α→β) (q : Equiv.Perm β) (surj : Function.Surjective π)
    (conn : ∀ a b,Relation.ReflTransGen E a b)
    (edge : ∀ a b,E a b → π b=π a ∨ π b=q (π a)) :
    ∀ x y : β,∃ t : ℕ,(q^t) x=y := by
  intro x y
  obtain ⟨a,ha⟩ := surj x
  obtain ⟨b,hb⟩ := surj y
  obtain ⟨t,ht⟩ := orbit_of_projected_edges E π q edge (conn a b)
  exact ⟨t,by simpa [ha,hb] using ht⟩

/-- Powers of a transitive permutation are a complete sharp family. -/
private theorem cyclic_sharp {β : Type*} [Fintype β] (q : Equiv.Perm β)
    (trans : ∀ x y : β,∃ t : ℕ,(q^t) x=y) :
    ∀ x y : β,∃! i : Fin (orderOf q),(q^i.val) x=y := by
  intro x y
  obtain ⟨t,ht⟩ := trans x y
  have hsc : q.SameCycle x y := ⟨(t:ℤ),by simpa using ht⟩
  obtain ⟨i,hi⟩ := hsc.exists_fin_pow_eq
  refine ⟨i,hi,?_⟩
  intro j hj
  have hpow : q^j.val=q^i.val := by
    apply Equiv.ext
    intro b
    obtain ⟨r,hr⟩ := trans x b
    rw [←hr,←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←pow_add,←pow_add]
    have h1 : q^(j.val+r)=(q^r)*(q^j.val) := by rw [←pow_add,Nat.add_comm]
    have h2 : q^(i.val+r)=(q^r)*(q^i.val) := by rw [←pow_add,Nat.add_comm]
    rw [h1,h2,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hi,hj]
  apply Fin.ext
  exact pow_injOn_Iio_orderOf j.isLt i.isLt hpow

/-- The two smallest distinct quotient rows exist when the quotient has at
least two elements and q is transitive. -/
private theorem cyclic_order_gt_one {β : Type*} [Fintype β] [Nontrivial β]
    (q : Equiv.Perm β) (trans : ∀ x y : β,∃ t : ℕ,(q^t) x=y) : 1<orderOf q := by
  have hpos : 0<orderOf q := orderOf_pos q
  by_contra hn
  have h1 : orderOf q=1 := by omega
  have hq := pow_orderOf_eq_one q
  rw [h1,pow_one] at hq
  obtain ⟨x,y,hxy⟩ := exists_pair_ne β
  obtain ⟨t,ht⟩ := trans x y
  rw [hq,one_pow] at ht
  exact hxy ht


private theorem automatic_collision {n k m : ℕ}
    (hk : 1<k) (hm : 1 < m) (E : Fin n→Fin n→Prop)
    (conn : ∀ a b,Relation.ReflTransGen E a b)
    (F : Fin 2→Equiv.Perm (Fin n)) (e : Fin n≃Fin k×Fin m)
    (labels : ∀ a b,E a b → ∃ i,F i a=b)
    (q : Equiv.Perm (Fin k))
    (proj : ∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1)
    (X Y Z : Equiv.Perm (Fin n))
    (hx : X∈Subgroup.closure (Set.range F)) (hy : Y∈Subgroup.closure (Set.range F))
    (hz : Z∈Subgroup.closure (Set.range F))
    (prescribed : ∀ g : Equiv.Perm (Fin n), g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z)
    (K : Subgroup (Equiv.Perm (Fin n))) (sub : K ≤ Subgroup.closure (Set.range F))
    (diffmem : Y*X⁻¹ ∈ K)
    (preserve : ∀ g:K,∀ x,(e (g.val x)).1=(e x).1)
    (sharp : ∀ x y,(e x).1=(e y).1 → ∃! g:K,g.val x=y)
    (orientation : ((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨
      ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))) :
    ∃ P : Fin n→Equiv.Perm (Fin n),
      (∀ i,P i∈Subgroup.closure (Set.range F)) ∧ (∀ x y,∃! i,P i x=y) ∧
      (1:Equiv.Perm (Fin n))∈Set.range P ∧ F 0∈Set.range P ∧ F 1∈Set.range P := by
  classical
  let bm : Fin m := ⟨0,by omega⟩
  letI : Nonempty (Fin n) := ⟨e.symm (⟨0,by omega⟩,bm)⟩
  letI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let G := Subgroup.closure (Set.range F)
  let π : Fin n→Fin k := fun x => (e x).1
  let D := Y*X⁻¹
  let P : K→Equiv.Perm (Fin n) := fun t => t.val
  have pm : ∀ t,P t∈G := fun t => sub t.property
  have pproj : ∀ t x,π (P t x)=π x := preserve
  have ps : ∀ x y,π x=π y → ∃! t,P t x=y := sharp
  let i0 : K := 1
  let i1 : K := ⟨D,diffmem⟩
  have p0 : P i0=1 := rfl
  have p1 : P i1=D := rfl
  have surj : Function.Surjective π := by
    intro b
    exact ⟨e.symm (b,bm),by simp [π]⟩
  have edge : ∀ a b,E a b → π b=π a ∨ π b=q (π a) := by
    intro a b hab
    obtain ⟨i,hi⟩ := labels a b hab
    rw [←hi]
    exact proj i a
  have trans := projected_orbit_transitive E π q surj conn edge
  have horder := cyclic_order_gt_one q trans
  let Q : Fin (orderOf q) → Equiv.Perm (Fin k) := fun j => q^j.val
  have qs : ∀ x y,∃! j,Q j x=y := cyclic_sharp q trans
  let j0 : Fin (orderOf q) := ⟨0,by omega⟩
  let j1 : Fin (orderOf q) := ⟨1,horder⟩
  have h01 : j0≠j1 := by
    intro h
    have hh := congrArg Fin.val h
    change 0=1 at hh
    omega
  have findU : ∃ U∈G,∀ x,π (U x)=q (π x) := by
    rcases orientation with h|h
    · exact ⟨Z,hz,h.2⟩
    · exact ⟨X,hx,h.1⟩
  obtain ⟨U,hU,hup⟩ := findU
  have powers : ∀ t : ℕ,∀ x,π ((U^t) x)=(q^t) (π x) := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hup,ih]
  have available : ∀ j : Fin (orderOf q),∃ g∈G,∀ x,π (g x)=Q j (π x) := by
    intro j
    exact ⟨U^j.val,G.pow_mem hU _,powers j.val⟩
  have hxz : ∃ jx jz : Fin (orderOf q), jx≠jz ∧
      (∀ x,π (X x)=Q jx (π x)) ∧ (∀ x,π (Z x)=Q jz (π x)) := by
    rcases orientation with h|h
    · refine ⟨j0,j1,h01,?_,?_⟩
      · intro x
        simpa [Q,j0,π] using h.1 x
      · intro x
        simpa [Q,j1,π] using h.2 x
    · refine ⟨j1,j0,Ne.symm h01,?_,?_⟩
      · intro x
        simpa [Q,j1,π] using h.1 x
      · intro x
        simpa [Q,j0,π] using h.2 x
  obtain ⟨jx,jz,hne,xp,zp⟩ := hxz
  let L : Fin (orderOf q) →Equiv.Perm (Fin n) := fun j =>
    if j=jx then X else if j=jz then Z else Classical.choose (available j)
  have lm : ∀ j,L j∈G := by
    intro j
    by_cases h : j=jx
    · simpa [L,h] using hx
    · by_cases h' : j=jz
      · simpa [L,h',Ne.symm hne] using hz
      · simpa [L,h,h'] using (Classical.choose_spec (available j)).1
  have lp : ∀ j x,π (L j x)=Q j (π x) := by
    intro j x
    by_cases h : j=jx
    · subst j
      simpa [L] using xp x
    · by_cases h' : j=jz
      · subst j
        simpa [L,h] using zp x
      · simpa [L,h,h'] using (Classical.choose_spec (available j)).2 x
  have lx : L jx=X := by simp [L]
  have lz : L jz=Z := by simp [L,Ne.symm hne]
  obtain ⟨T,tm,ts,tr⟩ := assemble_all π G P pm pproj ps Q qs L lm lp
  have tX : X∈Set.range T := by
    rw [tr]
    refine ⟨(i0,jx),?_⟩
    change P i0*L jx=X
    simp [p0,lx]
  have tY : Y∈Set.range T := by
    rw [tr]
    refine ⟨(i1,jx),?_⟩
    change P i1*L jx=Y
    rw [p1,lx]
    dsimp [D]
    simp
  have tZ : Z∈Set.range T := by
    rw [tr]
    refine ⟨(i0,jz),?_⟩
    change P i0*L jz=Z
    simp [p0,lz]
  have ht : ∀ g:Equiv.Perm (Fin n), g=1 ∨ g=F 0 ∨ g=F 1 → g∈Set.range T := by
    intro g hg
    rcases prescribed g hg with h|h|h
    · rwa [h]
    · rwa [h]
    · rwa [h]
  exact ⟨T,tm,ts,ht 1 (Or.inl rfl),ht (F 0) (Or.inr (Or.inl rfl)),ht (F 1) (Or.inr (Or.inr rfl))⟩


def H1 : Prop :=
  ∀ n:ℕ,0 < n → ∀ E:Fin n → Fin n → Prop,let V (F:Fin 2 → Equiv.Perm (Fin n)):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u → ∃! i,F i v = u); let G (F:Fin 2 → Equiv.Perm (Fin n)):= Subgroup.closure (Set.range F); (∀ v,¬ E v v) → (∀ x y,Relation.ReflTransGen E x y) → vertexTransitive E → (∀ v,{u | E v u}.ncard = 2) → (¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:Fin n ≃ ZMod m × (ZMod k → ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0 → (e u).2 i = (e v).2 (i+1)) → (∃ v u,E v u ∧ ¬ E u v) → (¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y) → (¬ Nat.Prime n) → (∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n → Fin k,Function.Surjective π ∧ ∃ σ:Fin 2 → Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x)) → let C (t:Bool):Prop:=∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:Equiv.Perm (Fin n),X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:Equiv.Perm (Fin n),g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))) ∧ (t=true → ∃ K:Subgroup (Equiv.Perm (Fin n)), K≤G F ∧ Y*X⁻¹∈K ∧ (∀ g:K,∀ x,(e (g.val x)).1=(e x).1) ∧ (∀ x y,(e x).1=(e y).1 → ∃! g:K,g.val x=y)); C false → (¬ C true) → ∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ P:Fin n → Equiv.Perm (Fin n),(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:Equiv.Perm (Fin n)) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

def H2 : Prop :=
  ∀ n:ℕ,0 < n → ∀ E:Fin n → Fin n → Prop,let V (F:Fin 2 → Equiv.Perm (Fin n)):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u → ∃! i,F i v = u); let G (F:Fin 2 → Equiv.Perm (Fin n)):= Subgroup.closure (Set.range F); (∀ v,¬ E v v) → (∀ x y,Relation.ReflTransGen E x y) → vertexTransitive E → (∀ v,{u | E v u}.ncard = 2) → (¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:Fin n ≃ ZMod m × (ZMod k → ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0 → (e u).2 i = (e v).2 (i+1)) → (∃ v u,E v u ∧ ¬ E u v) → (¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y) → (¬ Nat.Prime n) → (∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n → Fin k,Function.Surjective π ∧ ∃ σ:Fin 2 → Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x)) → let C (t:Bool):Prop:=∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:Equiv.Perm (Fin n),X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:Equiv.Perm (Fin n),g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))) ∧ (t=true → ∃ K:Subgroup (Equiv.Perm (Fin n)), K≤G F ∧ Y*X⁻¹∈K ∧ (∀ g:K,∀ x,(e (g.val x)).1=(e x).1) ∧ (∀ x y,(e x).1=(e y).1 → ∃! g:K,g.val x=y)); (¬ C false) → ∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ P:Fin n → Equiv.Perm (Fin n),(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:Equiv.Perm (Fin n)) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

theorem main : H1  →  H2  →  OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 n hn E V G hloop hconn hvt hdeg hshift hasym hneq hnprime hnowreath hnostrip hblock
  let C (t:Bool):Prop:=∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:Equiv.Perm (Fin n),X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:Equiv.Perm (Fin n),g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))) ∧ (t=true → ∃ K:Subgroup (Equiv.Perm (Fin n)), K≤G F ∧ Y*X⁻¹∈K ∧ (∀ g:K,∀ x,(e (g.val x)).1=(e x).1) ∧ (∀ x y,(e x).1=(e y).1 → ∃! g:K,g.val x=y))
  by_cases hc : C true
  · obtain ⟨F,hV,k,m,hk,hkn,hm,e,q,X,Y,Z,hX,hY,hZ,hpre,hproj,hor,htr⟩ := hc
    obtain ⟨K,hsub,hdm,hkp,hsharp⟩ := htr rfl
    have labels : ∀ a b,E a b → ∃ i,F i a=b := fun a b hab => (hV.2 a b hab).exists
    exact ⟨F,hV,automatic_collision hk hm E hconn F e labels q hproj X Y Z hX hY hZ hpre K hsub hdm hkp hsharp hor⟩
  · by_cases hb : C false
    · exact h1 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hblock hb hc
    · exact h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hblock hb

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1

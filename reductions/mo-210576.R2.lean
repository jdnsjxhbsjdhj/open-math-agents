import OMAStatements.S_mo_210576
import Mathlib

/-!
# A cut criterion for P₃-factors in subcubic graphs

Select at most one third of the vertices, and retain only edges crossing
the cut. It suffices for every component to have order divisible by three.
In fact we need only exclude closed sets of order 1 modulo 3 whose selected
vertices have no selected neighbors. The converse follows by selecting
path centers. No Hamiltonicity assumption is involved.

The matching argument works for stars of any positive number k of leaves
when each selected vertex has degree at most k+1. A minimal Hall failure
would be a closed block with precisely one excess leaf.
-/
-- Credit: @erubboli
namespace OMA.R_mo_210576_R2
open OMA.S_mo_210576 Finset SimpleGraph

/-- Find a small side whose cut components have order divisible by three.
A union of cut components is specified by closure along crossing edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    ∃ C : Finset V, 3*C.card ≤ Fintype.card V ∧
      ∀ U : Finset V, (∀ x ∈ C, ∀ y ∉ C, G.Adj x y → (x ∈ U ↔ y ∈ U)) → 3 ∣ U.card

/-- A general star assignment theorem; no connectedness requirement.
The bijection gives each center k distinct adjacent leaves. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (C : Finset V), 0 < k → (k+1)*C.card ≤ Fintype.card V →
    (∀ x ∈ C, G.degree x ≤ k+1) →
    (∀ U : Finset V, (∀ x ∈ C, ∀ y ∉ C, G.Adj x y → (x ∈ U ↔ y ∈ U)) →
      (∀ x ∈ C, x ∈ U → ∀ y ∈ C, ¬ G.Adj x y) → U.card % (k+1) ≠ 1) →
    ∃ f : ↥C × Fin k ≃ ↥(Cᶜ), ∀ a i, G.Adj a.val (f (a,i)).val

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A minimal failure of Hall with k copies of each center has exactly
one excess leaf. Removing one center and its neighbors shows that *all*
of its k+1 neighbors belong to the failed set. -/
lemma leaf_bound (k : ℕ) (C : Finset V) (pos : 0 < k) (degree : ∀ x ∈ C, G.degree x ≤ k+1)
    (guard : ∀ U : Finset V, (∀ x ∈ C, ∀ y ∉ C, G.Adj x y → (x ∈ U ↔ y ∈ U)) →
      (∀ x ∈ C, x ∈ U → ∀ y ∈ C, ¬ G.Adj x y) → U.card % (k+1) ≠ 1)
    (W : Finset V) (hw : W ⊆ Cᶜ) :
    W.card ≤ k * (C.filter fun a => ∃ x ∈ W, G.Adj a x).card := by
  let R := fun L : Finset V => C.filter fun a => ∃ x ∈ L, G.Adj a x
  let bad := univ.filter fun L : Finset V => L ⊆ Cᶜ ∧ k*(R L).card < L.card
  by_contra! fail
  have mem : W ∈ bad := mem_filter.mpr ⟨mem_univ _,hw,fail⟩
  obtain ⟨L,hL,least⟩ := exists_min_image bad Finset.card ⟨W,mem⟩
  obtain ⟨sub,deficit⟩ := (mem_filter.mp hL).2
  have mono {X Y : Finset V} (h : X ⊆ Y) : R X ⊆ R Y := by
    intro a ha
    obtain ⟨hc,x,hx,e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hc,x,h hx,e⟩
  have smaller (A : Finset V) (s : A ⊂ L) : A.card ≤ k*(R A).card := by
    by_contra! h
    exact (card_lt_card s).not_ge (least A (mem_filter.mpr ⟨mem_univ _,s.1.trans sub,h⟩))
  have exact_one : L.card = k*(R L).card+1 := by
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < L.card)
    have bound := (smaller _ (erase_ssubset hz)).trans
      (Nat.mul_le_mul_left k (card_le_card (mono (erase_subset z L))))
    have := card_erase_add_one hz
    omega
  have full (a : V) (ha : a ∈ R L) : G.neighborFinset a ⊆ L := by
    obtain ⟨hc,x,hx,e⟩ := mem_filter.mp ha
    let A := L \ G.neighborFinset a
    have strict : A ⊂ L := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,hx,fun h => (mem_sdiff.mp h).2 ((G.mem_neighborFinset _ _).mpr e)⟩
    have inc : R A ⊆ (R L).erase a := by
      intro b hb
      refine mem_erase.mpr ⟨?_,mono strict.1 hb⟩
      rintro rfl
      obtain ⟨_,z,hz,bz⟩ := mem_filter.mp hb
      exact (mem_sdiff.mp hz).2 ((G.mem_neighborFinset _ _).mpr bz)
    have low := (smaller A strict).trans (Nat.mul_le_mul_left k (card_le_card inc))
    have sum : k*((R L).erase a).card+k = k*(R L).card := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,card_erase_add_one ha]
    have left : A.card + (L ∩ G.neighborFinset a).card = L.card := card_sdiff_add_card_inter _ _
    have max := degree a hc
    rw [← G.card_neighborFinset_eq_degree] at max
    have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := L) (s₂ := G.neighborFinset a))
      (by omega)
    exact eq ▸ inter_subset_left
  let U := R L ∪ L
  have dis : Disjoint (R L) L := disjoint_left.mpr fun a ha h =>
    mem_compl.mp (sub h) (mem_filter.mp ha).1
  have selected (x : V) (hx : x ∈ C) (hu : x ∈ U) : x ∈ R L :=
    (mem_union.mp hu).resolve_right (fun h => mem_compl.mp (sub h) hx)
  have block : ∀ x ∈ C, ∀ y ∉ C, G.Adj x y → (x ∈ U ↔ y ∈ U) := by
    intro x hx y hy e
    constructor
    · exact fun h => mem_union_right _ (full x (selected x hx h) ((G.mem_neighborFinset _ _).mpr e))
    · intro h
      have my := (mem_union.mp h).resolve_left (fun h' => hy (mem_filter.mp h').1)
      exact mem_union_left _ (mem_filter.mpr ⟨hx,y,my,e⟩)
  have free : ∀ x ∈ C, x ∈ U → ∀ y ∈ C, ¬ G.Adj x y := by
    intro x hx h y hy e
    exact mem_compl.mp (sub (full x (selected x hx h) ((G.mem_neighborFinset _ _).mpr e))) hy
  apply guard U block free
  have size : U.card = 1+(k+1)*(R L).card := by
    unfold U
    rw [card_union_of_disjoint dis,exact_one]; ring
  rw [size,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1 < k+1)]

theorem stars : H2 := by
  intro V _ _ G _ k C pos size degree guard
  let choices := fun y : ↥(Cᶜ) => (univ : Finset (↥C × Fin k)).filter fun z => G.Adj z.1.val y.val
  have hall : ∀ L : Finset ↥(Cᶜ), L.card ≤ (L.biUnion choices).card := by
    intro L
    let W := L.image Subtype.val
    have sub : W ⊆ Cᶜ := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact y.prop
    let R := C.filter fun a => ∃ x ∈ W, G.Adj a x
    have eq : W.card = L.card := card_image_of_injective _ Subtype.val_injective
    have fit : W.card ≤ k*R.card := leaf_bound G k C pos degree guard W sub
    let emb : ↥R × Fin k → ↥C × Fin k := fun z =>
      (⟨z.1.val,(mem_filter.mp z.1.prop).1⟩,z.2)
    have inj : Function.Injective emb := by
      intro x y e
      exact Prod.ext (Subtype.ext (congrArg (fun z : ↥C × Fin k => z.1.val) e)) (congrArg (fun z : ↥C × Fin k => z.2) e)
    have le : (univ : Finset (↥R × Fin k)).card ≤ (L.biUnion choices).card := by
      apply card_le_card_of_injOn emb _ inj.injOn
      intro z _
      obtain ⟨_,x,hx,adj⟩ := mem_filter.mp z.1.prop
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,adj⟩⟩
    rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,mul_comm] at le
    exact eq ▸ fit.trans le
  obtain ⟨map,inj,hmap⟩ := (all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  have count : Fintype.card (↥C × Fin k) ≤ Fintype.card ↥(Cᶜ) := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_coe]
    rw [add_mul,one_mul,mul_comm k] at size
    have := card_add_card_compl C
    omega
  have bij := (Fintype.bijective_iff_injective_and_card map).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective map inj) count⟩
  let f := Equiv.ofBijective map bij
  refine ⟨f.symm,?_⟩
  intro a i
  have e : G.Adj (f (f.symm (a,i))).1.val (f.symm (a,i)).val :=
    (mem_filter.mp (hmap (f.symm (a,i)))).2
  simpa using e

omit [DecidableRel G.Adj]

/-- Recover the cut from a factor. Closed sets are unions of entire triples. -/
lemma cut_of_factor (factor : HasP3Factor G) :
    ∃ C : Finset V, 3*C.card ≤ Fintype.card V ∧
      ∀ U : Finset V, (∀ x ∈ C, ∀ y ∉ C, G.Adj x y → (x ∈ U ↔ y ∈ U)) → 3 ∣ U.card := by
  classical
  obtain ⟨T,paths,cover⟩ := factor
  let vertices := fun t : V × V × V => ({t.1,t.2.1,t.2.2} : Finset V)
  have card (t) (ht : t ∈ T) : (vertices t).card = 3 := by
    obtain ⟨ab,bc,ac⟩ := paths t ht
    simp [vertices,ab.ne,bc.ne,ac]
  have unique {x t w} (ht : t ∈ T) (hw : w ∈ T) (xt : x ∈ vertices t) (xw : x ∈ vertices w) : t=w := by
    simp only [vertices,mem_insert,mem_singleton] at xt xw
    exact (cover x).unique ⟨ht,xt⟩ ⟨hw,xw⟩
  have total (F : Finset (V × V × V)) (sub : ∀ t ∈ F, t ∈ T) :
      (F.biUnion vertices).card = 3*F.card := by
    have dis : (F : Set (V × V × V)).PairwiseDisjoint vertices := by
      intro t ht w hw diff
      exact disjoint_left.mpr (fun _ a b => diff (unique (sub t ht) (sub w hw) a b))
    rw [card_biUnion dis,sum_congr rfl (fun t ht => card t (sub t ht)),sum_const,smul_eq_mul,mul_comm]
  let A := T.toFinset
  let C := A.image (fun t => t.2.1)
  have size : 3*C.card ≤ Fintype.card V := by
    have h := total A (by simp [A])
    have c : C.card ≤ A.card := card_image_le
    have := (A.biUnion vertices).card_le_univ
    omega
  have center (t) (ht : t ∈ T) : t.2.1 ∈ C := mem_image.mpr ⟨t,by simpa [A],rfl⟩
  have leaf (t) (ht : t ∈ T) (x) (hx : x ∈ vertices t) (ne : x ≠ t.2.1) : x ∉ C := by
    intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have eq := unique ht (show w ∈ T by simpa [A] using hw) hx (by simp [vertices])
    exact ne (congrArg (fun t : V × V × V => t.2.1) eq.symm)
  refine ⟨C,size,?_⟩
  intro U closed
  let F := A.filter (fun t => t.2.1 ∈ U)
  have all (t) (ht : t ∈ T) (x) (hx : x ∈ vertices t) : t.2.1 ∈ U ↔ x ∈ U := by
    by_cases eq : x=t.2.1
    · rw [eq]
    apply closed _ (center t ht) x (leaf t ht x hx eq)
    obtain ⟨ab,bc,-⟩ := paths t ht
    simp only [vertices,mem_insert,mem_singleton] at hx
    rcases hx with rfl|h|rfl
    · exact ab.symm
    · exact (eq h).elim
    · exact bc
  have eq : F.biUnion vertices = U := by
    ext x
    constructor
    · intro h
      obtain ⟨t,ht,hx⟩ := mem_biUnion.mp h
      obtain ⟨ha,hc⟩ := mem_filter.mp ht
      exact (all t (by simpa [A] using ha) _ hx).mp hc
    · intro h
      obtain ⟨t,⟨ht,hx⟩,-⟩ := cover x
      have hv : x ∈ vertices t := by simpa [vertices] using hx
      exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨by simpa [A],(all t ht _ hv).mpr h⟩,hv⟩
  have h := total F (by intro t ht; simpa [A] using (mem_filter.mp ht).1)
  rw [eq] at h
  exact ⟨_,h⟩

lemma triples (C : Finset V) (f : ↥C × Fin 2 ≃ ↥(Cᶜ))
    (adj : ∀ a i, G.Adj a.val (f (a,i)).val) : HasP3Factor G := by
  let triple := fun a : ↥C => ((f (a,0)).val,a.val,(f (a,1)).val)
  have endpoint {a b : ↥C} {i j : Fin 2} (eq : (f (a,i)).val = (f (b,j)).val) : a=b ∧ i=j :=
    Prod.mk.inj (f.injective (Subtype.ext eq))
  have out (a : ↥C) (i : Fin 2) : (f (a,i)).val ∉ C := mem_compl.mp (f (a,i)).prop
  refine ⟨Set.range triple,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨(adj a 0).symm,adj a 1,fun h => (by decide : (0:Fin 2) ≠ 1) (endpoint h).2⟩
  · intro v
    by_cases h : v ∈ C
    · let a : ↥C := ⟨v,h⟩
      refine ⟨triple a,⟨⟨a,rfl⟩,Or.inr (Or.inl rfl)⟩,?_⟩
      rintro _ ⟨⟨b,rfl⟩,hv⟩
      change v = (f (b,0)).val ∨ v = b.val ∨ v = (f (b,1)).val at hv
      have neq (i) : v ≠ (f (b,i)).val := fun e => out _ _ (e ▸ h)
      exact congrArg triple (Subtype.ext ((hv.resolve_left (neq 0)).resolve_right (neq 1)).symm)
    · obtain ⟨⟨a,i⟩,ha⟩ := f.surjective ⟨v,mem_compl.mpr h⟩
      have e : (f (a,i)).val = v := congrArg Subtype.val ha
      refine ⟨triple a,⟨⟨a,rfl⟩,?_⟩,?_⟩
      · fin_cases i
        · exact Or.inl e.symm
        · exact Or.inr (Or.inr e.symm)
      · rintro _ ⟨⟨b,rfl⟩,hv⟩
        change v = (f (b,0)).val ∨ v = b.val ∨ v = (f (b,1)).val at hv
        rcases hv with h0|h1|h2
        · exact congrArg triple (endpoint (e.trans h0)).1.symm
        · exact (h (h1.symm ▸ b.prop)).elim
        · exact congrArg triple (endpoint (e.trans h2)).1.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_210576.main := by
  intro chooseCut assign V _ _ G _ regular connected size
  obtain ⟨C,hc,closed⟩ := chooseCut V G regular connected size
  obtain ⟨f,adj⟩ := assign V G 2 C (by decide) hc (fun x _ => (regular x).le)
    (fun U cross _ => by have := Nat.mod_eq_zero_of_dvd (closed U cross); omega)
  exact triples G C f adj

end OMA.R_mo_210576_R2

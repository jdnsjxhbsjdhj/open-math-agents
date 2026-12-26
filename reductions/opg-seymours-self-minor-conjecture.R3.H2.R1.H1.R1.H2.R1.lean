import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1

-- Reduction opg-seymours-self-minor-conjecture.R3.H2.R1.H1.R1.H2.R1 of step opg-seymours-self-minor-conjecture.R3.H2.R1.H1.R1.H2
-- Credit: @tjark

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1_H2_R1
open SimpleGraph Set
open Filter
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1.H1.R1.lean#L45-L68 (via LTS Wiki)
-- Credit: @tjark. Use the ordered version to synchronize the two comparisons.
lemma thin (R : ℕ → ℕ → Prop) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ((∀ i j, i < j → R (f i) (f j)) ∨
      ∀ i j, i < j → ¬ R (f i) (f j)) := by
  let U := (Ultrafilter.of (cofinite : Filter ℕ)).toFilter
  have select (S : ℕ → ℕ → Prop) (large : ∀ᶠ i in U, ∀ᶠ j in U, S i j) :
      ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, i < j → S (f i) (f j) := by
    let P (i : ℕ) := ∀ᶠ j in U, S i j
    let T (i j : ℕ) := i < j ∧ S i j
    have extend (s : Finset ℕ) (h : ∀ i ∈ s, P i) : ∃ j, P j ∧ ∀ i ∈ s, T i j := by
      apply (large.and ((eventually_all_finset s).mpr ?_)).exists
      intro i hi
      have far : ∀ᶠ j in cofinite, i < j := by
        rw [eventually_cofinite]
        exact (finite_Iic i).subset (fun j hj => le_of_not_gt hj)
      exact (far.filter_mono (Ultrafilter.of_le cofinite)).and (h i hi)
    obtain ⟨f,_,ht⟩ := exists_seq_of_forall_finset_exists P T extend
    exact ⟨f,fun _ _ h => (ht _ _ h).1,fun i j h => (ht i j h).2⟩
  have alt : ∀ᶠ i in U, (∀ᶠ j in U, R i j) ∨ (∀ᶠ j in U, ¬ R i j) :=
    Eventually.of_forall fun i => Ultrafilter.eventually_or.mp (Eventually.of_forall fun j => em _)
  rcases Ultrafilter.eventually_or.mp alt with h | h
  · obtain ⟨f,m,t⟩ := select R h
    exact ⟨f,m,Or.inl t⟩
  · obtain ⟨f,m,t⟩ := select (fun i j => ¬ R i j) h
    exact ⟨f,m,Or.inr t⟩

/-- Two marks on arbitrary finite pieces excluding a fixed clique minor. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (s L R : ℕ → Set V),
    (∀ i, (s i).Finite) →
    (∃ A : Set V, A.Finite ∧ ∀ j, ¬∃ B : V → Set V,
      (∀ x ∈ A, (G.induce (B x)).Connected ∧ B x ⊆ s j) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w)) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      (∀ x ∈ s i, x ∈ L i → (M x ∩ L j).Nonempty) ∧
      (∀ x ∈ s i, x ∈ R i → (M x ∩ R j).Nonempty)

/-- Large ordinary clique minors are available, but not when each branch
must meet both marks. The two witnesses may be different vertices. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (s L R : ℕ → Set V),
    (∀ i, (s i).Finite) →
    (∀ A : Set V, A.Finite → ∃ j, ∃ B : V → Set V,
      (∀ x ∈ A, (G.induce (B x)).Connected ∧ B x ⊆ s j) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w)) →
    (∃ A : Set V, A.Finite ∧ ∀ j, ¬∃ B : V → Set V,
      (∀ x ∈ A, (G.induce (B x)).Connected ∧ B x ⊆ s j) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w) ∧
      (∀ x ∈ A, (B x ∩ L j).Nonempty ∧ (B x ∩ R j).Nonempty)) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      (∀ x ∈ s i, x ∈ L i → (M x ∩ L j).Nonempty) ∧
      (∀ x ∈ s i, x ∈ R i → (M x ∩ R j).Nonempty)

lemma interior (small : H1) (large : H2)
    (V : Type) (G : SimpleGraph V) (s L R : ℕ → Set V) (fin : ∀ i, (s i).Finite) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      (∀ x ∈ s i, x ∈ L i → (M x ∩ L j).Nonempty) ∧
      (∀ x ∈ s i, x ∈ R i → (M x ∩ R j).Nonempty) := by
  classical
  let K (A : Set V) (j : ℕ) := ∃ B : V → Set V,
      (∀ x ∈ A, (G.induce (B x)).Connected ∧ B x ⊆ s j) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w)
  let D (A : Set V) (j : ℕ) := ∃ B : V → Set V,
      (∀ x ∈ A, (G.induce (B x)).Connected ∧ B x ⊆ s j) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w) ∧
      (∀ x ∈ A, (B x ∩ L j).Nonempty ∧ (B x ∩ R j).Nonempty)
  by_cases h : ∃ n, D (s 0) (n+1)
  · obtain ⟨n,M,a,b,c,d⟩ := h
    exact ⟨0,n+1,Nat.zero_lt_succ _,M,a,b,fun x hx y hy e => c _ hx _ hy e.ne,
      fun x hx _ => (d x hx).1,fun x hx _ => (d x hx).2⟩
  have rest : ∀ n, ¬D (s 0) (n+1) := fun n e => h ⟨n,e⟩
  by_cases k : ∃ A : Set V, A.Finite ∧ ∀ j : ℕ, ¬ K A (j+1)
  · obtain ⟨i,j,lt,m⟩ := small V G (fun i => s (i+1)) (fun i => L (i+1))
      (fun i => R (i+1)) (fun i => fin _) k
    exact ⟨i+1,j+1,Nat.succ_lt_succ lt,m⟩
  push Not at k
  obtain ⟨i,j,lt,m⟩ := large V G (fun i => s (i+1)) (fun i => L (i+1))
    (fun i => R (i+1)) (fun i => fin _) k ⟨_,fin 0,rest⟩
  exact ⟨i+1,j+1,Nat.succ_lt_succ lt,m⟩
theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1.H2 := by
  classical
  intro small large V G s l r hs ne _
  obtain ⟨f,mono,t⟩ := thin (fun i _ => G.Adj (l i) (r i))
  have edge (i j) : G.Adj (l (f i)) (r (f i)) → G.Adj (l (f j)) (r (f j)) := by
    intro e
    rcases t with p|p
    · exact p j (j+1) (by omega)
    exact (p i (i+1) (by omega) e).elim
  let T (i : ℕ) := {x ∈ s i | x ≠ l i ∧ x ≠ r i}
  obtain ⟨i,j,h,M,c,d,e,left,right⟩ := interior small large V G
    (fun i => T (f i)) (fun i => G.neighborSet (l (f i))) (fun i => G.neighborSet (r (f i)))
    (fun i => (hs _).1.subset (fun _ hx => hx.1))
  let a := f i
  let b := f j
  let B (x : V) := if x = l a then {l b} else if x = r a then {r b} else M x
  have L : B (l a) = {l b} := if_pos rfl
  have R : B (r a) = {r b} := (if_neg (ne a).symm).trans (if_pos rfl)
  have mid {x} (hx : x ∈ T a) : B x = M x := (if_neg hx.2.1).trans (if_neg hx.2.2)
  have cases' {x} (hx : x ∈ s a) : x = l a ∨ x = r a ∨ x ∈ T a := by
    by_cases p : x = l a
    · exact Or.inl p
    by_cases q : x = r a
    · exact Or.inr (Or.inl q)
    exact Or.inr (Or.inr ⟨hx,p,q⟩)
  have avoid {x} (hx : x ∈ T a) : l b ∉ M x ∧ r b ∉ M x :=
    ⟨fun m => ((c x hx).2 m).2.1 rfl,fun m => ((c x hx).2 m).2.2 rfl⟩
  have hit {x y} (hx : x ∈ s a) (hy : y ∈ s a) (adj : G.Adj x y) :
      ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w := by
    rcases cases' hx with rfl|rfl|p <;> rcases cases' hy with rfl|rfl|q
    · exact (G.irrefl adj).elim
    · rw [L,R]; exact ⟨_,rfl,_,rfl,edge i j adj⟩
    · obtain ⟨z,m,g⟩ := left _ q adj
      rw [L,mid q]; exact ⟨_,rfl,z,m,g⟩
    · rw [R,L]; exact ⟨_,rfl,_,rfl,(edge i j adj.symm).symm⟩
    · exact (G.irrefl adj).elim
    · obtain ⟨z,m,g⟩ := right _ q adj
      rw [R,mid q]; exact ⟨_,rfl,z,m,g⟩
    · obtain ⟨z,m,g⟩ := left _ p adj.symm
      rw [mid p,L]; exact ⟨z,m,_,rfl,Adj.symm g⟩
    · obtain ⟨z,m,g⟩ := right _ p adj.symm
      rw [mid p,R]; exact ⟨z,m,_,rfl,Adj.symm g⟩
    · rw [mid p,mid q]; exact e _ p _ q adj
  refine ⟨a,b,mono h,B,?_,?_,fun _ hx _ hy => hit hx hy,by rw [L]; rfl,by rw [R]; rfl⟩
  · intro x hx
    have go (S : Set V) (eq : B x = S) (good : (G.induce S).Connected ∧ S ⊆ s b) :
        (G.induce (B x)).Connected ∧ B x ⊆ s b := by subst S; exact good
    rcases cases' hx with rfl|rfl|p
    · exact go _ L ⟨Connected.of_subsingleton,singleton_subset_iff.mpr (hs _).2.1⟩
    · exact go _ R ⟨Connected.of_subsingleton,singleton_subset_iff.mpr (hs _).2.2⟩
    exact go _ (mid p) ⟨(c _ p).1,fun _ m => ((c _ p).2 m).1⟩
  · intro x hx y hy xy
    rcases cases' hx with rfl|rfl|p <;> rcases cases' hy with rfl|rfl|q
    · contradiction
    · rw [L,R]; exact Set.disjoint_singleton.mpr (ne b)
    · rw [L,mid q]; exact Set.disjoint_singleton_left.mpr (avoid q).1
    · rw [R,L]; exact Set.disjoint_singleton.mpr (ne b).symm
    · contradiction
    · rw [R,mid q]; exact Set.disjoint_singleton_left.mpr (avoid q).2
    · rw [mid p,L]; exact Set.disjoint_singleton_right.mpr (avoid p).1
    · rw [mid p,R]; exact Set.disjoint_singleton_right.mpr (avoid p).2
    · rw [mid p,mid q]; exact d _ p _ q xy

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1_H2_R1

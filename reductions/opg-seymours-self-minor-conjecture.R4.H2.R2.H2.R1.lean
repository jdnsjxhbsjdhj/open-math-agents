import OMAReductions.R_opg_seymours_self_minor_conjecture_R4_H2_R2

-- Reduction opg-seymours-self-minor-conjecture.R4.H2.R2.H2.R1 of step opg-seymours-self-minor-conjecture.R4.H2.R2.H2
-- Credit: @uuuuuuu33
-- Parent comparison by @a458312. The model definitions by @lzvxck come from the parent import.

/-!
# A finite comparison and a residual problem about countable graphs

The first step asks for a weight- and colour-preserving minor between
two finite connected graphs of increasing order and high feedback vertex number.
It suffices to consider sequences escaping every fixed bound on
the coloured partitions described in the first hypothesis. We can also
assume a uniform upper bound on the minimum number of common neighbours
of a pair in each piece.
The second asks for a capacity certificate on
a connected weighted core after excluding several explicit families.

The proof removes degree-one bases, counts the leaves at the remaining
bases and routes them through branch sets and unused core neighbours.
A missing switch is obtained either from such a certificate or from a
weighted self-model with a moved representative. For the latter, we use
finite pieces, a complete minor, an induced forest or a recurrent strip
with arbitrary disjoint finite attachments at its layers. We obtain a
capacity certificate directly on regularly branching regions with a
fixed graph on the children, by lengthening paths to absorb the weights.
The final argument invokes the rayless separator theorem in the import.

Only the two proposed steps are defined at file scope. Each auxiliary
lemma states its predicates locally so its obligations can be read in place.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R4_H2_R2_H2_R1

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

-- Finite pieces with large feedback number, a pair with few common
-- neighbours, and no bounded coloured partition as specified below.
def H1 : Prop :=
  ∀ (G : SimpleGraph ℕ) (w : ℕ → ℕ) (D : Type) [Finite D] (c : ℕ → D) (P : ℕ → Set ℕ),
    (∀ i, (P i).Finite) → (Pairwise fun i j => Disjoint (P i) (P j)) →
    (∀ i, (G.induce (P i)).Connected) → StrictMono (fun i => Nat.card ↥(P i)) →
    (∀ i (T : Finset ℕ), T.card ≤ i → ¬ (G.induce (P i \ (T : Set ℕ))).IsAcyclic) →
    (∃ k, ∀ i, ∃ x ∈ P i, ∃ y ∈ P i,
      {z ∈ P i | G.Adj x z ∧ G.Adj y z}.ncard ≤ k) →
    (∀ i, ¬ ∃ a : ℕ → Fin (i+2), ∀ U ⊆ P i, 1 < U.ncard →
      ∃ (d : ℕ → Fin (i+2)) (M : Fin (i+2) → Fin (i+2) → Fin (i+2) → Fin (i+2) → Prop),
        (∃ x ∈ U, ∃ y ∈ U, d x ≠ d y) ∧
        ∀ x ∈ U, ∀ y ∈ U, d x ≠ d y → (G.Adj x y ↔ M (d x) (a x) (d y) (a y))) →
    ∃ i j, i < j ∧ ∃ B : ℕ → Set ℕ,
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected ∧
        ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)

-- Residual case. Each branch may pool leaves from finitely many sites and use spare neighbours.
def H2 : Prop :=
  ∀ (G : SimpleGraph ℕ) (w : ℕ → ℕ), G.Connected →
    (∀ i, w i = 0 → ∃ a b, a ≠ b ∧ G.Adj i a ∧ G.Adj i b) →
    (∃ r : ℕ ↪ ℕ, ∀ i, G.Adj (r i) (r (i+1))) →
    (¬ ∃ (Q : Finset ℕ) (P : ℕ → Set ℕ),
      ((∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
       (Pairwise fun i j => Disjoint (P i) (P j)) ∧
       ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n) ∧ ∀ n, (P n).Finite) →
    (¬ ∃ C : ℕ → Set ℕ, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b) →
    (∀ X F : Set ℕ, X.Infinite → F.Finite →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ F) → ¬ (G.induce X).IsAcyclic) →
    (∀ (D : Type) [Finite D] [Nonempty D] (e : ℕ × D ↪ ℕ) (A : ℕ → Set ℕ) (Q : Finset ℕ),
      (∀ i, (A i).Finite) → (Pairwise fun i j => Disjoint (A i) (A j)) →
      (∀ i a j, e (i,a) ∉ A j) → (∀ q ∈ Q, q ∉ Set.range e ∧ ∀ j, q ∉ A j) →
      (∀ i x, x ∈ A i → ∀ y, G.Adj x y → y ∈ A i ∨ (∃ a, y = e (i,a)) ∨ y ∈ Q) →
      (∀ i a, G.Adj (e (i,a)) (e (i+1,a))) →
      (∀ i j a b, i+1 < j → ¬ G.Adj (e (i,a)) (e (j,b))) →
      ¬ ∃ k, ∀ i ≥ k, ∀ l : ℕ, ∃ h : ℕ, ∀ z : D × ℕ,
        z.2 ∉ Set.range e ∧ (∀ j, z.2 ∉ A j) ∧ G.Adj (e (i,z.1)) z.2 →
        ∃ j, l ≤ j ∧ j < h ∧ z.2 ∉ Set.range e ∧ (∀ m, z.2 ∉ A m) ∧ G.Adj (e (j,z.1)) z.2) →
    (¬ ∃ (D : Type) (_ : Nonempty D) (e : List D ↪ ℕ) (H : SimpleGraph D),
      ∀ a l y, G.Adj (e (a::l)) y ↔ y = e l ∨ (∃ b, y = e (b::a::l)) ∨
        (∃ b, H.Adj a b ∧ y = e (b::l)) ∨ y ∉ Set.range e ∧ G.Adj (e [a]) y) →
    ∃ (k : ℕ) (C : ℕ → Set ℕ) (T R : ℕ → Finset ℕ), IsSelfMinorModel G C ∧
      (∀ i, (↑(T i) : Set ℕ) ⊆ C i) ∧ (Pairwise fun i j => Disjoint (R i) (R j)) ∧
      (∀ i x, x ∈ R i → (∀ j, x ∉ C j) ∧ ∃ y ∈ C i, G.Adj x y) ∧
      ∀ i, w i + (if i = k then 1 else 0) ≤
        (∑ j ∈ T i, (w j + (if j = k then 0 else 1))) + (R i).card

/-!
## 1. Leaf fibres, active bases and capacity
-/

section
variable {W : Type}

-- An omitted switch witnesses a comparison against inclusion.
theorem Omit.goal {H : SimpleGraph W} {S : Set W} {u : ℕ ↪ W} {K : Set ℕ} :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Goal {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) : Prop :=
      ∃ A B : Set ℕ, ¬ A ⊆ B ∧ Models H (S ∪ u '' A) (S ∪ u '' B)
    let Omit {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) (K : Set ℕ) : Prop :=
      Models H (S ∪ u '' Set.univ) (S ∪ u '' Kᶜ)
    ∀ (_ : Omit H S u K) (_ : K.Nonempty),
    Goal H S u := by
  intro Models Goal Omit m ne
  obtain ⟨k,hk⟩ := ne
  exact ⟨Set.univ,Kᶜ,fun h => h (Set.mem_univ k) hk,m⟩

end

section
variable {W : Type}

theorem leaf_adj {H : SimpleGraph W} {x y v : W} (h : H.neighborSet x = {v}) :
    H.Adj x y ↔ y = v := by
  change y ∈ H.neighborSet x ↔ _
  rw [h,Set.mem_singleton_iff]

theorem fibre_index {H : SimpleGraph W} {U V : Set W} {p : ℕ ↪ W} {i j : ℕ} {x : W} :
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    ∀ (_ : x ∈ Fibre H U p i) (_ : x ∈ Fibre H V p j),
    i = j := by
  intro Fibre hi hj
  exact p.injective ((leaf_adj hj.2.2).mp ((leaf_adj hi.2.2).mpr rfl))

theorem connected_image (H : SimpleGraph W) (p : ℕ ↪ W) (A : Set ℕ)
    (h : ((H.comap p).induce A).Connected) : (H.induce (p '' A)).Connected := by
  let f : (H.comap p).induce A →g H.induce (p '' A) :=
    ⟨fun x => ⟨p x.val, x.val, x.property, rfl⟩,fun {_ _} e => e⟩
  apply h.map f
  rintro ⟨_,i,hi,rfl⟩
  exact ⟨⟨i,hi⟩,rfl⟩

-- Project each unnumbered leaf onto its unique base and project a walk to a walk.
theorem core_connected (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (conn : (H.induce S).Connected)
    (pin : ∀ i, p i ∈ S) (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) :
    (H.comap p).Connected := by
  let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
    {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
  classical
  have classify (x : S) : ∃ i, p i = x.val ∨ x.val ∈ Fibre H S p i := by
    by_cases hx : x.val ∈ Set.range p
    · obtain ⟨i,hi⟩ := hx
      exact ⟨i,Or.inl hi⟩
    obtain ⟨i,hi⟩ := fixed x.val x.property hx
    exact ⟨i,Or.inr ⟨x.property,hx,hi⟩⟩
  choose f hf using classify
  have atBase (i : ℕ) : f ⟨p i,pin i⟩ = i :=
    p.injective ((hf ⟨p i,pin i⟩).resolve_right (fun h => h.2.1 ⟨i,rfl⟩))
  have step (x y : S) (e : (H.induce S).Adj x y) :
      (H.comap p).Reachable (f x) (f y) := by
    change H.Adj x.val y.val at e
    rcases hf x with hx | hx <;> rcases hf y with hy | hy
    · apply Adj.reachable
      change H.Adj (p (f x)) (p (f y))
      rwa [hx,hy]
    · have eq := p.injective (hx.trans ((leaf_adj hy.2.2).mp e.symm))
      rw [eq]
    · have eq := p.injective (hy.trans ((leaf_adj hx.2.2).mp e))
      rw [eq]
    · exact (hy.2.1 ⟨f x, ((leaf_adj hx.2.2).mp e).symm⟩).elim
  have project {x y : S} (w : (H.induce S).Walk x y) :
      (H.comap p).Reachable (f x) (f y) := by
    induction w with
    | nil => exact .rfl
    | cons e _ ih => exact (step _ _ e).trans ih
  refine ⟨fun i j => ?_⟩
  obtain ⟨w⟩ := conn ⟨p i,pin i⟩ ⟨p j,pin j⟩
  simpa only [atBase] using project w

-- Lift a core model using an injection between the leaf fibres at each chosen pair of sites.
theorem liftCore (H : SimpleGraph W) (U V : Set W) (p : ℕ ↪ W) (pin : ∀ i, p i ∈ V)
    (leaf : ∀ z ∈ U, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) (C : ℕ → Set ℕ)
    (model : IsSelfMinorModel (H.comap p) C) (t : ℕ → ℕ) (port : ∀ i, t i ∈ C i) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    ∀ (_ : ∀ i, Nonempty (↥(Fibre H U p i) ↪ ↥(Fibre H V p (t i)))),
    Models H U V := by
  intro Models Fibre fits
  classical
  let F := Fibre H U p
  let e (i : ℕ) := Classical.choice (fits i)
  let M (x : W) : Set W :=
    if h : x ∈ Set.range p then p '' C h.choose
    else if g : ∃ i, x ∈ F i then {(e g.choose ⟨x,g.choose_spec⟩).val} else ∅
  have core (i : ℕ) : M (p i) = p '' C i := by
    have h : p i ∈ Set.range p := ⟨i,rfl⟩
    simp only [M,dif_pos h,p.injective h.choose_spec]
  have extra {x : W} {i : ℕ} (hx : x ∈ F i) :
      M x = {(e i ⟨x,hx⟩).val} := by
    have h : ∃ j, x ∈ F j := ⟨i,hx⟩
    have hi : h.choose = i := fibre_index h.choose_spec hx
    have same (a b : ℕ) (ab : a = b) (ha : x ∈ F a) (hb : x ∈ F b) :
        {(e a ⟨x,ha⟩).val} = ({(e b ⟨x,hb⟩).val} : Set W) := by
      subst b
      rfl
    simp only [M,dif_neg hx.2.1,dif_pos h]
    exact same _ _ hi h.choose_spec hx
  have casesU (x : W) (hx : x ∈ U) : x ∈ Set.range p ∨ ∃ i, x ∈ F i := by
    by_cases onP : x ∈ Set.range p
    · exact Or.inl onP
    obtain ⟨i,hi⟩ := leaf x hx onP
    exact Or.inr ⟨i,hx,onP,hi⟩
  have cross (i : ℕ) {x : W} {j : ℕ} (hx : x ∈ F j) : Disjoint (M (p i)) (M x) := by
    rw [core,extra hx]
    apply Set.disjoint_singleton_right.mpr
    rintro ⟨a,_,ha⟩
    exact (e j ⟨x,hx⟩).property.2.1 ⟨a,ha⟩
  have portEdge (i : ℕ) {x : W} {j : ℕ} (hx : x ∈ F j) (a : H.Adj x (p i)) :
      ∃ z ∈ M x, ∃ y ∈ M (p i), H.Adj z y := by
    have eq := p.injective ((leaf_adj hx.2.2).mp a)
    subst i
    rw [core,extra hx]
    exact ⟨_,rfl,p (t j),⟨t j,port j,rfl⟩,(leaf_adj (e j ⟨x,hx⟩).property.2.2).mpr rfl⟩
  refine ⟨M,?_,?_,?_⟩
  · intro x hx
    rcases casesU x hx with ⟨i,rfl⟩ | ⟨i,hi⟩
    · rw [core]
      refine ⟨connected_image H p _ (model.1 i),?_⟩
      rintro _ ⟨j,_,rfl⟩
      exact pin j
    · rw [extra hi]
      exact ⟨Connected.of_subsingleton,Set.singleton_subset_iff.mpr (e i ⟨x,hi⟩).property.1⟩
  · intro x hx y hy ne
    rcases casesU x hx with ⟨i,rfl⟩ | ⟨i,hi⟩ <;> rcases casesU y hy with ⟨j,rfl⟩ | ⟨j,hj⟩
    · rw [core,core]
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
      have eq := p.injective hba
      subst b
      exact Set.disjoint_left.mp (model.2.1 (fun eq => ne (congrArg p eq))) ha hb
    · exact cross i hj
    · exact (cross j hi).symm
    · rw [extra hi,extra hj]
      apply Set.disjoint_singleton.mpr
      intro eq
      have a : (e i ⟨x,hi⟩).val ∈ Fibre H V p (t j) := eq.symm ▸ (e j ⟨y,hj⟩).property
      have b := fibre_index (e i ⟨x,hi⟩).property a
      have ij : i = j := by
        by_contra d
        exact Set.disjoint_left.mp (model.2.1 d) (port i) (b.symm ▸ port j)
      subst j
      exact ne (congrArg Subtype.val ((e i).injective (Subtype.ext eq)))
  · intro x hx y hy adj
    rcases casesU x hx with ⟨i,rfl⟩ | ⟨i,hi⟩ <;> rcases casesU y hy with ⟨j,rfl⟩ | ⟨j,hj⟩
    · obtain ⟨a,ha,b,hb,hab⟩ := model.2.2 i j adj
      rw [core,core]
      exact ⟨p a,⟨a,ha,rfl⟩,p b,⟨b,hb,rfl⟩,hab⟩
    · obtain ⟨z,hz,w,hw,a⟩ := portEdge i hj adj.symm
      exact ⟨w,hw,z,hz,a.symm⟩
    · exact portEdge j hi adj
    · exact (hj.2.1 ⟨i,((leaf_adj hi.2.2).mp adj).symm⟩).elim

end

section
variable {W : Type}

theorem decorated_leaves {H : SimpleGraph W} {S : Set W} {p u : ℕ ↪ W}
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i})
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) (A : Set ℕ) :
    ∀ z ∈ S ∪ u '' A, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i} := by
  rintro z (hz | ⟨i,_,rfl⟩) off
  · exact fixed z hz off
  · exact ⟨i,(hs i).2.2⟩

theorem switch_mem {H : SimpleGraph W} {S : Set W} {p u : ℕ ↪ W}
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i}) {A : Set ℕ} {i : ℕ}
    (hi : i ∈ A) :
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    u i ∈ Fibre H (S ∪ u '' A) p i := by
  intro Fibre
  refine ⟨Or.inr ⟨i,hi,rfl⟩,?_,(hs i).2.2⟩
  rintro ⟨j,hj⟩
  exact (hs i).2.1 (hj ▸ (hs j).1)

theorem extra_switch {H : SimpleGraph W} {S : Set W} {p u : ℕ ↪ W}
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i}) {A : Set ℕ} {i : ℕ} {x : W} :
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    ∀ (_ : x ∈ Fibre H (S ∪ u '' A) p i) (_ : x ∉ Fibre H S p i),
    x = u i ∧ i ∈ A := by
  intro Fibre hx off
  rcases hx.1 with xs | ⟨j,hj,rfl⟩
  · exact (off ⟨xs,hx.2⟩).elim
  have eq := fibre_index hx (switch_mem hs hj)
  subst j
  exact ⟨rfl,hj⟩

theorem extend_fibre {H : SimpleGraph W} {S : Set W} {p u : ℕ ↪ W}
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i}) {A B : Set ℕ} {i j : ℕ}
    (send : i ∈ A → j ∈ B) :
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    ∀ (_ : ↥(Fibre H S p i) ↪ ↥(Fibre H S p j)),
    Nonempty (↥(Fibre H (S ∪ u '' A) p i) ↪ ↥(Fibre H (S ∪ u '' B) p j)) := by
  intro Fibre f
  classical
  let X := Fibre H (S ∪ u '' A) p i
  let g (x : X) := if h : x.val ∈ Fibre H S p i then (f ⟨x,h⟩).val else u j
  have lands (x : X) : g x ∈ Fibre H (S ∪ u '' B) p j := by
    by_cases h : x.val ∈ Fibre H S p i
    · rw [show g x = _ from dif_pos h]
      exact ⟨Or.inl (f ⟨x,h⟩).property.1,(f ⟨x,h⟩).property.2⟩
    · rw [show g x = _ from dif_neg h]
      exact switch_mem hs (send (extra_switch hs x.property h).2)
  have inj : Function.Injective g := by
    intro x y h
    by_cases hx : x.val ∈ Fibre H S p i <;> by_cases hy : y.val ∈ Fibre H S p i
    · simp only [g,dif_pos hx,dif_pos hy] at h
      exact Subtype.ext (congrArg (fun z : ↥(Fibre H S p i) => z.val) (f.injective (Subtype.ext h)))
    · simp only [g,dif_pos hx,dif_neg hy] at h
      exact ((hs j).2.1 (h ▸ (f ⟨x,hx⟩).property.1)).elim
    · simp only [g,dif_neg hx,dif_pos hy] at h
      exact ((hs j).2.1 (h.symm ▸ (f ⟨y,hy⟩).property.1)).elim
    · exact Subtype.ext ((extra_switch hs x.property hx).1.trans
        (extra_switch hs y.property hy).1.symm)
  exact ⟨⟨fun x => ⟨g x,lands x⟩, fun _ _ h => inj (congrArg Subtype.val h)⟩⟩

-- One countably infinite fibre absorbs its own optional leaf.
theorem infiniteFibre [Countable W] (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W)
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i})
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) (k : ℕ) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Omit {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) (K : Set ℕ) : Prop :=
      Models H (S ∪ u '' Set.univ) (S ∪ u '' Kᶜ)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    ∀ (_ : (Fibre H S p k).Infinite),
    Omit H S u {k} := by
  intro Models Omit Fibre inf
  have m : IsSelfMinorModel (H.comap p) (fun i => {i}) :=
    ⟨fun _ => Connected.of_subsingleton,fun _ _ ne => Set.disjoint_singleton.mpr ne,
      fun i j e => ⟨i,rfl,j,rfl,e⟩⟩
  refine liftCore H _ _ p (fun i => Or.inl (hs i).1) (decorated_leaves hs fixed Set.univ)
    _ m id (fun _ => rfl) ?_
  intro i
  by_cases eq : i = k
  · subst i
    have emb : Fibre H S p k ⊆ Fibre H (S ∪ u '' {k}ᶜ) p k :=
      fun _ hx => ⟨Or.inl hx.1,hx.2⟩
    obtain ⟨e⟩ := nonempty_embedding_nat ↥(Fibre H (S ∪ u '' Set.univ) p k)
    exact ⟨(e.trans (inf.natEmbedding _)).trans (Set.embeddingOfSubset _ _ emb)⟩
  · exact extend_fibre hs (fun _ => eq) (Function.Embedding.refl _)

theorem weightedLift (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W)
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i})
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
      Nat.card ↥(Fibre H S p i)
    ∀ (_ : ∀ i, (Fibre H S p i).Finite) (C : ℕ → Set ℕ) (t : ℕ → ℕ)
      (_ : IsSelfMinorModel (H.comap p) C)
      (_ : ∀ i, t i ∈ C i ∧ weight H S p i ≤ weight H S p (t i)) (A B : Set ℕ)
      (_ : Set.MapsTo t A B),
    Models H (S ∪ u '' A) (S ∪ u '' B) := by
  intro Models Fibre weight fin C t m ports A B maps
  classical
  refine liftCore H _ _ p (fun i => Or.inl (hs i).1) (decorated_leaves hs fixed A)
    C m t (fun i => (ports i).1) ?_
  intro i
  let := (fin i).fintype
  let := (fin (t i)).fintype
  have le := (ports i).2
  unfold weight at le
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact extend_fibre hs (fun h => maps h) f

-- A representative t k different from k allows the comparison of {k} with {t k}.
theorem moves_goal (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W)
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i})
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Goal {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) : Prop :=
      ∃ A B : Set ℕ, ¬ A ⊆ B ∧ Models H (S ∪ u '' A) (S ∪ u '' B)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let Moves (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, t k ≠ k
    let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
      Nat.card ↥(Fibre H S p i)
    ∀ (_ : ∀ i, (Fibre H S p i).Finite) (_ : Moves (H.comap p) (weight H S p)),
    Goal H S u := by
  intro Models Goal Fibre Moves weight fin move
  obtain ⟨C,t,m,ports,k,moved⟩ := move
  refine ⟨{k},{t k},fun h => moved (Set.mem_singleton_iff.mp (h (Set.mem_singleton k))).symm,
    weightedLift H S p u hs fixed fin C t m ports _ _ ?_⟩
  rintro i (rfl : i = k)
  exact Set.mem_singleton _

end

section

-- Use a different branch of a countable complete minor for every decorated vertex.
theorem cliqueOmit {W : Type} [Countable W] (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W) (hs : ∀ i, p i ∈ S) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Omit {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) (K : Set ℕ) : Prop :=
      Models H (S ∪ u '' Set.univ) (S ∪ u '' Kᶜ)
    let HasCliqueMinor (G : SimpleGraph ℕ) : Prop :=
      ∃ C : ℕ → Set ℕ, (∀ i, (G.induce (C i)).Connected) ∧
        (Pairwise fun i j => Disjoint (C i) (C j)) ∧
        ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b
    ∀ (_ : HasCliqueMinor (H.comap p)),
    Omit H S u Set.univ := by
  intro Models Omit HasCliqueMinor cl
  obtain ⟨C,hc,sep,edges⟩ := cl
  obtain ⟨e⟩ := nonempty_embedding_nat W
  refine ⟨fun x => p '' C (e x), ?_, ?_, ?_⟩
  · intro x _
    refine ⟨connected_image H p _ (hc _),?_⟩
    rintro _ ⟨i,_,rfl⟩
    exact Or.inl (hs i)
  · intro x _ y _ ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    have ij := p.injective eq
    subst j
    exact Set.disjoint_left.mp (sep (e.injective.ne ne)) hi hj
  · intro x _ y _ adj
    obtain ⟨a,ha,b,hb,h⟩ := edges (e x) (e y) (e.injective.ne adj.ne)
    exact ⟨p a,⟨a,ha,rfl⟩,p b,⟨b,hb,rfl⟩,h⟩

end

section
variable {W : Type} {H : SimpleGraph W} {S U V : Set W} {p : ℕ ↪ W}

theorem light_unique {x y z : W} :
    let Heavy {W : Type} (H : SimpleGraph W) (U : Set W) (x : W) : Prop :=
      ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ H.Adj x y ∧ H.Adj x z
    ∀ (_ : ¬ Heavy H U x) (_ : y ∈ U) (_ : z ∈ U) (_ : H.Adj x y) (_ : H.Adj x z),
    y = z := by
  intro Heavy light hy hz ey ez
  exact Classical.byContradiction fun ne => light ⟨y,hy,z,hz,ne,ey,ez⟩

theorem pair_exit (conn : (H.induce S).Connected) (pin : ∀ i, p i ∈ S)
    {x : W} (hx : x ∈ S) (y : W) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ (H.Adj x z ∨ H.Adj y z) := by
  by_contra! h
  have walk {v w : S} (q : (H.induce S).Walk v w) :
      v.val = x ∨ v.val = y → w.val = x ∨ w.val = y := by
    induction q with
    | nil => exact id
    | @cons a b _ e _ ih =>
      intro ha
      apply ih
      by_contra! off
      have no := h b.val b.property off.1 off.2
      change H.Adj a.val b.val at e
      rcases ha with ex|ey
      · exact no.1 (ex ▸ e)
      · exact no.2 (ey ▸ e)
  have bound (n : ℕ) : p n = x ∨ p n = y :=
    walk (conn ⟨x,hx⟩ ⟨p n,pin n⟩).some (Or.inl rfl)
  have d01 := p.injective.ne (show (0:ℕ) ≠ 1 by decide)
  have d02 := p.injective.ne (show (0:ℕ) ≠ 2 by decide)
  have d12 := p.injective.ne (show (1:ℕ) ≠ 2 by decide)
  rcases bound 0 with h0|h0 <;> rcases bound 1 with h1|h1 <;> rcases bound 2 with h2|h2 <;>
    first | exact d01 (h0.trans h1.symm) | exact d02 (h0.trans h2.symm) | exact d12 (h1.trans h2.symm)

-- Connectedness and three distinct bases rule out an isolated edge in the core.
theorem light_has_heavy (conn : (H.induce S).Connected) (pin : ∀ i, p i ∈ S) (sub : S ⊆ U)
    (leaves : ∀ x ∈ U, x ∉ Set.range p → ∃ i, H.neighborSet x = {p i}) {x : W} (hx : x ∈ U) :
    let Heavy {W : Type} (H : SimpleGraph W) (U : Set W) (x : W) : Prop :=
      ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ H.Adj x y ∧ H.Adj x z
    ∀ (_ : ¬ Heavy H U x),
    ∃ y ∈ U, H.Adj x y ∧ Heavy H U y := by
  intro Heavy light
  have adj : ∃ y ∈ U, H.Adj x y := by
    by_cases onP : x ∈ Set.range p
    · obtain ⟨i,rfl⟩ := onP
      obtain ⟨y,hy,_,_,e⟩ := pair_exit conn pin (pin i) (p i)
      exact ⟨y,sub hy,e.elim id id⟩
    · obtain ⟨i,e⟩ := leaves x hx onP
      exact ⟨p i,sub (pin i),(leaf_adj e).mpr rfl⟩
  obtain ⟨y,hy,e⟩ := adj
  have exit : ∃ z ∈ S, z ≠ x ∧ (H.Adj x z ∨ H.Adj y z) ∧ z ≠ y := by
    by_cases xs : x ∈ S
    · obtain ⟨z,hz,nx,ny,a⟩ := pair_exit conn pin xs y
      exact ⟨z,hz,nx,a,ny⟩
    · have off : x ∉ Set.range p := fun ⟨i,hi⟩ => xs (hi ▸ pin i)
      obtain ⟨i,hi⟩ := leaves x hx off
      have ys : y ∈ S := (leaf_adj hi).mp e ▸ pin i
      obtain ⟨z,hz,ny,nx,a⟩ := pair_exit conn pin ys x
      exact ⟨z,hz,nx,a.symm,ny⟩
  obtain ⟨z,hz,nx,a,ny⟩ := exit
  have yz : H.Adj y z := a.resolve_left fun edge =>
    ny (light_unique light (sub hz) hy edge e)
  exact ⟨y,hy,e,x,hx,z,sub hz,nx.symm,e.symm,yz⟩

end

section
variable {W : Type}

-- Realize an assignment of distinct eligible slots by singleton branches for the leaves.
theorem slotLift (H : SimpleGraph W) (U V : Set W) (p : ℕ ↪ W) (pin : ∀ i, p i ∈ V)
    (leaf : ∀ z ∈ U, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) (C : ℕ → Set ℕ)
    (model : IsSelfMinorModel (H.comap p) C) (D : ℕ → Set W) (sub : ∀ i, D i ⊆ V)
    (apart : Pairwise fun i j => Disjoint (D i) (D j))
    (free : ∀ i j, Disjoint (D i) (p '' C j))
    (touch : ∀ i x, x ∈ D i → ∃ a ∈ C i, H.Adj x (p a)) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    ∀ (_ : ∀ i, Nonempty (↥(Fibre H U p i) ↪ ↥(D i))),
    Models H U V := by
  intro Models Fibre fits
  classical
  let F := Fibre H U p
  let e (i : ℕ) := Classical.choice (fits i)
  let M (x : W) : Set W :=
    if h : x ∈ Set.range p then p '' C h.choose
    else if g : ∃ i, x ∈ F i then {(e g.choose ⟨x,g.choose_spec⟩).val} else ∅
  have core (i : ℕ) : M (p i) = p '' C i := by
    have h : p i ∈ Set.range p := ⟨i,rfl⟩
    simp only [M,dif_pos h,p.injective h.choose_spec]
  have extra {x : W} {i : ℕ} (hx : x ∈ F i) :
      M x = {(e i ⟨x,hx⟩).val} := by
    have h : ∃ j, x ∈ F j := ⟨i,hx⟩
    have hi : h.choose = i := fibre_index h.choose_spec hx
    have same (a b : ℕ) (ab : a = b) (ha : x ∈ F a) (hb : x ∈ F b) :
        {(e a ⟨x,ha⟩).val} = ({(e b ⟨x,hb⟩).val} : Set W) := by
      subst b
      rfl
    simp only [M,dif_neg hx.2.1,dif_pos h]
    exact same _ _ hi h.choose_spec hx
  have casesU (x : W) (hx : x ∈ U) : x ∈ Set.range p ∨ ∃ i, x ∈ F i := by
    by_cases onP : x ∈ Set.range p
    · exact Or.inl onP
    obtain ⟨i,hi⟩ := leaf x hx onP
    exact Or.inr ⟨i,hx,onP,hi⟩
  have cross (i : ℕ) {x : W} {j : ℕ} (hx : x ∈ F j) : Disjoint (M (p i)) (M x) := by
    rw [core,extra hx]
    apply Set.disjoint_singleton_right.mpr
    exact fun h => Set.disjoint_left.mp (free j i) (e j ⟨x,hx⟩).property h
  have portEdge (i : ℕ) {x : W} {j : ℕ} (hx : x ∈ F j) (a : H.Adj x (p i)) :
      ∃ z ∈ M x, ∃ y ∈ M (p i), H.Adj z y := by
    have eq := p.injective ((leaf_adj hx.2.2).mp a)
    subst i
    rw [core,extra hx]
    obtain ⟨k,hk,edge⟩ := touch j _ (e j ⟨x,hx⟩).property
    exact ⟨_,rfl,p k,⟨k,hk,rfl⟩,edge⟩
  refine ⟨M,?_,?_,?_⟩
  · intro x hx
    rcases casesU x hx with ⟨i,rfl⟩ | ⟨i,hi⟩
    · rw [core]
      refine ⟨connected_image H p _ (model.1 i),?_⟩
      rintro _ ⟨j,_,rfl⟩
      exact pin j
    · rw [extra hi]
      exact ⟨Connected.of_subsingleton,Set.singleton_subset_iff.mpr (sub i (e i ⟨x,hi⟩).property)⟩
  · intro x hx y hy ne
    rcases casesU x hx with ⟨i,rfl⟩ | ⟨i,hi⟩ <;> rcases casesU y hy with ⟨j,rfl⟩ | ⟨j,hj⟩
    · rw [core,core]
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
      have eq := p.injective hba
      subst b
      exact Set.disjoint_left.mp (model.2.1 (fun eq => ne (congrArg p eq))) ha hb
    · exact cross i hj
    · exact (cross j hi).symm
    · rw [extra hi,extra hj]
      apply Set.disjoint_singleton.mpr
      intro eq
      have ij : i = j := by
        by_contra d
        exact Set.disjoint_left.mp (apart d) (e i ⟨x,hi⟩).property (eq.symm ▸ (e j ⟨y,hj⟩).property)
      subst j
      exact ne (congrArg Subtype.val ((e i).injective (Subtype.ext eq)))
  · intro x hx y hy adj
    rcases casesU x hx with ⟨i,rfl⟩ | ⟨i,hi⟩ <;> rcases casesU y hy with ⟨j,rfl⟩ | ⟨j,hj⟩
    · obtain ⟨a,ha,b,hb,hab⟩ := model.2.2 i j adj
      rw [core,core]
      exact ⟨p a,⟨a,ha,rfl⟩,p b,⟨b,hb,rfl⟩,hab⟩
    · obtain ⟨z,hz,w,hw,a⟩ := portEdge i hj adj.symm
      exact ⟨w,hw,z,hz,a.symm⟩
    · exact portEdge j hi adj
    · exact (hj.2.1 ⟨i,((leaf_adj hi.2.2).mp adj).symm⟩).elim

end

section
variable {W : Type} {H : SimpleGraph W} {S : Set W} {p u : ℕ ↪ W}

theorem decoratedCount (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i}) :
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
      Nat.card ↥(Fibre H S p i)
    ∀ (_ : ∀ i, (Fibre H S p i).Finite) (A : Set ℕ) [DecidablePred (· ∈ A)] (i : ℕ),
    (Fibre H (S ∪ u '' A) p i).Finite ∧
    (Fibre H (S ∪ u '' A) p i).ncard = weight H S p i + (if i ∈ A then 1 else 0) := by
  intro Fibre weight fin A _ i
  have incl : Fibre H S p i ⊆ Fibre H (S ∪ u '' A) p i :=
    fun _ hx => ⟨Or.inl hx.1,hx.2⟩
  by_cases hi : i ∈ A
  · have eq : Fibre H (S ∪ u '' A) p i = insert (u i) (Fibre H S p i) := by
      ext x
      constructor
      · intro h
        by_cases hx : x ∈ Fibre H S p i
        · exact Or.inr hx
        exact Or.inl (extra_switch hs h hx).1
      · rintro (rfl|h)
        · exact switch_mem hs hi
        · exact incl h
    have off : u i ∉ Fibre H S p i := fun h => (hs i).2.1 h.1
    rw [eq,if_pos hi]
    exact ⟨(fin i).insert _,Set.ncard_insert_of_notMem off (fin i)⟩
  · have eq : Fibre H (S ∪ u '' A) p i = Fibre H S p i := by
      refine Set.Subset.antisymm ?_ incl
      intro x hx
      by_contra h
      exact hi (extra_switch hs hx h).2
    rw [eq,if_neg hi,add_zero]
    exact ⟨fin i,rfl⟩

theorem poolCount (H : SimpleGraph W) (V : Set W) (p : ℕ ↪ W) :
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let Pool {W : Type} (H : SimpleGraph W) (V : Set W) (p : ℕ ↪ W) (T : Finset ℕ) : Set W :=
      {x | ∃ j ∈ T, x ∈ Fibre H V p j}
    ∀ (_ : ∀ i, (Fibre H V p i).Finite) (T : Finset ℕ),
    (Pool H V p T).Finite ∧ (Pool H V p T).ncard = ∑ j ∈ T, (Fibre H V p j).ncard := by
  intro Fibre Pool fin T
  induction T using Finset.induction_on with
  | empty => simp [Pool]
  | @insert a T off ih =>
    have eq : Pool H V p (insert a T) = Fibre H V p a ∪ Pool H V p T := by
      ext x
      simp [Pool,or_and_right,exists_or]
    have dis : Disjoint (Fibre H V p a) (Pool H V p T) := by
      apply Set.disjoint_left.mpr
      rintro x hx ⟨j,hj,h⟩
      exact off ((fibre_index hx h).symm ▸ hj)
    rw [eq,Set.ncard_union_eq dis (fin a) ih.1,Finset.sum_insert off,ih.2]
    exact ⟨(fin a).union ih.1,rfl⟩

theorem poolExtra (H : SimpleGraph W) (V : Set W) (p : ℕ ↪ W) :
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let Pool {W : Type} (H : SimpleGraph W) (V : Set W) (p : ℕ ↪ W) (T : Finset ℕ) : Set W :=
      {x | ∃ j ∈ T, x ∈ Fibre H V p j}
    ∀ (_ : ∀ i, (Fibre H V p i).Finite) (T R : Finset ℕ),
    (Pool H V p T ∪ p '' (R : Set ℕ)).Finite ∧
    (Pool H V p T ∪ p '' (R : Set ℕ)).ncard = (∑ j ∈ T, (Fibre H V p j).ncard) + R.card := by
  intro Fibre Pool fin T R
  have dj : Disjoint (Pool H V p T) (p '' (R : Set ℕ)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨j,_,h⟩ ⟨a,_,ha⟩
    exact h.2.1 ⟨a,ha⟩
  obtain ⟨f,e⟩ := poolCount H V p fin T
  have g := R.finite_toSet.image p
  refine ⟨f.union g,?_⟩
  rw [Set.ncard_union_eq dj f g,e,Set.ncard_image_of_injective _ p.injective,Set.ncard_coe_finset]

theorem embed_of_ncard {A B : Set W} (a : A.Finite) (b : B.Finite) (h : A.ncard ≤ B.ncard) :
    Nonempty (↥A ↪ ↥B) := by
  let := a.fintype
  let := b.fintype
  change Nat.card ↥A ≤ Nat.card ↥B at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  exact Function.Embedding.nonempty_of_card_le h

end

section
variable {W : Type}

open scoped Classical

-- Count disjoint pools and spare core vertices, then choose separate injections into the pools.
theorem capacityLift (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W)
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i})
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
      Nat.card ↥(Fibre H S p i)
    let Capacity (G : SimpleGraph ℕ) (w : ℕ → ℕ) (A B : Set ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (T R : ℕ → Finset ℕ), IsSelfMinorModel G C ∧
        (∀ i, (↑(T i) : Set ℕ) ⊆ C i) ∧
        (Pairwise fun i j => Disjoint (R i) (R j)) ∧
        (∀ i x, x ∈ R i → (∀ j, x ∉ C j) ∧ ∃ y ∈ C i, G.Adj x y) ∧
        ∀ i, w i + (if i ∈ A then 1 else 0) ≤
          (∑ j ∈ T i, (w j + (if j ∈ B then 1 else 0))) + (R i).card
    ∀ (_ : ∀ i, (Fibre H S p i).Finite) (A B : Set ℕ) (_ : Capacity (H.comap p) (weight H S p) A B),
    Models H (S ∪ u '' A) (S ∪ u '' B) := by
  intro Models Fibre weight Capacity fin A B h
  let Pool {W : Type} (H : SimpleGraph W) (V : Set W) (p : ℕ ↪ W) (T : Finset ℕ) : Set W :=
    {x | ∃ j ∈ T, x ∈ Fibre H V p j}
  classical
  obtain ⟨C,T,R,m,sub,apart,free,budget⟩ := h
  let V := S ∪ u '' B
  let D (i : ℕ) := Pool H V p (T i) ∪ p '' (R i : Set ℕ)
  have away {i x} (hx : x ∈ Pool H V p (T i)) : x ∉ Set.range p := by
    obtain ⟨j,_,h⟩ := hx
    exact h.2.1
  have dest (j) : (Fibre H V p j).Finite := (decoratedCount hs fin B j).1
  refine slotLift H _ V p (fun i => Or.inl (hs i).1) (decorated_leaves hs fixed A)
    C m D ?_ ?_ ?_ ?_ ?_
  · rintro i x (⟨j,_,h⟩|⟨j,_,rfl⟩)
    · exact h.1
    · exact Or.inl (hs _).1
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro x (hx|⟨a,ha,rfl⟩) (hy|⟨b,hb,eq⟩)
    · obtain ⟨a,ha,hx⟩ := hx
      obtain ⟨b,hb,hy⟩ := hy
      have same := fibre_index hx hy
      subst b
      exact Set.disjoint_left.mp (m.2.1 ne) (sub i ha) (sub j hb)
    · exact away hx ⟨b,eq⟩
    · exact away hy ⟨a,rfl⟩
    · exact Finset.disjoint_left.mp (apart ne) ha (p.injective eq ▸ hb)
  · intro i j
    apply Set.disjoint_left.mpr
    rintro x (hx|⟨a,ha,rfl⟩) ⟨b,hb,eq⟩
    · exact away hx ⟨b,eq⟩
    · exact (free i a ha).1 j (p.injective eq ▸ hb)
  · rintro i x (⟨a,ha,hx⟩|⟨a,ha,rfl⟩)
    · exact ⟨a,sub i ha,(leaf_adj hx.2.2).mpr rfl⟩
    · exact (free i a ha).2
  · intro i
    obtain ⟨fd,count⟩ := poolExtra H V p dest (T i) (R i)
    obtain ⟨fs,src⟩ := decoratedCount hs fin A i
    apply embed_of_ncard fs fd
    rw [src,count]
    have target (j : ℕ) : (Fibre H V p j).ncard = weight H S p j +
        (if j ∈ B then 1 else 0) := (decoratedCount hs fin B j).2
    refine le_trans (budget i) ?_
    apply le_of_eq
    exact congrArg (· + (R i).card) (Finset.sum_congr rfl fun j _ => (target j).symm)

-- Keep just switch k at source and allow all switches except k in the target.
theorem routeGoal (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W)
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i})
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Goal {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) : Prop :=
      ∃ A B : Set ℕ, ¬ A ⊆ B ∧ Models H (S ∪ u '' A) (S ∪ u '' B)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
      Nat.card ↥(Fibre H S p i)
    let Capacity (G : SimpleGraph ℕ) (w : ℕ → ℕ) (A B : Set ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (T R : ℕ → Finset ℕ), IsSelfMinorModel G C ∧
        (∀ i, (↑(T i) : Set ℕ) ⊆ C i) ∧
        (Pairwise fun i j => Disjoint (R i) (R j)) ∧
        (∀ i x, x ∈ R i → (∀ j, x ∉ C j) ∧ ∃ y ∈ C i, G.Adj x y) ∧
        ∀ i, w i + (if i ∈ A then 1 else 0) ≤
          (∑ j ∈ T i, (w j + (if j ∈ B then 1 else 0))) + (R i).card
    let CanRoute (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ k : ℕ, Capacity G w {k} {k}ᶜ
    ∀ (_ : ∀ i, (Fibre H S p i).Finite) (_ : CanRoute (H.comap p) (weight H S p)),
    Goal H S u := by
  intro Models Goal Fibre weight Capacity CanRoute fin h
  obtain ⟨k,cap⟩ := h
  exact ⟨{k},{k}ᶜ,fun h => h (Set.mem_singleton k) (Set.mem_singleton k),
    capacityLift H S p u hs fixed fin _ _ cap⟩

end

section

-- At an active base of weight zero, both neighbours must themselves be bases.
theorem rich_of_active {W : Type} {H : SimpleGraph W} {S : Set W} {p : ℕ ↪ W}
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) :
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
      Nat.card ↥(Fibre H S p i)
    let Heavy {W : Type} (H : SimpleGraph W) (U : Set W) (x : W) : Prop :=
      ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ H.Adj x y ∧ H.Adj x z
    let Rich (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∀ i, w i = 0 → ∃ a b, a ≠ b ∧ G.Adj i a ∧ G.Adj i b
    ∀ (_ : ∀ i, Heavy H S (p i)) (_ : ∀ i, (Fibre H S p i).Finite),
    Rich (H.comap p) (weight H S p) := by
  intro Fibre weight Heavy Rich active fin i zero
  have core (x) (hx : x ∈ S) (edge : H.Adj (p i) x) : x ∈ Set.range p := by
    by_contra off
    obtain ⟨j,hj⟩ := fixed x hx off
    have eq := p.injective ((leaf_adj hj).mp edge.symm)
    subst j
    have ne : (Fibre H S p i).Nonempty := ⟨x,hx,off,hj⟩
    have pos := (Set.ncard_pos (fin i)).mpr ne
    exact pos.ne' zero
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := active i
  obtain ⟨a,rfl⟩ := core _ hx ex
  obtain ⟨b,rfl⟩ := core _ hy ey
  exact ⟨a,b,fun eq => ne (congrArg p eq),ex,ey⟩

end

/-!
## 2. Recurrent intervals, moving attachments and finite-width strips
-/

section
variable {X V : Type}

-- Credit: @SeokhunEom
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/opg-seymours-self-minor-conjecture.R2.H2.R2.lean#L64-L79 (via LTS Wiki)
-- The vertices of a nonempty interval along a rail induce a connected graph.
theorem railInterval {V : Type} (G : SimpleGraph V) (r : ℕ → V)
    (rail : ∀ n, G.Adj (r n) (r (n+1))) {l h : ℕ} (nonempty : l < h) :
    (G.induce (r '' Set.Ico l h)).Connected := by
  let S := r '' Set.Ico l h
  let x (i : ℕ) (lo : l ≤ i) (hi : i < h) : S := ⟨r i,i,⟨lo,hi⟩,rfl⟩
  have path (i : ℕ) (lo : l ≤ i) (hi : i < h) :
      (G.induce S).Reachable (x l le_rfl nonempty) (x i lo hi) := by
    induction i, lo using Nat.le_induction with
    | base => exact .rfl
    | succ i hlo ih =>
      have step : (G.induce S).Adj (x i hlo (by omega)) (x (i+1) (by omega) hi) := rail i
      exact (ih (by omega)).trans step.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨x l le_rfl nonempty, ?_⟩
  rintro ⟨_, i, hi, rfl⟩
  exact path i hi.1 hi.2

-- Adapted from ray_interval_model in R2.H2.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/opg-seymours-self-minor-conjecture.R2.H2.R1.lean#L242-L349 (via LTS Wiki)
-- Contract consecutive intervals. Exterior adjacencies may be witnessed anywhere in the block.
theorem realize {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) (b : ℕ → ℕ) :
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let Schedule {X : Type} (E : ℕ → X → Prop) (b : ℕ → ℕ) : Prop :=
      b 0 = 0 ∧ StrictMono b ∧ (∃ n, b n + 1 < b (n+1)) ∧
        ∀ i, Covers E i (b i) (b (i+1))
    let Exterior {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (i : ℕ) (x : V) : Prop :=
      x ∉ Set.range r ∧ G.Adj (r i) x
    let Blocks {V : Type} (r : ℕ ↪ V) (b : ℕ → ℕ) (B : V → Set V) : Prop :=
      (∀ i, B (r i) = r '' Set.Ico (b i) (b (i+1))) ∧
      ∀ x, x ∉ Set.range r → B x = {x}
    ∀ (_ : Schedule (Exterior G r) b),
    ∃ B, Blocks r b B ∧ IsSelfMinorModel G B ∧ IsProperModel G B := by
  intro Covers Schedule Exterior Blocks sched
  obtain ⟨_, mono, ⟨a, gap⟩, rep⟩ := sched
  have grow (i : ℕ) : b i < b (i+1) := mono (Nat.lt_succ_self i)
  classical
  let S (i : ℕ) := r '' Set.Ico (b i) (b (i+1))
  let B (v : V) : Set V := if hv : v ∈ Set.range r then S hv.choose else {v}
  have onRay (i : ℕ) : B (r i) = S i := by
    have h : r i ∈ Set.range r := ⟨i,rfl⟩
    simp only [B, dif_pos h, r.injective h.choose_spec]
  have offRay {v : V} (h : v ∉ Set.range r) : B v = {v} := dif_neg h
  have mem {i j : ℕ} (lo : b i ≤ j) (hi : j < b (i+1)) : r j ∈ S i :=
    ⟨j,⟨lo,hi⟩,rfl⟩
  have inRange {v : V} {i : ℕ} (h : v ∈ S i) : v ∈ Set.range r := by
    obtain ⟨j,_,hj⟩ := h
    exact ⟨j,hj⟩
  have dis {i j : ℕ} (ij : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨u,⟨_,uu⟩,rfl⟩ ⟨v,⟨vv,_⟩,eq⟩
    have same := r.injective eq
    have bound := mono.monotone (show i+1 ≤ j by omega)
    omega
  have consecutive (i : ℕ) : ∃ x ∈ S i, ∃ y ∈ S (i+1), G.Adj x y := by
    let t := b (i+1)-1
    have hi := grow i
    have hj := grow (i+1)
    have next : t+1 = b (i+1) := by dsimp [t]; omega
    exact ⟨r t,mem (by omega) (by omega),r (b (i+1)),mem le_rfl (by omega),
      by simpa only [next] using ray t⟩
  have indices {i j : ℕ} (ij : i < j) (edge : G.Adj (r i) (r j)) : j=i+1 := by
    by_contra h
    exact induced i j (by omega) edge
  have ext (i : ℕ) {v : V} (off : v ∉ Set.range r) (edge : G.Adj (r i) v) :
      ∃ x ∈ S i, G.Adj x v := by
    obtain ⟨j,lo,hi,hj⟩ := rep i v ⟨off,edge⟩
    exact ⟨r j,mem lo hi,hj.2⟩
  refine ⟨B,⟨onRay, fun v hv => offRay hv⟩,⟨?_,?_,?_⟩,?_⟩
  · intro v
    by_cases hv : v ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      rw [onRay]
      exact railInterval G r ray (mono (Nat.lt_succ_self i))
    · rw [offRay hv]
      exact Connected.of_subsingleton
  · intro v w ne
    by_cases hv : v ∈ Set.range r <;> by_cases hw : w ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨j,rfl⟩ := hw
      rw [onRay,onRay]
      rcases lt_trichotomy i j with less|equal|greater
      · exact dis less
      · exact (ne (congrArg r equal)).elim
      · exact (dis greater).symm
    · obtain ⟨i,rfl⟩ := hv
      rw [onRay,offRay hw]
      exact Set.disjoint_singleton_right.mpr (fun h => hw (inRange h))
    · obtain ⟨j,rfl⟩ := hw
      rw [offRay hv,onRay]
      exact Set.disjoint_singleton_left.mpr (fun h => hv (inRange h))
    · rw [offRay hv,offRay hw]
      exact Set.disjoint_singleton.mpr ne
  · intro v w edge
    by_cases hv : v ∈ Set.range r <;> by_cases hw : w ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨j,rfl⟩ := hw
      rw [onRay,onRay]
      rcases lt_trichotomy i j with less|equal|greater
      · rw [indices less edge]
        exact consecutive i
      · subst j
        exact (G.loopless.irrefl _ edge).elim
      · rw [indices greater edge.symm]
        obtain ⟨x,hx,y,hy,e⟩ := consecutive j
        exact ⟨y,hy,x,hx,e.symm⟩
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨x,hx,e⟩ := ext i hw edge
      rw [onRay,offRay hw]
      exact ⟨x,hx,w,rfl,e⟩
    · obtain ⟨j,rfl⟩ := hw
      obtain ⟨y,hy,e⟩ := ext j hv edge.symm
      rw [offRay hv,onRay]
      exact ⟨v,rfl,y,hy,e.symm⟩
    · rw [offRay hv,offRay hw]
      exact ⟨v,rfl,w,rfl,edge⟩
  · right; left
    refine ⟨r a,r (b a),?_,r (b a+1),?_,fun h => by have := r.injective h; omega⟩
    · rw [onRay]
      exact mem le_rfl (grow a)
    · rw [onRay]
      exact mem (Nat.le_succ _) gap

theorem noLast {E : ℕ → X → Prop} :
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    let NoLateLast (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ x, E i x → ∃ j, i < j ∧ E j x
    ∀ (_ : TailCover E),
    NoLateLast E := by
  intro Covers TailCover NoLateLast h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i hi x hx => ?_⟩
  obtain ⟨t, ht⟩ := hk i hi (i+1)
  obtain ⟨j, hj, _, he⟩ := ht x hx
  exact ⟨j, hj, he⟩

theorem finiteRows {E : ℕ → X → Prop} (f : ∀ i, {x | E i x}.Finite) :
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    let NoLateLast (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ x, E i x → ∃ j, i < j ∧ E j x
    TailCover E ↔ NoLateLast E := by
  intro Covers TailCover NoLateLast
  refine ⟨noLast, ?_⟩
  rintro ⟨k,hk⟩
  refine ⟨k, fun i hi l => ?_⟩
  have far (x : X) (hx : E i x) : ∃ j, l ≤ j ∧ E j x := by
    suffices ∃ j, max i l ≤ j ∧ E j x by
      obtain ⟨j,hj,e⟩ := this
      exact ⟨j,(le_max_right _ _).trans hj,e⟩
    induction l with
    | zero => exact ⟨i,max_le le_rfl (Nat.zero_le _),hx⟩
    | succ n ih =>
      obtain ⟨j, hj, e⟩ := ih
      obtain ⟨t, ht, he⟩ := hk j (by omega) x e
      exact ⟨t,by omega,he⟩
  have bound (s : Set X) (fin : s.Finite) :
      ∃ h, ∀ x ∈ s, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x := by
    induction s, fin using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x s _ _ ih =>
      obtain ⟨h, hh⟩ := ih
      by_cases ex : E i x
      · obtain ⟨j, jl, e⟩ := far x ex
        refine ⟨max h (j+1), fun y hy ey => ?_⟩
        rcases Set.mem_insert_iff.mp hy with rfl | hys
        · exact ⟨j, jl, by omega, e⟩
        obtain ⟨m, ml, mh, em⟩ := hh y hys ey
        exact ⟨m,ml,by omega,em⟩
      · refine ⟨h, fun y hy ey => ?_⟩
        rcases Set.mem_insert_iff.mp hy with rfl | hys
        · exact (ex ey).elim
        exact hh y hys ey
  obtain ⟨h, hh⟩ := bound _ (f i)
  exact ⟨h, fun x hx => hh x hx hx⟩

-- Credit: AlAntonov and @i-qedaudit for the cofinality arguments.
-- Source: submitted/6845a2578468290c928b.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/opg-seymours-self-minor-conjecture.R3.H2.R1.lean#L63-L75 (via LTS Wiki)
-- A relation with a good pair on every subsequence has arbitrarily late matches for every late index.
theorem cofinal {F : ℕ → ℕ → Prop} :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    ∀ (_ : GoodPairs F),
    ∃ k, ∀ i ≥ k, ∀ l, ∃ j ≥ l, F i j := by
  intro GoodPairs good
  classical
  by_contra! bad
  choose a ha bound hb using bad
  let t : ℕ → ℕ := Nat.rec 0 (fun _ n => max (a n + 1) (bound n))
  have dominates (n : ℕ) : a (t n) + 1 ≤ t (n+1) ∧ bound (t n) ≤ t (n+1) :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  have inc : StrictMono (fun n => a (t n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact lt_of_lt_of_le (show a (t n) < t (n+1) from (dominates n).1) (ha _)
  obtain ⟨i,j,ij,h⟩ := good _ inc
  have boundLE : bound (t i) ≤ a (t j) :=
    ((dominates i).2.trans (ha _)).trans (inc.monotone (Nat.succ_le_of_lt ij))
  exact hb (t i) _ boundLE h

theorem hubs (E : ℕ → V → Prop) (P : Set V) (fin : P.Finite) :
    ∃ k, ∀ i ≥ k, ∀ x ∈ P, E i x → ∃ j > i, E j x := by
  classical
  induction P, fin using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x P _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases last : ∃ a, E a x ∧ ∀ j > a, ¬ E j x
    · obtain ⟨a,_,hx⟩ := last
      refine ⟨max k (a+1), fun i hi y hy e => ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hp
      · exact (hx i (by omega) e).elim
      exact hk i (by omega) y hp e
    · refine ⟨k, fun i hi y hy e => ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hp
      · by_contra hn
        exact last ⟨i,e,fun j hj h => hn ⟨j,hj,h⟩⟩
      exact hk i hi y hp e

end

section
variable {X V : Type}

-- Adapted from RayIntervals by @uuuuuuu33.
-- Source: https://wiki.lefttosolve.com/api/lemmas/71b7474d82b1fc179c2f (via LTS Wiki)
-- Keep the finite prefix and reserve gaps in the tail while meeting every exterior request.
theorem sparseSchedule {E : ℕ → X → Prop} {F : ℕ → ℕ → Prop} (fix : ∀ i, F i i) :
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    let Schedule {X : Type} (E : ℕ → X → Prop) (b : ℕ → ℕ) : Prop :=
      b 0 = 0 ∧ StrictMono b ∧ (∃ n, b n + 1 < b (n+1)) ∧
        ∀ i, Covers E i (b i) (b (i+1))
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    ∀ (_ : GoodPairs F) (_ : TailCover E),
    ∃ k, ∀ L : ℕ, ∃ b t : ℕ → ℕ, Schedule E b ∧ StrictMono t ∧
      ∀ i, b i ≤ t i ∧ t i < b (i+1) ∧ F i (t i) ∧
        (i < k → t i = i) ∧ (k ≤ i → L ≤ t i ∧ t i + 1 < b (i+1)) := by
  intro Covers TailCover Schedule GoodPairs good h
  classical
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := cofinal good
  let p := max k m
  refine ⟨p, fun L => ?_⟩
  have windows (i l : ℕ) : ∃ u, l + 2 ≤ u ∧
      (p ≤ i → Covers E i l u ∧ ∃ j, l ≤ j ∧ j < u ∧ F i j ∧
        (i < p → j = i) ∧ (p ≤ i → L ≤ j ∧ j + 1 < u)) := by
    by_cases hi : p ≤ i
    · obtain ⟨v,hv⟩ := hk i ((le_max_left _ _).trans hi) l
      obtain ⟨j,hj,fit⟩ := hm i ((le_max_right _ _).trans hi) (max l L)
      refine ⟨max v (j+2), by omega, fun _ => ⟨?_, j,by omega,by omega,fit,
        by omega, fun _ => ⟨by omega,by omega⟩⟩⟩
      intro x hx
      obtain ⟨y,lo,up,e⟩ := hv x hx
      exact ⟨y,lo,by omega,e⟩
    · exact ⟨l+2, le_rfl, fun hpi => (hi hpi).elim⟩
  choose f hf using windows
  let b : ℕ → ℕ := Nat.rec 0 (fun i l => if p ≤ i then f i l else l+1)
  have step (i : ℕ) : b (i+1) = if p ≤ i then f i (b i) else b i + 1 := rfl
  have init (i : ℕ) (hi : i ≤ p) : b i = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step, if_neg (by omega), ih (by omega)]
  have all (i : ℕ) : Covers E i (b i) (b (i+1)) ∧
      ∃ j, b i ≤ j ∧ j < b (i+1) ∧ F i j ∧
        (i < p → j = i) ∧ (p ≤ i → L ≤ j ∧ j + 1 < b (i+1)) := by
    by_cases hi : p ≤ i
    · rw [step, if_pos hi]
      exact (hf i (b i)).2 hi
    · rw [init i (by omega), init (i+1) (by omega)]
      exact ⟨fun x hx => ⟨i,le_rfl,Nat.lt_succ_self _,hx⟩, i,le_rfl,Nat.lt_succ_self _,fix i,
        fun _ => rfl, fun bad => (hi bad).elim⟩
  choose t ht using fun i => (all i).2
  have mono : StrictMono b := strictMono_nat_of_lt_succ
    (fun i => (ht i).1.trans_lt (ht i).2.1)
  have gap : b p + 1 < b (p+1) := by
    rw [step, if_pos le_rfl]
    exact (hf p (b p)).1
  exact ⟨b,t,⟨rfl,mono,⟨p,gap⟩,fun i => (all i).1⟩,
    strictMono_nat_of_lt_succ (fun i => (ht i).2.1.trans_le (ht (i+1)).1), ht⟩

theorem carriesSelf (G : SimpleGraph V) (r : ℕ ↪ V) (A : ℕ → Set V) (w : V → ℕ) (i : ℕ) :
    let Stationary {V : Type} (A : ℕ → Set V) (x : V) : Prop := ∀ i, x ∉ A i
    let Transfer {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (A : ℕ → Set V)
        (i j : ℕ) (T : V → Set V) : Prop :=
      (∀ x ∈ A i, T x ⊆ A j) ∧
      (∀ x ∈ A i, (G.induce (T x)).Connected) ∧
      (∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → Disjoint (T x) (T y)) ∧
      (∀ x ∈ A i, ∀ y ∈ A i, G.Adj x y → ∃ u ∈ T x, ∃ v ∈ T y, G.Adj u v) ∧
      (∀ x ∈ A i, G.Adj x (r i) → ∃ u ∈ T x, G.Adj u (r j)) ∧
      (∀ x ∈ A i, ∀ y, Stationary A y → y ∉ Set.range r →
        G.Adj x y → ∃ u ∈ T x, G.Adj u y)
    let Carries {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (A : ℕ → Set V) (w : V → ℕ) (i j : ℕ) : Prop :=
      w (r i) ≤ w (r j) ∧
      ∃ T, Transfer G r A i j T ∧ ∀ x ∈ A i, ∃ y ∈ T x, w x ≤ w y
    Carries G r A w i i := by
  intro Stationary Transfer Carries
  refine ⟨le_rfl,fun x => {x},?_,fun _ _ => ⟨_,rfl,le_rfl⟩⟩
  exact ⟨fun _ hx => Set.singleton_subset_iff.mpr hx,
    fun _ _ => Connected.of_subsingleton,
    fun _ _ _ _ ne => Set.disjoint_singleton.mpr ne,
    fun x _ y _ e => ⟨x,rfl,y,rfl,e⟩,
    fun x _ e => ⟨x,rfl,e⟩,
    fun x _ _ _ _ e => ⟨x,rfl,e⟩⟩

-- Move the attachments with their roots. All six conditions of a transfer are stated explicitly.
theorem sparseMixedModel {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (A : ℕ → Set V)
    (apart : Pairwise fun i j => Disjoint (A i) (A j)) :
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    let Exterior {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (i : ℕ) (x : V) : Prop :=
      x ∉ Set.range r ∧ G.Adj (r i) x
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let Stationary {V : Type} (A : ℕ → Set V) (x : V) : Prop := ∀ i, x ∉ A i
    let Skeleton {V : Type} (G : SimpleGraph V) (A : ℕ → Set V) : SimpleGraph V := {
      Adj x y := G.Adj x y ∧ Stationary A x ∧ Stationary A y
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    let Transfer {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (A : ℕ → Set V)
        (i j : ℕ) (T : V → Set V) : Prop :=
      (∀ x ∈ A i, T x ⊆ A j) ∧
      (∀ x ∈ A i, (G.induce (T x)).Connected) ∧
      (∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → Disjoint (T x) (T y)) ∧
      (∀ x ∈ A i, ∀ y ∈ A i, G.Adj x y → ∃ u ∈ T x, ∃ v ∈ T y, G.Adj u v) ∧
      (∀ x ∈ A i, G.Adj x (r i) → ∃ u ∈ T x, G.Adj u (r j)) ∧
      (∀ x ∈ A i, ∀ y, Stationary A y → y ∉ Set.range r →
        G.Adj x y → ∃ u ∈ T x, G.Adj u y)
    let Carries {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (A : ℕ → Set V) (w : V → ℕ) (i j : ℕ) : Prop :=
      w (r i) ≤ w (r j) ∧
      ∃ T, Transfer G r A i j T ∧ ∀ x ∈ A i, ∃ y ∈ T x, w x ≤ w y
    ∀ (_ : ∀ i, Stationary A (r i)) (_ : ∀ i, G.Adj (r i) (r (i+1)))
      (_ : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))
      (_ : ∀ i x, x ∈ A i → ∀ j, G.Adj x (r j) → i = j)
      (_ : ∀ i x, x ∈ A i → ∀ j y, y ∈ A j → G.Adj x y → i = j)
      (_ : TailCover (Exterior (Skeleton G A) r)) (w : V → ℕ) (_ : GoodPairs (Carries G r A w))
      (D : Set V) (_ : ∀ i, r i ∈ D) (_ : ∀ i, A i ⊆ D),
    ∃ k, ∀ L : ℕ, ∃ B, IsSelfMinorModel G B ∧ (∀ x ∈ D, B x ⊆ D) ∧
      (∀ j, k ≤ j → j < L → ∀ x, Disjoint (B x) (A j)) ∧
      (∀ n : ℕ, ∃ j ≥ n, (∀ x, Disjoint (B x) (A j)) ∧
        ∀ x, ∃ y ∈ B x, w x ≤ w y ∧ y ≠ r j) := by
  intro Covers TailCover Exterior GoodPairs Stationary Skeleton Transfer Carries roots ray induced attach split tail w good D railIn pieceIn
  classical
  obtain ⟨k,sch⟩ := sparseSchedule (carriesSelf G r A w) good tail
  refine ⟨k, fun L => ?_⟩
  obtain ⟨b,t,hb,ht,marks⟩ := sch L
  have hray (i : ℕ) : (Skeleton G A).Adj (r i) (r (i+1)) :=
    ⟨ray i,roots _,roots _⟩
  obtain ⟨C,hC,cm,_⟩ := realize (Skeleton G A) r hray
    (fun i j hij edge => induced i j hij edge.1) b hb
  have motions (i : ℕ) : ∃ T, Transfer G r A i (t i) T ∧
      ∀ x ∈ A i, ∃ y ∈ T x, w x ≤ w y := (marks i).2.2.1.2
  choose T tr wt using motions
  have ports (i : ℕ) : r (t i) ∈ C (r i) := by
    rw [hC.1]
    exact ⟨t i, ⟨(marks i).1, (marks i).2.1⟩, rfl⟩
  have uniq {i j : ℕ} {x : V} (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) hi hj
  let B (x : V) : Set V := if h : ∃ i, x ∈ A i then T h.choose x else C x
  have fixed {x : V} (hx : Stationary A x) : B x = C x := by
    exact dif_neg (fun ⟨i,hi⟩ => hx i hi)
  have mobile {x : V} {i : ℕ} (hx : x ∈ A i) : B x = T i x := by
    have h : ∃ j, x ∈ A j := ⟨i,hx⟩
    simp only [B, dif_pos h, uniq h.choose_spec hx]
  have parts (x : V) : Stationary A x ∨ ∃ i, x ∈ A i := by
    by_cases h : ∃ i, x ∈ A i
    · exact Or.inr h
    exact Or.inl fun i hi => h ⟨i,hi⟩
  have stays {x u : V} (hx : Stationary A x) (hu : u ∈ C x) : Stationary A u := by
    by_cases h : x ∈ Set.range r
    · obtain ⟨i,rfl⟩ := h
      rw [hC.1] at hu
      obtain ⟨j,_,rfl⟩ := hu
      exact roots j
    rw [hC.2 x h] at hu
    rwa [Set.mem_singleton_iff.mp hu]
  have crossDis {x y : V} {i : ℕ} (hx : x ∈ A i) (hy : Stationary A y) :
      Disjoint (B x) (B y) := by
    rw [mobile hx, fixed hy]
    exact Set.disjoint_left.mpr fun _ hu hv => stays hy hv (t i) ((tr i).1 x hx hu)
  have crossEdge {x y : V} {i : ℕ} (hx : x ∈ A i) (hy : Stationary A y)
      (edge : G.Adj x y) : ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v := by
    rw [mobile hx, fixed hy]
    by_cases h : y ∈ Set.range r
    · obtain ⟨j,rfl⟩ := h
      have ij := attach i x hx j edge
      subst j
      obtain ⟨u,hu,e⟩ := (tr i).2.2.2.2.1 x hx edge
      exact ⟨u,hu,_,ports i,e⟩
    obtain ⟨u,hu,e⟩ := (tr i).2.2.2.2.2 x hx y hy h edge
    exact ⟨u,hu,y,by rw [hC.2 y h]; rfl,e⟩
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · intro x
    rcases parts x with hx | ⟨i,hx⟩
    · rw [fixed hx]
      have le : (Skeleton G A).induce (C x) ≤ G.induce (C x) := fun _ _ e => e.1
      exact (cm.1 x).mono le
    · rw [mobile hx]
      exact (tr i).2.1 x hx
  · intro x y ne
    rcases parts x with hx | ⟨i,hx⟩ <;> rcases parts y with hy | ⟨j,hy⟩
    · rw [fixed hx, fixed hy]
      exact cm.2.1 ne
    · exact (crossDis hy hx).symm
    · exact crossDis hx hy
    · rw [mobile hx, mobile hy]
      by_cases eq : i = j
      · subst j
        exact (tr i).2.2.1 x hx y hy ne
      exact (apart (ht.injective.ne eq)).mono ((tr i).1 x hx) ((tr j).1 y hy)
  · intro x y edge
    rcases parts x with hx | ⟨i,hx⟩ <;> rcases parts y with hy | ⟨j,hy⟩
    · rw [fixed hx, fixed hy]
      obtain ⟨u,hu,v,hv,e⟩ := cm.2.2 x y ⟨edge,hx,hy⟩
      exact ⟨u,hu,v,hv,e.1⟩
    · obtain ⟨v,hv,u,hu,e⟩ := crossEdge hy hx edge.symm
      exact ⟨u,hu,v,hv,e.symm⟩
    · exact crossEdge hx hy edge
    · have eq := split i x hx j y hy edge
      subst j
      rw [mobile hx, mobile hy]
      exact (tr i).2.2.2.1 x hx y hy edge
  · have avoid (j : ℕ) (hj : ∀ i, t i ≠ j) (x : V) : Disjoint (B x) (A j) := by
      rcases parts x with hx | ⟨i,hx⟩
      · rw [fixed hx]
        exact Set.disjoint_left.mpr fun _ hu => stays hx hu j
      · rw [mobile hx]
        exact (apart (hj i)).mono ((tr i).1 x hx) Set.Subset.rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x hD y hy
      rcases parts x with hx | ⟨i,hx⟩
      · rw [fixed hx] at hy
        by_cases onR : x ∈ Set.range r
        · obtain ⟨i,rfl⟩ := onR
          rw [hC.1] at hy
          obtain ⟨j,_,rfl⟩ := hy
          exact railIn j
        rw [hC.2 x onR] at hy
        exact (Set.mem_singleton_iff.mp hy).symm ▸ hD
      · rw [mobile hx] at hy
        exact pieceIn (t i) ((tr i).1 x hx hy)
    · intro j hj lo
      apply avoid
      intro i
      rcases lt_or_ge i k with early | late
      · have := (marks i).2.2.2.1 early
        omega
      · have := ((marks i).2.2.2.2 late).1
        omega
    · intro n
      let a := max k n
      have ha : k ≤ a := le_max_left _ _
      have hn : n ≤ t a := (le_max_right k n).trans (ht.id_le a)
      have gap := ((marks a).2.2.2.2 ha).2
      have free (i : ℕ) : t i ≠ t a + 1 := by
        rcases le_or_gt i a with low | high
        · have := ht.monotone low
          omega
        · have step := (marks (a+1)).1
          have := ht.monotone (show a + 1 ≤ i by omega)
          omega
      refine ⟨t a + 1, by omega, avoid _ free, fun x => ?_⟩
      rcases parts x with hx | ⟨i,hx⟩
      · rw [fixed hx]
        by_cases onR : x ∈ Set.range r
        · obtain ⟨i,rfl⟩ := onR
          exact ⟨r (t i),ports i,(marks i).2.2.1.1,r.injective.ne (free i)⟩
        rw [hC.2 x onR]
        exact ⟨x,rfl,le_rfl,fun eq => onR ⟨_,eq.symm⟩⟩
      · rw [mobile hx]
        obtain ⟨y,hy,le⟩ := wt i x hx
        refine ⟨y,hy,le,fun eq => ?_⟩
        have mem := (tr i).1 x hx hy
        rw [eq] at mem
        exact roots _ _ mem

end

section
variable {W : Type}

theorem tail_of_finite_boundary {E : ℕ → W → Prop} (P : Set W) (fin : P.Finite) (N : ℕ) (bd : ∀ i ≥ N, ∀ x, E i x → x ∈ P) :
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    TailCover E := by
  intro Covers TailCover
  let R (i : ℕ) (x : W) := E i x ∧ x ∈ P
  have rows (i : ℕ) : {x | R i x}.Finite := fin.subset (fun _ h => h.2)
  obtain ⟨m,hm⟩ := hubs R P fin
  have cov : TailCover R := (finiteRows rows).mpr
    ⟨m, fun i hi x hx => hm i hi x hx.2 hx⟩
  obtain ⟨k,hk⟩ := cov
  refine ⟨max N k, fun i hi l => ?_⟩
  obtain ⟨h,hh⟩ := hk i (by omega) l
  refine ⟨h,fun x hx => ?_⟩
  obtain ⟨j,lo,up,e,_⟩ := hh x ⟨hx,bd i (by omega) x hx⟩
  exact ⟨j,lo,up,e⟩

end

section

theorem constantSubseq {α : Type} [Finite α] (f : ℕ → α) :
    ∃ s : ℕ ↪o ℕ, ∀ i, f (s i) = f (s 0) := by
  obtain ⟨s,same | bad⟩ := exists_increasing_or_nonincreasing_subseq' (· = ·) f
  · refine ⟨s,fun i => ?_⟩
    induction i with
    | zero => rfl
    | succ i ih => exact (same i).symm.trans ih
  · have inj : Function.Injective (fun i => f (s i)) := by
      intro i j eq
      rcases lt_trichotomy i j with lt | he | gt
      · exact (bad i j lt eq).elim
      · exact he
      · exact (bad j i gt eq.symm).elim
    have := Finite.of_injective _ inj
    exact (not_finite ℕ).elim

end

section
variable {X D K : Type}

-- Choose the right endpoint as representative to preserve edges across consecutive levels.
theorem cutSchedule {E : ℕ → X → Prop} {F : ℕ → ℕ → Prop} (fix : ∀ i, F i i) :
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    let Schedule {X : Type} (E : ℕ → X → Prop) (b : ℕ → ℕ) : Prop :=
      b 0 = 0 ∧ StrictMono b ∧ (∃ n, b n + 1 < b (n+1)) ∧
        ∀ i, Covers E i (b i) (b (i+1))
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    ∀ (_ : GoodPairs F) (_ : TailCover E),
    ∃ k, ∀ L : ℕ, ∃ b t : ℕ → ℕ, Schedule E b ∧
      (∀ i, b i ≤ t i ∧ t i + 1 = b (i+1) ∧ F i (t i)) ∧
      Set.Ico k L ⊆ (Set.range t)ᶜ ∧ (Set.range t)ᶜ.Infinite := by
  intro Covers TailCover Schedule GoodPairs good h
  classical
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := cofinal good
  let p := max k m
  refine ⟨p,fun L => ?_⟩
  have windows (i l : ℕ) : ∃ j, l < j ∧ L ≤ j ∧
      (p ≤ i → Covers E i l (j+1) ∧ F i j) := by
    by_cases hi : p ≤ i
    · obtain ⟨v,hv⟩ := hk i ((le_max_left _ _).trans hi) l
      obtain ⟨j,hj,fit⟩ := hm i ((le_max_right _ _).trans hi) (max v (max (l+1) L))
      refine ⟨j,by omega,by omega,fun _ => ⟨?_,fit⟩⟩
      intro x hx
      obtain ⟨y,lo,up,e⟩ := hv x hx
      exact ⟨y,lo,by omega,e⟩
    · exact ⟨max (l+1) L,by omega,by omega,fun hpi => (hi hpi).elim⟩
  choose f gt lb ok using windows
  let b : ℕ → ℕ := Nat.rec 0 (fun i l => if p ≤ i then f i l + 1 else l+1)
  let t (i : ℕ) := if p ≤ i then f i (b i) else b i
  have step (i : ℕ) : t i + 1 = b (i+1) := by
    change t i + 1 = if p ≤ i then f i (b i) + 1 else b i + 1
    unfold t
    split <;> rfl
  have init (i : ℕ) (hi : i ≤ p) : b i = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← step, show t i = b i from if_neg (by omega), ih (by omega)]
  have lo (i : ℕ) : b i ≤ t i := by
    unfold t
    split
    · exact (gt _ _).le
    · exact le_rfl
  have mono : StrictMono b := strictMono_nat_of_lt_succ (fun i => by
    rw [← step]
    exact Nat.lt_succ_of_le (lo i))
  have gap (i : ℕ) (hi : p ≤ i) : b i < t i := by
    rw [show t i = f i (b i) from if_pos hi]
    exact gt _ _
  have full (i : ℕ) : Covers E i (b i) (b (i+1)) ∧ F i (t i) := by
    rw [← step]
    by_cases hi : p ≤ i
    · rw [show t i = f i (b i) from if_pos hi]
      exact ok _ _ hi
    · rw [show t i = b i from if_neg hi, init i (by omega)]
      exact ⟨fun x hx => ⟨i,le_rfl,Nat.lt_succ_self _,hx⟩,fix i⟩
  have miss (i : ℕ) (hi : p ≤ i) : b i ∉ Set.range t := by
    rintro ⟨j,eq⟩
    rcases lt_or_ge j i with lt | le
    · have low := mono.monotone (Nat.succ_le_of_lt lt)
      rw [← step,eq] at low
      exact Nat.not_succ_le_self _ low
    · have low := (mono.monotone le).trans_lt (gap j (hi.trans le))
      exact low.ne eq.symm
  refine ⟨b,t,⟨rfl,mono,⟨p,?_⟩,fun i => (full i).1⟩,
    fun i => ⟨lo i,step i,(full i).2⟩,?_,?_⟩
  · rw [← step]
    exact Nat.succ_lt_succ (gap p le_rfl)
  · rintro x ⟨hx,hl⟩ ⟨i,rfl⟩
    by_cases hi : p ≤ i
    · rw [show t i = f i (b i) from if_pos hi] at hl
      exact (lb _ _).not_gt hl
    rw [show t i = b i from if_neg hi, init i (by omega)] at hx
    exact hi hx
  · intro fin
    obtain ⟨a,ha⟩ := fin.bddAbove
    exact Nat.not_succ_le_self a ((le_max_left _ _).trans
      ((mono.id_le (max (a+1) p)).trans (ha (miss _ (le_max_right _ _)))))

theorem layerPairs [Finite D] [Finite K] (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → K) (e : ℕ × D ↪ ℕ) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LayerFits {D K : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → K)
        (e : ℕ × D ↪ ℕ) (i j : ℕ) : Prop :=
      (∀ a, w (e (i,a)) ≤ w (e (j,a)) ∧ c (e (i,a)) = c (e (j,a))) ∧
      (∀ a b, G.Adj (e (i,a)) (e (i,b)) → G.Adj (e (j,a)) (e (j,b))) ∧
      (∀ a b, G.Adj (e (i,a)) (e (i+1,b)) → G.Adj (e (j,a)) (e (j+1,b)))
    GoodPairs (LayerFits G w c e) := by
  intro GoodPairs LayerFits s _
  let pattern (i : ℕ) : (D → K) × (D → D → Prop) × (D → D → Prop) :=
    (fun a => c (e (s i,a)),fun a b => G.Adj (e (s i,a)) (e (s i,b)),
      fun a b => G.Adj (e (s i,a)) (e (s i+1,b)))
  obtain ⟨t,ht⟩ := constantSubseq pattern
  obtain ⟨i,j,lt,le⟩ := wellQuasiOrdered_le (fun i a => w (e (s (t i),a)))
  have eq := (ht i).trans (ht j).symm
  refine ⟨t i,t j,t.strictMono lt,fun a => ⟨le a,congrFun (congrArg Prod.fst eq) a⟩,?_,?_⟩
  · intro a b h
    exact (congrFun (congrFun (congrArg (fun z => z.2.1) eq) a) b).mp h
  · intro a b h
    exact (congrFun (congrFun (congrArg (fun z => z.2.2) eq) a) b).mp h

end

section
variable {D K : Type}

-- Contract parallel intervals simultaneously, including the diagonal edges at the cuts.
theorem stripRealize (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → K) (e : ℕ × D ↪ ℕ) :
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let Schedule {X : Type} (E : ℕ → X → Prop) (b : ℕ → ℕ) : Prop :=
      b 0 = 0 ∧ StrictMono b ∧ (∃ n, b n + 1 < b (n+1)) ∧
        ∀ i, Covers E i (b i) (b (i+1))
    let StripExterior {D : Type} (G : SimpleGraph ℕ) (e : ℕ × D ↪ ℕ) (i : ℕ) (z : D × ℕ) : Prop :=
      z.2 ∉ Set.range e ∧ G.Adj (e (i,z.1)) z.2
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    let Strip {D : Type} (G : SimpleGraph ℕ) (e : ℕ × D ↪ ℕ) : Prop :=
      (∀ i a, G.Adj (e (i,a)) (e (i+1,a))) ∧
      (∀ i j a b, i+1 < j → ¬ G.Adj (e (i,a)) (e (j,b))) ∧
      TailCover (StripExterior G e)
    let LayerFits {D K : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → K)
        (e : ℕ × D ↪ ℕ) (i j : ℕ) : Prop :=
      (∀ a, w (e (i,a)) ≤ w (e (j,a)) ∧ c (e (i,a)) = c (e (j,a))) ∧
      (∀ a b, G.Adj (e (i,a)) (e (i,b)) → G.Adj (e (j,a)) (e (j,b))) ∧
      (∀ a b, G.Adj (e (i,a)) (e (i+1,b)) → G.Adj (e (j,a)) (e (j+1,b)))
    ∀ (_ : Strip G e) (b t : ℕ → ℕ) (_ : Schedule (StripExterior G e) b)
      (_ : ∀ i, b i ≤ t i ∧ t i + 1 = b (i+1) ∧ LayerFits G w c e i (t i)),
    ∃ (C : ℕ → Set ℕ) (f : ℕ → ℕ), IsSelfMinorModel G C ∧
      (∀ x, f x ∈ C x ∧ w x ≤ w (f x) ∧ c x = c (f x)) ∧
      (∀ i a, f (e (i,a)) = e (t i,a)) ∧ (∀ x ∉ Set.range e, f x = x) := by
  intro Covers Schedule StripExterior TailCover Strip LayerFits config b t sched sites
  classical
  obtain ⟨rails,short,_⟩ := config
  obtain ⟨_,mono,_,rep⟩ := sched
  let S (i : ℕ) (a : D) := (fun n => e (n,a)) '' Set.Ico (b i) (b (i+1))
  let C (x : ℕ) : Set ℕ :=
    if h : x ∈ Set.range e then S h.choose.1 h.choose.2 else {x}
  let f (x : ℕ) :=
    if h : x ∈ Set.range e then e (t h.choose.1,h.choose.2) else x
  have site (i : ℕ) (a : D) : C (e (i,a)) = S i a ∧ f (e (i,a)) = e (t i,a) := by
    have h : e (i,a) ∈ Set.range e := ⟨(i,a),rfl⟩
    simp only [C,f,dif_pos h,e.injective h.choose_spec,and_self]
  have off (x : ℕ) (h : x ∉ Set.range e) : C x = {x} ∧ f x = x :=
    ⟨dif_neg h,dif_neg h⟩
  have inside {x i a} (hx : x ∈ S i a) : x ∈ Set.range e := by
    obtain ⟨j,_,rfl⟩ := hx
    exact ⟨(j,a),rfl⟩
  have mem (i : ℕ) (a : D) : e (t i,a) ∈ S i a :=
    ⟨t i,⟨(sites i).1, by rw [← (sites i).2.1]; exact Nat.lt_succ_self _⟩,rfl⟩
  have dis {i j : ℕ} {a d : D} (ne : e (i,a) ≠ e (j,d)) : Disjoint (S i a) (S j d) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨u,⟨lu,hu⟩,rfl⟩ ⟨v,⟨lv,hv⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective eq)
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact hu.not_ge ((mono.monotone (Nat.succ_le_of_lt lt)).trans lv)
    · exact ne rfl
    · exact hv.not_ge ((mono.monotone (Nat.succ_le_of_lt gt)).trans lu)
  have ahead {i j : ℕ} {a d : D} (ij : i < j) (edge : G.Adj (e (i,a)) (e (j,d))) :
      ∃ x ∈ S i a, ∃ y ∈ S j d, G.Adj x y := by
    have ix : j = i+1 := by
      by_contra ne
      exact short i j a d (by omega) edge
    subst j
    refine ⟨_,mem i a,e (b (i+1),d),⟨_,⟨le_rfl,mono (Nat.lt_succ_self _)⟩,rfl⟩,?_⟩
    rw [← (sites i).2.1]
    exact (sites i).2.2.2.2 a d edge
  have ext {i : ℕ} {a : D} {x : ℕ} (hx : x ∉ Set.range e) (edge : G.Adj (e (i,a)) x) :
      ∃ y ∈ S i a, G.Adj y x := by
    obtain ⟨j,lo,hi,hj⟩ := rep i (a,x) ⟨hx,edge⟩
    exact ⟨e (j,a),⟨j,⟨lo,hi⟩,rfl⟩,hj.2⟩
  refine ⟨C,f,⟨?_,?_,?_⟩,?_,fun i a => (site i a).2,fun x h => (off x h).2⟩
  · intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨⟨i,a⟩,rfl⟩ := hx
      rw [(site i a).1]
      exact railInterval G (fun n => e (n,a)) (fun n => rails n a) (mono (Nat.lt_succ_self i))
    · rw [(off x hx).1]
      exact Connected.of_subsingleton
  · intro x y ne
    by_cases hx : x ∈ Set.range e <;> by_cases hy : y ∈ Set.range e
    · obtain ⟨⟨i,a⟩,rfl⟩ := hx
      obtain ⟨⟨j,d⟩,rfl⟩ := hy
      rw [(site i a).1,(site j d).1]
      exact dis ne
    · obtain ⟨⟨i,a⟩,rfl⟩ := hx
      rw [(site i a).1,(off y hy).1]
      exact Set.disjoint_singleton_right.mpr (fun h => hy (inside h))
    · obtain ⟨⟨j,d⟩,rfl⟩ := hy
      rw [(off x hx).1,(site j d).1]
      exact Set.disjoint_singleton_left.mpr (fun h => hx (inside h))
    · rw [(off x hx).1,(off y hy).1]
      exact Set.disjoint_singleton.mpr ne
  · intro x y edge
    by_cases hx : x ∈ Set.range e <;> by_cases hy : y ∈ Set.range e
    · obtain ⟨⟨i,a⟩,rfl⟩ := hx
      obtain ⟨⟨j,d⟩,rfl⟩ := hy
      rw [(site i a).1,(site j d).1]
      rcases lt_trichotomy i j with lt | rfl | gt
      · exact ahead lt edge
      · exact ⟨_,mem i a,_,mem i d,(sites i).2.2.2.1 a d edge⟩
      · obtain ⟨u,hu,v,hv,adj⟩ := ahead gt edge.symm
        exact ⟨v,hv,u,hu,adj.symm⟩
    · obtain ⟨⟨i,a⟩,rfl⟩ := hx
      obtain ⟨u,hu,adj⟩ := ext hy edge
      rw [(site i a).1,(off y hy).1]
      exact ⟨u,hu,y,rfl,adj⟩
    · obtain ⟨⟨j,d⟩,rfl⟩ := hy
      obtain ⟨v,hv,adj⟩ := ext hx edge.symm
      rw [(off x hx).1,(site j d).1]
      exact ⟨x,rfl,v,hv,adj.symm⟩
    · rw [(off x hx).1,(off y hy).1]
      exact ⟨x,rfl,y,rfl,edge⟩
  · intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨⟨i,a⟩,rfl⟩ := hx
      rw [(site i a).1,(site i a).2]
      exact ⟨mem i a,(sites i).2.2.1 a⟩
    · rw [(off x hx).1,(off x hx).2]
      exact ⟨rfl,le_rfl,rfl⟩

end

/-!
## 3. Rooted trees, weighted comparisons and branching fans

Adapted from the tree arguments by @Eloitor. The same point in each
branch witnesses both the finite colour and the weight.
-/

-- Credit: @Eloitor
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9be8aed2c14afcbdfd263944984a435974435c7/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L148-L579 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9be8aed2c14afcbdfd263944984a435974435c7/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L1149-L1293 (via LTS Wiki)
namespace WeightedTree

section
variable {V : Type} {G : SimpleGraph V}

theorem connected_image {S : Set V} {U : Set S}
    (h : ((G.induce S).induce U).Connected) :
    (G.induce (Subtype.val '' U : Set V)).Connected := by
  let f : (G.induce S).induce U →g G.induce (Subtype.val '' U : Set V) :=
    ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun {_ _} e => e⟩
  apply Connected.map f _ h
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem finite_hull {S D : Set V} (conn : (G.induce S).Connected)
    (sub : D ⊆ S) (fin : D.Finite) (ne : D.Nonempty) :
    ∃ T ⊆ S, D ⊆ T ∧ T.Finite ∧ (G.induce T).Connected := by
  classical
  have p : (Subtype.val ⁻¹' D : Set S).Finite := fin.preimage Subtype.val_injective.injOn
  obtain ⟨x,hx⟩ := ne
  obtain ⟨U,hu,hc⟩ := (G.induce S).extend_finset_to_connected conn.preconnected
    (t := p.toFinset) ⟨⟨x,sub hx⟩,p.mem_toFinset.mpr hx⟩
  refine ⟨_, ?_, ?_, U.finite_toSet.image _, connected_image hc⟩
  · rintro _ ⟨a,_,rfl⟩
    exact a.property
  · exact fun a ha => ⟨⟨a,sub ha⟩, hu (p.mem_toFinset.mpr ha), rfl⟩

theorem touches {S T A : Set V} (conn : (G.induce S).Connected)
    (t : T.Nonempty) (ts : T ⊆ S) (a : A.Nonempty) (asub : A ⊆ S \ T)
    (closed : ∀ x ∈ A, ∀ y ∈ S \ T, G.Adj x y → y ∈ A) :
    ∃ x ∈ A, ∃ y ∈ T, G.Adj x y := by
  by_contra! h
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := t
  have walk {v w : S} (p : (G.induce S).Walk v w) : v.val ∈ A → w.val ∈ A := by
    induction p with
    | nil => exact id
    | @cons v z w e _ ih =>
      intro hv
      have hz : z.val ∉ T := fun ht => h _ hv _ ht e
      exact ih (closed _ hv _ ⟨z.property,hz⟩ e)
  obtain ⟨p⟩ := conn ⟨x,(asub hx).1⟩ ⟨y,ts hy⟩
  exact (asub (walk p hx)).2 hy

theorem attachment {S A T : Set V} (acyc : (G.induce S).IsAcyclic)
    (asub : A ⊆ S) (ts : T ⊆ S) (dj : Disjoint A T)
    (ac : (G.induce A).Connected) (tc : (G.induce T).Connected)
    {x y u v : V} (hx : x ∈ A) (hy : y ∈ T) (e : G.Adj x y)
    (hu : u ∈ A) (hv : v ∈ T) (e' : G.Adj u v) : u = x := by
  let X : S := ⟨x,asub hx⟩
  let Y : S := ⟨y,ts hy⟩
  let D := (G.induce S).deleteEdges {s(X,Y)}
  have reach {P : Set V} (ps : P ⊆ S) (pc : (G.induce P).Connected)
      (avoid : x ∉ P ∨ y ∉ P) {a b : V} (ha : a ∈ P) (hb : b ∈ P) :
      D.Reachable ⟨a,ps ha⟩ ⟨b,ps hb⟩ := by
    let f : P → S := fun p => ⟨p.val, ps p.property⟩
    have map : ∀ {p q : P}, (G.induce P).Adj p q → D.Adj (f p) (f q) := by
      intro p q h
      refine deleteEdges_adj.mpr ⟨h,?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      have hp (w : P) : (f w).val ∈ P := w.property
      rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact avoid.elim (fun h => h (h1 ▸ hp p : X.val ∈ P)) (fun h => h (h2 ▸ hp q : Y.val ∈ P))
      · exact avoid.elim (fun h => h (h2 ▸ hp q : X.val ∈ P)) (fun h => h (h1 ▸ hp p : Y.val ∈ P))
    exact (pc ⟨a,ha⟩ ⟨b,hb⟩).map (show G.induce P →g D from ⟨f,map⟩)
  by_contra n
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp acyc (show (G.induce S).Adj X Y from e)
  apply (isBridge_iff.mp bridge)
  have link : D.Adj ⟨u,asub hu⟩ ⟨v,ts hv⟩ := by
    refine deleteEdges_adj.mpr ⟨e',?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h,_⟩|⟨h,_⟩)
    · exact n (congrArg Subtype.val h)
    · have eq : u = y := congrArg Subtype.val h
      exact Set.disjoint_left.mp dj hu (eq.symm ▸ hy)
  exact (reach asub ac (Or.inr (fun h => Set.disjoint_left.mp dj h hy)) hx hu).trans
    (link.reachable.trans (reach ts tc (Or.inl (fun h => Set.disjoint_left.mp dj hx h)) hv hy))

theorem sublist_match {α : Type} {R : α → α → Prop} {l m : List α}
    (h : List.SublistForall₂ R l m) (hl : l.Nodup) (hm : m.Nodup) :
    ∃ f : α → α, (∀ x ∈ l, f x ∈ m ∧ R x (f x)) ∧ Set.InjOn f {x | x ∈ l} := by
  classical
  induction h with
  | nil => exact ⟨id, by simp, Function.injective_id.injOn⟩
  | @cons_right a l m _ ih =>
    obtain ⟨f,hf,inj⟩ := ih hl (List.nodup_cons.mp hm).2
    exact ⟨f,fun x hx => ⟨List.mem_cons_of_mem _ (hf x hx).1,(hf x hx).2⟩,inj⟩
  | @cons a b l m ab _ ih =>
    obtain ⟨na,la⟩ := List.nodup_cons.mp hl
    obtain ⟨nb,lb⟩ := List.nodup_cons.mp hm
    obtain ⟨f,hf,inj⟩ := ih la lb
    let g (x) := if x = a then b else f x
    have old {x} (hx : x ∈ l) : g x = f x := if_neg (by rintro rfl; exact na hx)
    refine ⟨g,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [g,ab]
      rw [old hx]
      exact ⟨List.mem_cons_of_mem _ (hf _ hx).1,(hf _ hx).2⟩
    · intro x mx y my he
      rcases List.mem_cons.mp mx with rfl|hx <;> rcases List.mem_cons.mp my with rfl|hy
      · rfl
      · rw [old hy] at he
        exact (nb ((show b = f y by simpa [g] using he).symm ▸ (hf y hy).1)).elim
      · rw [old hx] at he
        exact (nb ((show f x = b by simpa [g] using he) ▸ (hf x hx).1)).elim
      · rw [old hx,old hy] at he
        exact inj hx hy he

theorem rooted_wqo {α γ : Type} [Finite γ] (R : α → α → Prop) [IsPreorder α R]
    (rank : α → ℕ) (colour : α → γ) (wt : α → ℕ) (kids : α → Finset α)
    (below : ∀ a, ∀ b ∈ kids a, rank b < rank a ∧ R b a)
    (join : ∀ a b, colour a = colour b → wt a ≤ wt b → ∀ f : α → α,
      (∀ x ∈ kids a, f x ∈ kids b ∧ R x (f x)) → Set.InjOn f ↑(kids a) → R a b) :
    WellQuasiOrdered R := by
  classical
  rw [← Set.partiallyWellOrderedOn_univ_iff,
    Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq rank]
  rintro ⟨f,hf,minimal⟩
  let C := {x | ∃ n, x ∈ kids (f n)}
  have w : C.PartiallyWellOrderedOn R := by
    rw [Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
    intro g hg
    choose p hp using (show ∀ n, ∃ i, g n ∈ kids (f i) from hg.1)
    have existsP : ∃ k, k ∈ Set.range p := Set.range_nonempty _
    let k := Nat.find existsP
    obtain ⟨t,ht⟩ := (show k ∈ Set.range p from Nat.find_spec existsP)
    have lb {i : ℕ} (h : i ∈ Set.range p) : k ≤ i := Nat.find_min' existsP h
    let u (i : ℕ) := if i < k then f i else g (t + (i-k))
    apply minimal k u (fun i h => (if_pos h).symm)
    · have h := (below _ _ (hp t)).1
      rw [ht] at h
      simpa [u] using h
    refine ⟨fun _ => Set.mem_univ _,?_⟩
    intro i j ij e
    by_cases hj : j < k
    · exact hf.2 i j ij (by simpa only [u,if_pos hj,if_pos (ij.trans hj)] using e)
    by_cases hi : i < k
    · let n := t + (j-k)
      have e' : R (f i) (g n) := by simpa only [u,if_pos hi,if_neg hj] using e
      exact hf.2 i (p n) (hi.trans_le (lb (Set.mem_range_self n)))
        (_root_.trans e' (below _ _ (hp n)).2)
    exact hg.2 (t+(i-k)) (t+(j-k)) (by omega)
      (by simpa only [u,if_neg hi,if_neg hj] using e)
  have wl := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ R w
  have wc : (Set.univ : Set γ).PartiallyWellOrderedOn Eq :=
    Set.partiallyWellOrderedOn_univ_iff.mpr (Finite.wellQuasiOrdered Eq)
  have wn : (Set.univ : Set ℕ).PartiallyWellOrderedOn (· ≤ ·) :=
    Set.partiallyWellOrderedOn_univ_iff.mpr wellQuasiOrdered_le
  obtain ⟨i,j,ij,ec,le,h⟩ := (wc.prod (wn.prod wl)).exists_lt
    (f := fun i => (colour (f i), wt (f i), (kids (f i)).toList)) (fun i =>
      ⟨trivial,trivial,fun _ hx => ⟨i,Finset.mem_toList.mp hx⟩⟩)
  obtain ⟨m,hm,inj⟩ := sublist_match h (Finset.nodup_toList _) (Finset.nodup_toList _)
  apply hf.2 i j ij
  apply join _ _ ec le m
  · intro x hx
    obtain ⟨mem,e⟩ := hm x (Finset.mem_toList.mpr hx)
    exact ⟨Finset.mem_toList.mp mem,e⟩
  exact fun _ hx _ hy => inj (Finset.mem_toList.mpr hx) (Finset.mem_toList.mpr hy)

theorem expand_patch {A : Set V} {B : V → Set V} (ac : (G.induce A).Connected)
    (con : ∀ x ∈ A, (G.induce (B x)).Connected)
    (join : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v) :
    (G.induce {z | ∃ x ∈ A, z ∈ B x}).Connected := by
  let U := {z | ∃ x ∈ A, z ∈ B x}
  have localR (x : A) (a b : U) (ha : a.val ∈ B x.val) (hb : b.val ∈ B x.val) :
      (G.induce U).Reachable a b := by
    let f : G.induce (B x.val) →g G.induce U :=
      ⟨fun z => ⟨z.val,x.val,x.property,z.property⟩,fun {_ _} h => h⟩
    exact ((con _ x.property) ⟨a.val,ha⟩ ⟨b.val,hb⟩).map f
  have lift {x y : A} (p : (G.induce A).Walk x y) (a b : U)
      (ha : a.val ∈ B x.val) (hb : b.val ∈ B y.val) :
      (G.induce U).Reachable a b := by
    induction p generalizing a with
    | nil => exact localR _ _ _ ha hb
    | @cons x z y e _ ih =>
      obtain ⟨u,hu,v,hv,h⟩ := join _ x.property _ z.property e
      let i : U := ⟨u,x.val,x.property,hu⟩
      let j : U := ⟨v,z.val,z.property,hv⟩
      exact (localR x a i ha hu).trans ((show (G.induce U).Adj i j from h).reachable.trans
        (ih j hv hb))
  obtain ⟨x⟩ := ac.nonempty
  obtain ⟨a⟩ := (con _ x.property).nonempty
  refine {preconnected := ?_, nonempty := ⟨⟨a.val,x.val,x.property,a.property⟩⟩}
  rintro ⟨u,y,hy,hu⟩ ⟨v,z,hz,hv⟩
  exact lift (ac ⟨y,hy⟩ ⟨z,hz⟩).some _ _ hu hv

theorem tree_children {α : Type} (P : α → Set V) (r : α → V)
    (pack : ∀ A : Set V, A.Finite → (G.induce A).IsTree → ∀ x ∈ A, ∃ a, P a = A ∧ r a = x)
    {S : Set V} (fin : S.Finite) (tree : (G.induce S).IsTree) {o : V} (ho : o ∈ S) :
    ∃ K : Finset α,
      (∀ a ∈ K, P a ⊆ S \ {o} ∧ G.Adj (r a) o ∧
        ∀ x ∈ P a, ∀ y ∈ S, G.Adj x y → y ∈ P a ∨ (x = r a ∧ y = o)) ∧
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (P a) (P b)) ∧
      ∀ x ∈ S, x ≠ o → ∃ a ∈ K, x ∈ P a := by
  classical
  let X := S \ {o}
  let H := G.induce X
  have xf : X.Finite := fin.sdiff
  have : Finite X := xf
  let A (c : H.ConnectedComponent) : Set V := Subtype.val '' c.supp
  have sub (c) : A c ⊆ X := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have cl (c) : ∀ x ∈ A c, ∀ y ∈ X, G.Adj x y → y ∈ A c := by
    rintro _ ⟨z,hz,rfl⟩ y hy e
    exact ⟨⟨y,hy⟩,c.mem_supp_of_adj_mem_supp hz e,rfl⟩
  have ac (c : H.ConnectedComponent) : (G.induce (A c)).Connected :=
    connected_image c.connected_toSimpleGraph
  have create (c : H.ConnectedComponent) :
      ∃ a, P a = A c ∧ r a ∈ A c ∧ G.Adj (r a) o := by
    obtain ⟨z,hz,y,hy,e⟩ := touches tree.connected (Set.singleton_nonempty o)
      (Set.singleton_subset_iff.mpr ho) (c.nonempty_supp.image _) (sub c) (cl c)
    have h : y = o := hy
    subst y
    let f : G.induce (A c) →g G.induce S :=
      ⟨fun x => ⟨x.val,(sub c x.property).1⟩,fun {_ _} a => a⟩
    have ha := tree.isAcyclic.comap f
      (fun _ _ h => Subtype.ext (congrArg (fun z : S => z.val) h))
    obtain ⟨a,hs,hr⟩ := pack _ (xf.subset (sub c)) ⟨ac c,ha⟩ z hz
    exact ⟨a,hs,hr.symm ▸ hz,hr.symm ▸ e⟩
  choose t ht mem edge using create
  refine ⟨(Set.finite_range t).toFinset, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨c,rfl⟩ := (Set.finite_range t).mem_toFinset.mp ha
    rw [ht]
    refine ⟨sub c,edge c,?_⟩
    intro x hx y hy e
    by_cases h : y = o
    · subst y
      have : Nonempty ({o} : Set V) := ⟨⟨o,rfl⟩⟩
      exact Or.inr ⟨attachment tree.isAcyclic (fun _ h => (sub c h).1)
        (Set.singleton_subset_iff.mpr ho) (Set.disjoint_left.mpr fun _ h => (sub c h).2)
        (ac c) Connected.of_subsingleton (mem c) rfl (edge c) hx rfl e,rfl⟩
    exact Or.inl (cl c x hx y ⟨hy,h⟩ e)
  · intro a ha b hb ne
    obtain ⟨c,rfl⟩ := (Set.finite_range t).mem_toFinset.mp ha
    obtain ⟨d,rfl⟩ := (Set.finite_range t).mem_toFinset.mp hb
    rw [ht,ht]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    have : y = x := Subtype.ext h
    subst y
    exact ne (congrArg t (ConnectedComponent.eq_of_common_vertex hx hy))
  · intro x hx h
    let y : X := ⟨x,hx,h⟩
    let c := H.connectedComponentMk y
    refine ⟨t c,(Set.finite_range t).mem_toFinset.mpr ⟨c,rfl⟩,?_⟩
    rw [ht]
    exact ⟨y,rfl,rfl⟩

-- Minimal bad sequence argument for finite rooted trees with weights and finitely many colours.
set_option maxHeartbeats 2400000 in
theorem finite_trees {γ : Type} [Finite γ] (colour : V → γ) (wt : V → ℕ)
    (Q : ℕ → Set V) (q : ℕ → V) (fin : ∀ i, (Q i).Finite)
    (tree : ∀ i, (G.induce (Q i)).IsTree) (hq : ∀ i, q i ∈ Q i) :
    ∃ i j, i < j ∧ ∃ B : V → Set V, q j ∈ B (q i) ∧
      (∀ x ∈ Q i, B x ⊆ Q j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ Q i, ∀ y ∈ Q i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ Q i, ∀ y ∈ Q i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ Q i, ∃ z ∈ B x, colour z = colour x ∧ wt x ≤ wt z) := by
  classical
  let α := {p : Set V × V // p.1.Finite ∧ (G.induce p.1).IsTree ∧ p.2 ∈ p.1}
  let P (a : α) := a.val.1
  let r (a : α) := a.val.2
  have hr (a : α) : r a ∈ P a := a.property.2.2
  have pack (A : Set V) (h : A.Finite) (t : (G.induce A).IsTree) (x) (hx : x ∈ A) :
      ∃ a, P a = A ∧ r a = x := ⟨⟨(A,x),h,t,hx⟩,rfl,rfl⟩
  choose K part apart cover using fun a : α =>
    tree_children P r pack a.property.1 a.property.2.1 (hr a)
  let R (i j : α) := ∃ B : V → Set V, r j ∈ B (r i) ∧
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
      (∀ x ∈ P i, ∃ z ∈ B x, colour z = colour x ∧ wt x ≤ wt z)
  have singleton (x) : (G.induce {x}).Connected := by
    have : Nonempty ({x} : Set V) := ⟨⟨x,rfl⟩⟩
    exact Connected.of_subsingleton
  have reflR (i) : R i i :=
    ⟨fun x => {x},rfl,fun _ h => ⟨Set.singleton_subset_iff.mpr h,singleton _⟩,
      fun _ _ _ _ ne => Set.disjoint_singleton.mpr ne,
      fun u _ v _ e => ⟨u,rfl,v,rfl,e⟩,fun x _ => ⟨x,rfl,rfl,le_rfl⟩⟩
  have transR (i j k) (h : R i j) (g : R j k) : R i k := by
    obtain ⟨B,hb,lb,db,eb,cb⟩ := h
    obtain ⟨C,hc,lc,dc,ec,cc⟩ := g
    let D (x) := {z | ∃ y ∈ B x, z ∈ C y}
    refine ⟨D,⟨_,hb,hc⟩,?_,?_,?_,?_⟩
    · intro x hx
      have sub := (lb _ hx).1
      refine ⟨?_,expand_patch (lb _ hx).2 (fun _ hy => (lc _ (sub hy)).2)
        (fun _ hy _ hz => ec _ (sub hy) _ (sub hz))⟩
      rintro _ ⟨_,hy,hz⟩
      exact (lc _ (sub hy)).1 hz
    · intro x hx y hy n
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,hu⟩ ⟨b,hb',hv⟩
      have n' : a ≠ b := by
        rintro rfl
        exact Set.disjoint_left.mp (db _ hx _ hy n) ha hb'
      exact Set.disjoint_left.mp (dc _ ((lb _ hx).1 ha) _ ((lb _ hy).1 hb') n') hu hv
    · intro x hx y hy e
      obtain ⟨a,ha,b,hb',he⟩ := eb _ hx _ hy e
      obtain ⟨u,hu,v,hv,edge⟩ := ec _ ((lb _ hx).1 ha) _ ((lb _ hy).1 hb') he
      exact ⟨u,⟨a,ha,hu⟩,v,⟨b,hb',hv⟩,edge⟩
    · intro x hx
      obtain ⟨a,ha,hcol,hle⟩ := cb _ hx
      obtain ⟨b,hb',hc',hle'⟩ := cc _ ((lb _ hx).1 ha)
      exact ⟨b,⟨a,ha,hb'⟩,hc'.trans hcol,hle.trans hle'⟩
  have : IsPreorder α R := { refl := reflR, trans := transR }
  let rank (a) := (P a).ncard
  have below (a) (b) (h : b ∈ K a) : rank b < rank a ∧ R b a := by
    have sub := (part a b h).1
    have lt : P b ⊂ P a :=
      ⟨fun _ hx => (sub hx).1,fun hs => (sub (hs (hr a))).2 rfl⟩
    let B (x) := {z | z = x ∨ x = r b ∧ z = r a}
    refine ⟨Set.ncard_lt_ncard lt a.property.1,B,Or.inr ⟨rfl,rfl⟩,?_,?_,
      fun x _ y _ e => ⟨x,Or.inl rfl,y,Or.inl rfl,e⟩,fun x _ => ⟨x,Or.inl rfl,rfl,le_rfl⟩⟩
    · intro x hx
      constructor
      · rintro z (rfl | ⟨_,rfl⟩)
        · exact lt.1 hx
        · exact hr a
      by_cases eq : x = r b
      · subst x
        have eqB : B (r b) = {r b,r a} := by ext; simp [B]
        rw [eqB]
        exact G.induce_pair_connected_of_adj (part a b h).2.1
      have eqB : B x = {x} := by ext; simp [B,eq]
      rw [eqB]
      exact singleton _
    · intro x hx y hy ne
      apply Set.disjoint_left.mpr
      rintro z (rfl|⟨ex,rfl⟩) (e|⟨ey,e⟩)
      · exact ne e
      · exact (sub hx).2 e
      · exact (sub hy).2 e.symm
      · exact ne (ex.trans ey.symm)
  have join (a b) (same : colour (r a) = colour (r b)) (le : wt (r a) ≤ wt (r b)) (f : α → α)
      (hf : ∀ x ∈ K a, f x ∈ K b ∧ R x (f x)) (inj : Set.InjOn f ↑(K a)) : R a b := by
    choose! B root loc dis adj col using fun i hi => (hf i hi).2
    let D (x : V) := {z | x = r a ∧ z = r b ∨ ∃ i ∈ K a, x ∈ P i ∧ z ∈ B i x}
    have eqR : D (r a) = {r b} := by
      ext z
      constructor
      · rintro (⟨_,e⟩|⟨i,hi,hx,_⟩)
        · exact e
        · exact ((part a i hi).1 hx).2 rfl |>.elim
      exact fun h => Or.inl ⟨rfl,h⟩
    have eqB {i x} (hi : i ∈ K a) (hx : x ∈ P i) : D x = B i x := by
      ext z
      constructor
      · rintro (⟨e,_⟩|⟨j,hj,hx',hz⟩)
        · exact ((part a i hi).1 hx).2 e |>.elim
        have : j = i := by
          by_contra n
          exact Set.disjoint_left.mp (apart a j hj i hi n) hx' hx
        rwa [this] at hz
      exact fun h => Or.inr ⟨i,hi,hx,h⟩
    have spec (x) (hx : x ∈ P a) : (D x ⊆ P b ∧ (G.induce (D x)).Connected) ∧
        ∃ z ∈ D x, colour z = colour x ∧ wt x ≤ wt z := by
      by_cases h : x = r a
      · subst x
        rw [eqR]
        exact ⟨⟨Set.singleton_subset_iff.mpr (hr b),singleton _⟩,_,rfl,same.symm,le⟩
      obtain ⟨i,hi,hx'⟩ := cover a x hx h
      rw [eqB hi hx']
      exact ⟨⟨fun _ hz => ((part b _ (hf i hi).1).1 ((loc i hi x hx').1 hz)).1,
        (loc i hi x hx').2⟩,col i hi _ hx'⟩
    have edges (x) (hx : x ∈ P a) (n : x ≠ r a) (y) (hy : y ∈ P a) (e : G.Adj x y) :
        ∃ u ∈ D x, ∃ v ∈ D y, G.Adj u v := by
      obtain ⟨i,hi,hx'⟩ := cover a x hx n
      rw [eqB hi hx']
      rcases (part a i hi).2.2 x hx' y hy e with hy'|⟨ex,ey⟩
      · rw [eqB hi hy']
        exact adj i hi _ hx' _ hy' e
      rw [ex,ey,eqR]
      exact ⟨_,root i hi,_,rfl,(part b _ (hf i hi).1).2.1⟩
    refine ⟨D,Or.inl ⟨rfl,rfl⟩,fun x h => (spec x h).1,?_,?_,fun x h => (spec x h).2⟩
    · intro x hx y hy n
      apply Set.disjoint_left.mpr
      rintro z (⟨ex,rfl⟩|⟨i,hi,xi,zi⟩) (⟨ey,ez⟩|⟨j,hj,yj,zj⟩)
      · exact n (ex.trans ey.symm)
      · exact ((part b _ (hf j hj).1).1 ((loc j hj y yj).1 zj)).2 rfl
      · exact ((part b _ (hf i hi).1).1 ((loc i hi x xi).1 zi)).2 ez
      · by_cases eq : i = j
        · subst j
          exact Set.disjoint_left.mp (dis i hi _ xi _ yj n) zi zj
        exact Set.disjoint_left.mp
          (apart b _ (hf i hi).1 _ (hf j hj).1 (fun h => eq (inj hi hj h)))
          ((loc i hi x xi).1 zi) ((loc j hj y yj).1 zj)
    · intro x hx y hy e
      by_cases h : x = r a
      · obtain ⟨v,hv,u,hu,edge⟩ := edges y hy (fun he => e.ne (h.trans he.symm)) x hx e.symm
        exact ⟨u,hu,v,hv,edge.symm⟩
      exact edges x hx h y hy e
  exact rooted_wqo R rank (colour ∘ r) (wt ∘ r) K below join
    (fun i => ⟨(Q i,q i),fin i,tree i,hq i⟩)

theorem acyclic_sub {A S : Set V} (h : (G.induce S).IsAcyclic) (sub : A ⊆ S) :
    (G.induce A).IsAcyclic := by
  let f : G.induce A →g G.induce S := ⟨fun x => ⟨x.val,sub x.property⟩,fun {_ _} a => a⟩
  exact h.comap f (fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) he))

theorem pruned_connected {X C : Set V} (conn : (G.induce X).Connected)
    {r : V} (hr : r ∈ X \ C) (gate : ∀ u ∈ X \ C, ∀ v ∈ C, G.Adj u v → u = r) :
    (G.induce (X \ C)).Connected := by
  let D := G.induce (X \ C)
  let a : ↥(X \ C) := ⟨r,hr⟩
  have aux {x y : X} (p : (G.induce X).Walk x y) :
      ∀ h : x.val ∈ X \ C, D.Reachable ⟨x.val,h⟩ a ∨ y.val ∈ X \ C ∧
        ∀ k : y.val ∈ X \ C, D.Reachable ⟨x.val,h⟩ ⟨y.val,k⟩ := by
    induction p with
    | nil => exact fun h => Or.inr ⟨h,fun _ => .rfl⟩
    | @cons u v w e _ ih =>
      intro h
      by_cases hv : v.val ∈ C
      · have eq : (⟨u.val,h⟩ : ↥(X \ C)) = a := Subtype.ext (gate _ h _ hv e)
        exact Or.inl (by rw [eq])
      have k : v.val ∈ X \ C := ⟨v.property,hv⟩
      have edge : D.Adj ⟨u.val,h⟩ ⟨v.val,k⟩ := e
      exact (ih k).imp (edge.reachable.trans ·)
        (fun h => ⟨h.1,fun k => edge.reachable.trans (h.2 k)⟩)
  apply D.connected_iff_exists_forall_reachable.mpr
  refine ⟨a,?_⟩
  rintro ⟨x,hx⟩
  have h := aux (conn ⟨x,hx.1⟩ ⟨r,hr.1⟩).some hx
  exact (h.elim id fun p => p.2 hr).symm

end

section
variable {V : Type} {G : SimpleGraph V}

theorem fan {α : Type} (R : α → Set V) (r : α → V) (L : Set V)
    (request : ℕ → V → Prop) (split : ∀ a n, ∃ T ⊆ R a, r a ∈ T ∧ (G.induce T).Connected ∧
      (∀ y ∈ L, ∃ x ∈ T, G.Adj x y) ∧
      (∃ x ∈ T, request n x) ∧
      ∃ b c, R b ⊆ R a \ T ∧ R c ⊆ R a \ T ∧ Disjoint (R b) (R c) ∧
        (∃ x ∈ T, G.Adj x (r b)) ∧ ∃ x ∈ T, G.Adj x (r c))
    (a : α) :
    ∃ B ⊆ R a, r a ∈ B ∧ (G.induce B).Connected ∧ B.Nontrivial ∧
      (∀ y ∈ L, ∃ x ∈ B, G.Adj x y) ∧
      (∀ n, ∃ x ∈ B, request n x) ∧
      ∃ d : ℕ → α, (Pairwise fun i j => Disjoint (R (d i)) (R (d j))) ∧
        ∀ i, R (d i) ⊆ R a ∧ Disjoint B (R (d i)) ∧ ∃ x ∈ B, G.Adj x (r (d i)) := by
  classical
  choose T sub hit con lab meets b c left right apart link side using split
  let s : ℕ → α := Nat.rec a (fun i z => b z i)
  have down (i : ℕ) : R (s (i+1)) ⊆ R (s i) \ T (s i) i := left _ _
  have mono : Antitone (fun i => R (s i)) :=
    antitone_nat_of_succ_le fun i => fun _ h => (down i h).1
  let B := ⋃ i, T (s i) i
  have incl (i) : T (s i) i ⊆ B := Set.subset_iUnion (fun j => T (s j) j) i
  have base : r a ∈ B := incl 0 (hit a 0)
  have sep (i j : ℕ) (h : i < j) : Disjoint (R (c (s i) i)) (R (s j)) :=
    (apart (s i) i).symm.mono_right (mono (Nat.succ_le_of_lt h))
  have connected : (G.induce B).Connected := by
    have pieces (i : ℕ) : ∃ U ⊆ B, T (s i) i ⊆ U ∧ r a ∈ U ∧ (G.induce U).Connected := by
      induction i with
      | zero => exact ⟨_,incl 0,Set.Subset.rfl,hit a 0,con a 0⟩
      | succ i ih =>
        obtain ⟨U,hu,inc,ha,hc⟩ := ih
        obtain ⟨x,hx,e⟩ := link (s i) i
        exact ⟨_,Set.union_subset hu (incl (i+1)),Set.subset_union_right,Or.inl ha,
          G.connected_induce_union hc.preconnected (con (s (i+1)) (i+1)).preconnected
            (inc hx) (hit _ _) e⟩
    apply G.induce_connected_of_patches (r a) base
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨U,hu,inc,ha,hc⟩ := pieces i
    exact ⟨U,hu,ha,inc hi,hc _ _⟩
  refine ⟨B, Set.iUnion_subset (fun i => (sub (s i) i).trans (mono (Nat.zero_le i))),
    base, connected, ?_, ?_, ?_, fun i => c (s i) i, ?_, ?_⟩
  · obtain ⟨x,hx,e⟩ := link a 0
    exact ⟨x,incl 0 hx,r (b a 0),incl 1 (hit _ _),e.ne⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := lab a 0 y hy
    exact ⟨x,incl 0 hx,e⟩
  · intro n
    obtain ⟨x,hx,h⟩ := meets (s n) n
    exact ⟨x,incl n hx,h⟩
  · have step (i j : ℕ) (h : i < j) : Disjoint (R (c (s i) i)) (R (c (s j) j)) :=
      (sep i j h).mono_right (fun _ hx => (right _ _ hx).1)
    intro i j ne
    exact (lt_or_gt_of_ne ne).elim (step i j) (fun h => (step j i h).symm)
  · intro i
    obtain ⟨x,hx,e⟩ := side (s i) i
    refine ⟨fun _ h => mono (Nat.zero_le i) (right _ _ h).1, ?_, x, incl i hx, e⟩
    apply Set.disjoint_left.mpr
    intro z hz hc
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    rcases lt_trichotomy j i with lt | rfl | gt
    · exact (down j (mono (Nat.succ_le_of_lt lt) (right _ _ hc).1)).2 hj
    · exact (right _ _ hc).2 hj
    · exact Set.disjoint_left.mp (sep i j gt) hc (sub _ _ hj)

theorem tree_words {W : Type} [Countable W] {H : SimpleGraph W} (tree : H.IsTree) (o : W) :
    ∃ w : W → List ℕ, Function.Injective w ∧ w o = [] ∧
      ∀ x y, H.Adj x y → (∃ i, w y = w x ++ [i]) ∨ (∃ i, w x = w y ++ [i]) := by
  classical
  obtain ⟨e,heinj⟩ := Countable.exists_injective_nat W
  choose p hp using fun x => (tree.connected.exists_path_of_dist o x).imp fun _ h => h.1
  let w (x) := (p x).support.tail.map e
  have inj : Function.Injective w := by
    intro x y he
    have ht : (p x).support.tail = (p y).support.tail :=
      (List.map_injective_iff.mpr heinj) he
    have hs : (p x).support = (p y).support :=
      (p x).cons_tail_support.symm.trans ((congrArg (List.cons o) ht).trans (p y).cons_tail_support)
    have h := congrArg List.getLast? hs
    simpa [List.getLast?_eq_getLast_of_ne_nil] using h
  have step (x y) (a : H.Adj x y) (h : x ∈ (p y).support) : w y = w x ++ [e y] := by
    unfold w
    rw [tree.isAcyclic.path_concat (hp x) (hp y) a h, Walk.support_concat]
    rw [← (p x).cons_tail_support]
    simp
  refine ⟨w,inj,?_,?_⟩
  · have h : p o = .nil :=
      congrArg Subtype.val (tree.isAcyclic.subsingleton_path o o |>.elim
        ⟨p o,hp o⟩ ⟨.nil,Walk.IsPath.nil⟩)
    simp [w,h]
  · intro x y a
    by_cases h : x ∈ (p y).support
    · exact Or.inl ⟨_,step x y a h⟩
    exact Or.inr ⟨_,step y x a.symm (tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (hp x) (hp y) a h)⟩

-- Use a spine for the countable list of requirements, leaving disjoint subtrees for the children.
theorem universal_tree {α W : Type} [Countable W] {H : SimpleGraph W}
    (tree : H.IsTree) (o : W) (R : α → Set V) (r : α → V) (L : Set V)
    (request : ℕ → V → Prop) (split : ∀ a n, ∃ T ⊆ R a, r a ∈ T ∧ (G.induce T).Connected ∧
      (∀ y ∈ L, ∃ x ∈ T, G.Adj x y) ∧
      (∃ x ∈ T, request n x) ∧
      ∃ b c, R b ⊆ R a \ T ∧ R c ⊆ R a \ T ∧ Disjoint (R b) (R c) ∧
        (∃ x ∈ T, G.Adj x (r b)) ∧ ∃ x ∈ T, G.Adj x (r c))
    (a : α) :
    ∃ B : W → Set V, r a ∈ B o ∧
      (∀ x, B x ⊆ R a ∧ (G.induce (B x)).Connected ∧ (B x).Nontrivial ∧
        (∀ y ∈ L, ∃ z ∈ B x, G.Adj z y) ∧ (∀ n, ∃ z ∈ B x, request n z)) ∧
      (Pairwise fun x y => Disjoint (B x) (B y)) ∧
      ∀ x y, H.Adj x y → ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v := by
  classical
  choose C sub hit con large lab meets d apart child using fan R r L request split
  obtain ⟨w,inj,root,step⟩ := tree_words tree o
  let f (z : α) (l : List ℕ) := l.foldl d z
  have within (l : List ℕ) (z : α) : C (f z l) ⊆ R z := by
    induction l generalizing z with
    | nil => exact sub z
    | cons i l ih => exact (ih (d z i)).trans (child z i).1
  have sep (l m : List ℕ) (z : α) (ne : l ≠ m) : Disjoint (C (f z l)) (C (f z m)) := by
    induction l generalizing z m with
    | nil =>
      cases m with
      | nil => exact (ne rfl).elim
      | cons j m => exact (child z j).2.1.mono_right (within m (d z j))
    | cons i l ih =>
      cases m with
      | nil => exact (child z i).2.1.symm.mono_left (within l (d z i))
      | cons j m =>
        by_cases e : i = j
        · subst j
          exact ih m (d z i) (fun h => ne (by rw [h]))
        exact (apart z e).mono (within l (d z i)) (within m (d z j))
  have edge (l : List ℕ) (i : ℕ) :
      ∃ u ∈ C (f a l), ∃ v ∈ C (f a (l ++ [i])), G.Adj u v := by
    obtain ⟨x,hx,e⟩ := (child (f a l) i).2.2
    have eq : f a (l ++ [i]) = d (f a l) i := by simp [f]
    rw [eq]
    exact ⟨x,hx,_,hit _,e⟩
  refine ⟨fun x => C (f a (w x)), by dsimp only; rw [root]; exact hit a,
    fun x => ⟨within _ _,con _,large _,lab _,meets _⟩,
    fun _ _ h => sep _ _ a (inj.ne h), ?_⟩
  intro x y e
  dsimp only
  rcases step x y e with ⟨i,hi⟩ | ⟨i,hi⟩
  · rw [hi]
    exact edge _ _
  · rw [hi]
    obtain ⟨u,hu,v,hv,h⟩ := edge (w y) i
    exact ⟨v,hv,u,hu,h.symm⟩

-- Minimize a uniform bound, or meet an arbitrarily high requested weight in each region.
theorem uniformWeights (P : Set ℕ → ℕ → Prop) (w : ℕ → ℕ)
    (ex : ∃ D o, P D o) :
    ∃ D o, P D o ∧ ∀ E a, P E a → ∀ x ∈ D, ∃ z ∈ E, w x ≤ w z := by
  classical
  by_cases bounded : ∃ n, ∃ D o, P D o ∧ ∀ x ∈ D, w x < n
  · obtain ⟨D,o,h,lim⟩ := Nat.find_spec bounded
    refine ⟨D,o,h,fun E a hE x hx => ?_⟩
    by_contra! lower
    exact (Nat.not_lt_of_ge (Nat.find_min' bounded ⟨E,a,hE,lower⟩)) (lim x hx)
  · obtain ⟨D,o,h⟩ := ex
    refine ⟨D,o,h,fun E a hE x _ => ?_⟩
    by_contra! lower
    exact bounded ⟨w x,E,a,hE,lower⟩

end

end WeightedTree

/-!
## 4. Separated finite pieces and reduction to high feedback number
-/

open WeightedTree

section

theorem Skips.moves {G : SimpleGraph ℕ} {w : ℕ → ℕ} :
    let Moves (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, t k ≠ k
    let Skips (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, k ∉ C i
    ∀ (_ : Skips G w),
    Moves G w := by
  intro Moves Skips skip
  obtain ⟨C,t,m,p,k,h⟩ := skip
  exact ⟨C,t,m,p,k,fun e => h k (by simpa only [e] using (p k).1)⟩

theorem Skips.omit {W : Type} {H : SimpleGraph W} {S : Set W} {p u : ℕ ↪ W} :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Omit {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) (K : Set ℕ) : Prop :=
      Models H (S ∪ u '' Set.univ) (S ∪ u '' Kᶜ)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
      Nat.card ↥(Fibre H S p i)
    let Skips (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, k ∉ C i
    ∀ (_ : Skips (H.comap p) (weight H S p))
      (_ : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i})
      (_ : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i})
      (_ : ∀ i, (Fibre H S p i).Finite),
    ∃ k, Omit H S u {k} := by
  intro Models Omit Fibre weight Skips skip hs fixed fin
  obtain ⟨C,t,m,ports,k,h⟩ := skip
  refine ⟨k,weightedLift H S p u hs fixed fin C t m ports _ _ ?_⟩
  intro i _ hi
  exact h i ((Set.mem_singleton_iff.mp hi) ▸ (ports i).1)

-- Move a chain of separated pieces forward while keeping every separator vertex fixed.
theorem shiftPieces (G : SimpleGraph ℕ) (w : ℕ → ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) :
    let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
      (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
    let PieceModel (G : SimpleGraph ℕ) (w : ℕ → ℕ) (Q : Finset ℕ) (U V : Set ℕ) : Prop :=
      ∃ (B : ℕ → Set ℕ) (t : ℕ → ℕ),
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧ t x ∈ B x ∧ w x ≤ w (t x)) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
        (∀ x ∈ U, ∀ q ∈ Q, G.Adj x q → ∃ a ∈ B x, G.Adj a q)
    let Skips (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, k ∉ C i
    ∀ (_ : Separated G Q P) (_ : ∀ i, PieceModel G w Q (P i) (P (i+1))),
    Skips G w := by
  intro Separated PieceModel Skips sep fit
  classical
  obtain ⟨nonempty,away,dis,closed⟩ := sep
  choose B t inside apart edges marks using fit
  let moving (x : ℕ) := ∃ i, x ∈ P i
  let C (x : ℕ) : Set ℕ := if h : moving x then B h.choose x else {x}
  let f (x : ℕ) := if h : moving x then t h.choose x else x
  have uniq {x i j : ℕ} (hx : x ∈ P i) (hy : x ∈ P j) : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) hx hy
  have mobile {x i : ℕ} (hx : x ∈ P i) : C x = B i x ∧ f x = t i x := by
    have h : moving x := ⟨i,hx⟩
    simp only [C,f,dif_pos h,uniq h.choose_spec hx,and_self]
  have fixed {x : ℕ} (hx : ¬ moving x) : C x = {x} ∧ f x = x :=
    ⟨dif_neg hx,dif_neg hx⟩
  have cross {x y i : ℕ} (hx : x ∈ P i) (hy : ¬ moving y) :
      Disjoint (C x) (C y) := by
    rw [(mobile hx).1,(fixed hy).1]
    exact Set.disjoint_singleton_right.mpr (fun h => hy ⟨i+1,(inside i x hx).1 h⟩)
  have edge {x y i : ℕ} (hx : x ∈ P i) (adj : G.Adj x y) :
      ∃ a ∈ C x, ∃ b ∈ C y, G.Adj a b := by
    rw [(mobile hx).1]
    rcases closed i x hx y adj with hq | hy
    · have fy : ¬ moving y := fun ⟨j,hj⟩ => Set.disjoint_left.mp (away j) hj hq
      obtain ⟨a,ha,e⟩ := marks i x hx y hq adj
      rw [(fixed fy).1]
      exact ⟨a,ha,y,rfl,e⟩
    · rw [(mobile hy).1]
      exact edges i x hx y hy adj
  obtain ⟨k,hk⟩ := nonempty 0
  refine ⟨C,f,⟨?_,?_,?_⟩,?_,k,?_⟩
  · intro x
    by_cases hx : moving x
    · obtain ⟨i,hi⟩ := hx
      rw [(mobile hi).1]
      exact (inside i x hi).2.1
    · rw [(fixed hx).1]
      exact Connected.of_subsingleton
  · intro x y ne
    by_cases hx : moving x <;> by_cases hy : moving y
    · obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      rw [(mobile hi).1,(mobile hj).1]
      by_cases eq : i = j
      · subst j
        exact apart i x hi y hj ne
      exact (dis (show i+1 ≠ j+1 by omega)).mono (inside i x hi).1 (inside j y hj).1
    · obtain ⟨i,hi⟩ := hx
      exact cross hi hy
    · obtain ⟨j,hj⟩ := hy
      exact (cross hj hx).symm
    · rw [(fixed hx).1,(fixed hy).1]
      exact Set.disjoint_singleton.mpr ne
  · intro x y adj
    by_cases hx : moving x
    · obtain ⟨i,hi⟩ := hx
      exact edge hi adj
    by_cases hy : moving y
    · obtain ⟨j,hj⟩ := hy
      obtain ⟨b,hb,a,ha,e⟩ := edge hj adj.symm
      exact ⟨a,ha,b,hb,e.symm⟩
    rw [(fixed hx).1,(fixed hy).1]
    exact ⟨x,rfl,y,rfl,adj⟩
  · intro x
    by_cases hx : moving x
    · obtain ⟨i,hi⟩ := hx
      rw [(mobile hi).1,(mobile hi).2]
      exact (inside i x hi).2.2
    rw [(fixed hx).1,(fixed hx).2]
    exact ⟨rfl,le_rfl⟩
  · intro x h
    by_cases hx : moving x
    · obtain ⟨i,hi⟩ := hx
      rw [(mobile hi).1] at h
      exact Set.disjoint_left.mp (dis (show 0 ≠ i+1 by omega)) hk ((inside i x hi).1 h)
    rw [(fixed hx).1,Set.mem_singleton_iff] at h
    exact hx ⟨0,h ▸ hk⟩

-- Credit: @pRizz for the chain argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9be8aed2c14afcbdfd263944984a435974435c7/reductions/opg-seymours-self-minor-conjecture.R4.lean#L324-L340
theorem comparisonChain (G : SimpleGraph ℕ) (w : ℕ → ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
      (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
    let PieceModel (G : SimpleGraph ℕ) (w : ℕ → ℕ) (Q : Finset ℕ) (U V : Set ℕ) : Prop :=
      ∃ (B : ℕ → Set ℕ) (t : ℕ → ℕ),
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧ t x ∈ B x ∧ w x ≤ w (t x)) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
        (∀ x ∈ U, ∀ q ∈ Q, G.Adj x q → ∃ a ∈ B x, G.Adj a q)
    let Skips (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, k ∉ C i
    ∀ (_ : Separated G Q P) (_ : GoodPairs (fun i j => PieceModel G w Q (P i) (P j))),
    Skips G w := by
  intro GoodPairs Separated PieceModel Skips sep good
  obtain ⟨s,chain | bad⟩ := exists_increasing_or_nonincreasing_subseq'
    (fun i j => PieceModel G w Q (P i) (P j)) id
  · exact shiftPieces G w Q (P ∘ s)
      ⟨fun i => sep.1 _,fun i => sep.2.1 _,fun _ _ h => sep.2.2.1 (s.injective.ne h),
        fun i => sep.2.2.2 (s i)⟩ chain
  · obtain ⟨i,j,lt,h⟩ := good s s.strictMono
    exact (bad i j lt h).elim

end

section

-- Credit: @pRizz for the imported separator theorem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9be8aed2c14afcbdfd263944984a435974435c7/reductions/opg-seymours-self-minor-conjecture.R4.lean#L16-L142
-- Invoke the merged R4 separator theorem on the indexed core.
theorem ray_or_finite_family (G : SimpleGraph ℕ) :
    let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
      (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
    let FiniteFamily (G : SimpleGraph ℕ) : Prop :=
      ∃ (Q : Finset ℕ) (P : ℕ → Set ℕ), Separated G Q P ∧ ∀ n, (P n).Finite
    (∃ s : ℕ ↪ ℕ, ∀ i, G.Adj (s i) (s (i+1))) ∨ FiniteFamily G := by
  intro Separated FiniteFamily
  classical
  by_cases ray : ∃ s : ℕ ↪ ℕ, ∀ i, G.Adj (s i) (s (i+1))
  · exact Or.inl ray
  right
  obtain ⟨Q,hQ⟩ := SeymourFinitePieces.infinitely_many_finite_pieces G ray
  let e := hQ.natEmbedding _
  let P (n : ℕ) := (e n).val.supp
  refine ⟨Q,P,⟨fun n => (e n).val.nonempty_supp, ?_, ?_, ?_⟩,fun n => (e n).property.1⟩
  · exact fun n => Set.disjoint_left.mpr fun x hx => (e n).property.2 x hx
  · intro i j hij
    exact pairwise_disjoint_supp_connectedComponent _ ((Subtype.val_injective.comp e.injective).ne hij)
  · intro n x hx y adj
    by_cases hy : y ∈ Q
    · exact Or.inl hy
    exact Or.inr ((e n).val.mem_supp_of_adj_mem_supp hx ⟨adj,(e n).property.2 x hx,hy⟩)

end

section

-- Encode every adjacency to the finite separator in a single finite colour.
theorem fromBoundaryColours (G : SimpleGraph ℕ) (w : ℕ → ℕ) (Q : Finset ℕ) (U V : Set ℕ) :
    let PieceModel (G : SimpleGraph ℕ) (w : ℕ → ℕ) (Q : Finset ℕ) (U V : Set ℕ) : Prop :=
      ∃ (B : ℕ → Set ℕ) (t : ℕ → ℕ),
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧ t x ∈ B x ∧ w x ≤ w (t x)) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
        (∀ x ∈ U, ∀ q ∈ Q, G.Adj x q → ∃ a ∈ B x, G.Adj a q)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    ∀ (_ : LabelModel G w (fun x => {q : ↥Q | G.Adj x q.val}) U V),
    PieceModel G w Q U V := by
  intro PieceModel LabelModel h
  classical
  obtain ⟨B,inside,sep,edges⟩ := h
  have select : ∀ x ∈ U, ∃ y ∈ B x, w x ≤ w y ∧
      {q : ↥Q | G.Adj x q.val} = {q : ↥Q | G.Adj y q.val} :=
    fun x hx => (inside x hx).2.2
  choose! t ht using select
  refine ⟨B,t,fun x hx => ⟨(inside x hx).1,(inside x hx).2.1,(ht x hx).1,
    (ht x hx).2.1⟩,sep,edges,?_⟩
  intro x hx q hq adj
  have mem : (⟨q,hq⟩ : ↥Q) ∈ {a : ↥Q | G.Adj x a.val} := adj
  rw [(ht x hx).2.2] at mem
  exact ⟨t x,(ht x hx).1,mem⟩

theorem matchingPattern {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) {K : Type} (c : ℕ → K) (e f : D ↪ ℕ)
    (edges : ∀ a b, G.Adj (e a) (e b) → G.Adj (f a) (f b)) (col : ∀ a, c (e a) = c (f a))
    (le : ∀ a, w (e a) ≤ w (f a)) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    LabelModel G w c (Set.range e) (Set.range f) := by
  intro LabelModel
  classical
  let t (x : ℕ) := if h : x ∈ Set.range e then f h.choose else x
  have val (a : D) : t (e a) = f a := by
    have h : e a ∈ Set.range e := ⟨a,rfl⟩
    simp only [t,dif_pos h,e.injective h.choose_spec]
  refine ⟨fun x => {t x},?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    simp only [val]
    exact ⟨Set.singleton_subset_iff.mpr ⟨a,rfl⟩,Connected.of_subsingleton,f a,rfl,le a,col a⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
    simp only [val]
    exact Set.disjoint_singleton.mpr (f.injective.ne (fun eq => ne (congrArg e eq)))
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ adj
    simp only [val]
    exact ⟨_,rfl,_,rfl,edges a b adj⟩

-- At fixed order, pass to a common pattern and compare the finite vectors of weights.
theorem boundedLabelPair (G : SimpleGraph ℕ) (w : ℕ → ℕ) {K : Type} [Finite K] (c : ℕ → K) (P : ℕ → Set ℕ)
    (fin : ∀ i, (P i).Finite) (N : ℕ) (bound : ∀ i, Nat.card ↥(P i) ≤ N) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    ∃ i j, i < j ∧ LabelModel G w c (P i) (P j) := by
  intro LabelModel
  classical
  let size (n : ℕ) : Fin (N+1) := ⟨Nat.card ↥(P n), Nat.lt_succ_of_le (bound n)⟩
  obtain ⟨s,hs⟩ := constantSubseq size
  let D := Fin (size (s 0)).val
  let iso (i : ℕ) : D ≃ ↥(P (s i)) := by
    have eq : Nat.card ↥(P (s i)) = (size (s 0)).val := congrArg Fin.val (hs i)
    have := (fin (s i)).to_subtype
    exact (finCongr eq.symm).trans (Finite.equivFin _).symm
  let e (i : ℕ) : D ↪ ℕ := (iso i).toEmbedding.trans (Function.Embedding.subtype _)
  have range (i : ℕ) : P (s i) = Set.range (e i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := (iso i).surjective ⟨x,hx⟩
      exact ⟨a,congrArg Subtype.val ha⟩
    · rintro ⟨a,rfl⟩
      exact (iso i a).property
  let pattern (i : ℕ) : (D → D → Prop) × (D → K) :=
    (fun a b => G.Adj (e i a) (e i b),fun a => c (e i a))
  obtain ⟨t,ht⟩ := constantSubseq pattern
  obtain ⟨a,b,lt,le⟩ := wellQuasiOrdered_le (fun i x => w (e (t i) x))
  have eq := (ht a).trans (ht b).symm
  refine ⟨s (t a),s (t b),s.strictMono (t.strictMono lt),?_⟩
  rw [range,range]
  apply matchingPattern G w c (e (t a)) (e (t b)) _ _ le
  · intro x y h
    exact (congrFun (congrFun (congrArg Prod.fst eq) x) y).mp h
  · exact fun x => congrFun (congrArg Prod.snd eq) x

theorem boundedPair (G : SimpleGraph ℕ) (w : ℕ → ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) (fin : ∀ i, (P i).Finite)
    (N : ℕ) (bound : ∀ i, Nat.card ↥(P i) ≤ N) :
    let PieceModel (G : SimpleGraph ℕ) (w : ℕ → ℕ) (Q : Finset ℕ) (U V : Set ℕ) : Prop :=
      ∃ (B : ℕ → Set ℕ) (t : ℕ → ℕ),
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧ t x ∈ B x ∧ w x ≤ w (t x)) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) ∧
        (∀ x ∈ U, ∀ q ∈ Q, G.Adj x q → ∃ a ∈ B x, G.Adj a q)
    ∃ i j, i < j ∧ PieceModel G w Q (P i) (P j) := by
  intro PieceModel
  obtain ⟨i,j,lt,h⟩ := boundedLabelPair G w (fun x => {q : ↥Q | G.Adj x q.val}) P fin N bound
  exact ⟨i,j,lt,fromBoundaryColours G w Q _ _ h⟩

theorem boundedSkips (G : SimpleGraph ℕ) (w : ℕ → ℕ) :
    let Skips (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, k ∉ C i
    let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
      (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
    let BoundedFamily (G : SimpleGraph ℕ) : Prop :=
      ∃ (Q : Finset ℕ) (P : ℕ → Set ℕ) (N : ℕ), Separated G Q P ∧
        (∀ n, (P n).Finite) ∧ ∀ n, Nat.card ↥(P n) ≤ N
    ∀ (_ : BoundedFamily G),
    Skips G w := by
  intro Skips Separated BoundedFamily fam
  obtain ⟨Q,P,N,sep,fin,bound⟩ := fam
  apply comparisonChain G w Q P sep
  intro s _
  exact boundedPair G w Q (P ∘ s) (fun n => fin _) N (fun n => bound _)

theorem boundedOmit {W : Type} [Countable W] (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W)
    (hs : ∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i})
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Omit {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) (K : Set ℕ) : Prop :=
      Models H (S ∪ u '' Set.univ) (S ∪ u '' Kᶜ)
    let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
      (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
    let BoundedFamily (G : SimpleGraph ℕ) : Prop :=
      ∃ (Q : Finset ℕ) (P : ℕ → Set ℕ) (N : ℕ), Separated G Q P ∧
        (∀ n, (P n).Finite) ∧ ∀ n, Nat.card ↥(P n) ≤ N
    ∀ (_ : BoundedFamily (H.comap p)),
    ∃ k, Omit H S u {k} := by
  intro Models Omit Separated BoundedFamily fam
  let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
    {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
  let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
    Nat.card ↥(Fibre H S p i)
  by_cases fin : ∀ i, (Fibre H S p i).Finite
  · exact Skips.omit (boundedSkips _ (weight H S p) fam) hs fixed fin
  push Not at fin
  obtain ⟨k,hk⟩ := fin
  exact ⟨k,infiniteFibre H S p u hs fixed k hk⟩

end

section

theorem allLabelPairs :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let FiniteLabelledPair : Prop :=
      ∀ (G : SimpleGraph ℕ) (w : ℕ → ℕ) (D : Type) [Finite D] (c : ℕ → D) (P : ℕ → Set ℕ),
        (∀ n, (P n).Finite) → (Pairwise fun i j => Disjoint (P i) (P j)) →
        StrictMono (fun n => Nat.card ↥(P n)) →
        ∃ i j, i < j ∧ LabelModel G w c (P i) (P j)
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    ∀ (_ : FiniteLabelledPair) (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ)
      (_ : ∀ n, (P n).Finite) (_ : Pairwise fun i j => Disjoint (P i) (P j)),
    LabelPairs G w P := by
  intro LabelModel FiniteLabelledPair GoodPairs LabelPairs h G w P fin sep D _ c s mono
  let a (i : ℕ) := Nat.card ↥(P (s i))
  obtain ⟨t,up | down⟩ := exists_increasing_or_nonincreasing_subseq' (· < ·) a
  · let V (i : ℕ) := P (s (t i))
    have dis : Pairwise fun i j => Disjoint (V i) (V j) :=
      fun _ _ ne => sep (mono.injective.ne (t.injective.ne ne))
    have inc : StrictMono (fun i => Nat.card ↥(V i)) := strictMono_nat_of_lt_succ up
    obtain ⟨i,j,lt,fit⟩ := h G w D c V (fun _ => fin _) dis inc
    exact ⟨t i,t j,t.strictMono lt,fit⟩
  · have bound (i : ℕ) : a (t i) ≤ a (t 0) := by
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · exact le_rfl
      · exact not_lt.mp (down 0 i pos)
    obtain ⟨i,j,lt,fit⟩ := boundedLabelPair G w c (fun i => P (s (t i)))
      (fun _ => fin _) (a (t 0)) bound
    exact ⟨t i,t j,t.strictMono lt,fit⟩

theorem monotoneRoots (f : ℕ → ℕ) : ∃ s : ℕ ↪o ℕ, Monotone (fun i => f (s i)) := by
  obtain ⟨s,up | down⟩ := exists_increasing_or_nonincreasing_subseq' (· ≤ ·) f
  · exact ⟨s,monotone_nat_of_le_succ up⟩
  · obtain ⟨i,j,ij,h⟩ := wellQuasiOrdered_le (fun i => f (s i))
    exact (down i j ij h).elim

theorem finiteSkips :
    let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
      (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
    let FiniteFamily (G : SimpleGraph ℕ) : Prop :=
      ∃ (Q : Finset ℕ) (P : ℕ → Set ℕ), Separated G Q P ∧ ∀ n, (P n).Finite
    let Skips (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, k ∉ C i
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let FiniteLabelledPair : Prop :=
      ∀ (G : SimpleGraph ℕ) (w : ℕ → ℕ) (D : Type) [Finite D] (c : ℕ → D) (P : ℕ → Set ℕ),
        (∀ n, (P n).Finite) → (Pairwise fun i j => Disjoint (P i) (P j)) →
        StrictMono (fun n => Nat.card ↥(P n)) →
        ∃ i j, i < j ∧ LabelModel G w c (P i) (P j)
    ∀ (_ : FiniteLabelledPair) (G : SimpleGraph ℕ) (w : ℕ → ℕ) (_ : FiniteFamily G),
    Skips G w := by
  intro Separated FiniteFamily Skips LabelModel FiniteLabelledPair finitePair G w fam
  obtain ⟨Q,P,sep,fin⟩ := fam
  apply comparisonChain G w Q P sep
  intro s mono
  obtain ⟨i,j,lt,h⟩ := allLabelPairs finitePair G w P fin sep.2.2.1
    (Set ↥Q) (fun x => {q : ↥Q | G.Adj x q.val}) s mono
  exact ⟨i,j,lt,fromBoundaryColours G w Q _ _ h⟩

end

section
variable {G : SimpleGraph ℕ}

theorem treePairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) (fin : ∀ i, (P i).Finite)
    (tree : ∀ i, (G.induce (P i)).IsTree) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    LabelPairs G w P := by
  intro GoodPairs LabelModel LabelPairs D _ c s _
  let q (i : ℕ) := (Classical.choice (tree i).connected.nonempty).val
  have hq (i : ℕ) : q i ∈ P i := (Classical.choice (tree i).connected.nonempty).property
  obtain ⟨i,j,lt,B,_,loc,sep,adj,col⟩ :=
    finite_trees c w (P ∘ s) (q ∘ s) (fun _ => fin _) (fun _ => tree _) (fun _ => hq _)
  refine ⟨i,j,lt,B,?_,sep,adj⟩
  intro x hx
  obtain ⟨z,hz,e,le⟩ := col x hx
  exact ⟨(loc x hx).1,(loc x hx).2,z,hz,le,e.symm⟩

end

section

theorem support_cons (U : Set ℕ) (l : List (Set ℕ)) :
    let supportList (l : List (Set ℕ)) : Set ℕ := {x | ∃ A ∈ l, x ∈ A}
    supportList (U :: l) = U ∪ supportList l := by
  intro supportList
  ext x
  simp only [supportList,Set.mem_ofPred_eq,List.mem_cons,Set.mem_union]
  constructor
  · rintro ⟨A,rfl | h,hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨A,h,hx⟩
  · rintro (hx | ⟨A,h,hx⟩)
    · exact ⟨U,Or.inl rfl,hx⟩
    · exact ⟨A,Or.inr h,hx⟩

theorem apart_support {G : SimpleGraph ℕ} {U : Set ℕ} {l : List (Set ℕ)} :
    let Apart (G : SimpleGraph ℕ) (U V : Set ℕ) : Prop :=
      Disjoint U V ∧ ∀ x ∈ U, ∀ y ∈ V, ¬ G.Adj x y
    let supportList (l : List (Set ℕ)) : Set ℕ := {x | ∃ A ∈ l, x ∈ A}
    ∀ (_ : ∀ V ∈ l, Apart G U V),
    Apart G U (supportList l) := by
  intro Apart supportList h
  constructor
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨V,hv,xv⟩
    exact Set.disjoint_left.mp (h V hv).1 hx xv
  · rintro x hx y ⟨V,hv,yv⟩
    exact (h V hv).2 x hx y yv

end

section
variable {G : SimpleGraph ℕ} {w : ℕ → ℕ} {D : Type} {c : ℕ → D} {U V X Y : Set ℕ}

theorem labelPreorder (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    IsPreorder (Set ℕ) (LabelModel G w c) := by
  intro LabelModel
  exact {
    refl U := ⟨fun x => {x},fun x hx => ⟨Set.singleton_subset_iff.mpr hx,
        Connected.of_subsingleton,x,rfl,le_rfl,rfl⟩,
      fun _ _ _ _ ne => Set.disjoint_singleton.mpr ne,fun x _ y _ e => ⟨x,rfl,y,rfl,e⟩⟩
    trans := by
      rintro A B Z ⟨P,loc,sep,join⟩ ⟨Q,into,dj,edge⟩
      refine ⟨fun x => {z | ∃ a ∈ P x, z ∈ Q a},?_,?_,?_⟩
      · intro x hx
        obtain ⟨sub,con,y,hy,le,col⟩ := loc x hx
        obtain ⟨_,_,z,hz,le',col'⟩ := into y (sub hy)
        refine ⟨?_,expand_patch con (fun a ha => (into _ (sub ha)).2.1)
          (fun a ha b hb => edge _ (sub ha) _ (sub hb)),z,⟨y,hy,hz⟩,le.trans le',col.trans col'⟩
        rintro v ⟨a,ha,hv⟩
        exact (into _ (sub ha)).1 hv
      · intro x hx y hy ne
        apply Set.disjoint_left.mpr
        rintro z ⟨a,ha,hza⟩ ⟨b,hb,hzb⟩
        have diff : a ≠ b := fun h => Set.disjoint_left.mp (sep x hx y hy ne) ha (h.symm ▸ hb)
        exact Set.disjoint_left.mp (dj _ ((loc x hx).1 ha) _ ((loc y hy).1 hb) diff) hza hzb
      · intro x hx y hy e
        obtain ⟨a,ha,b,hb,h⟩ := join x hx y hy e
        obtain ⟨u,hu,v,hv,h'⟩ := edge a ((loc x hx).1 ha) b ((loc y hy).1 hb) h
        exact ⟨u,⟨a,ha,hu⟩,v,⟨b,hb,hv⟩,h'⟩ }

theorem enlargeLabelModel :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    ∀ (_ : LabelModel G w c U X) (_ : X ⊆ Y),
    LabelModel G w c U Y := by
  intro LabelModel h sub
  obtain ⟨B,inc,dis,edges⟩ := h
  exact ⟨B,fun x hx => ⟨(inc x hx).1.trans sub,(inc x hx).2⟩,dis,edges⟩

theorem unionLabelModels :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let Apart (G : SimpleGraph ℕ) (U V : Set ℕ) : Prop :=
      Disjoint U V ∧ ∀ x ∈ U, ∀ y ∈ V, ¬ G.Adj x y
    ∀ (_ : LabelModel G w c U X) (_ : LabelModel G w c V Y) (_ : Apart G U V) (_ : Disjoint X Y),
    LabelModel G w c (U ∪ V) (X ∪ Y) := by
  intro LabelModel Apart p q sep dis
  classical
  obtain ⟨B,loc,dj,edge⟩ := p
  obtain ⟨C,loc',dj',edge'⟩ := q
  let A (x : ℕ) := if x ∈ U then B x else C x
  have hu (x) (hx : x ∈ U) : A x = B x := if_pos hx
  have hv (x) (hx : x ∈ V) : A x = C x :=
    if_neg (fun h => Set.disjoint_left.mp sep.1 h hx)
  refine ⟨A,?_,?_,?_⟩
  · rintro x (hx|hx)
    · rw [hu x hx]
      exact ⟨(loc x hx).1.trans Set.subset_union_left,(loc x hx).2⟩
    · rw [hv x hx]
      exact ⟨(loc' x hx).1.trans Set.subset_union_right,(loc' x hx).2⟩
  · rintro x (hx|hx) y (hy|hy) ne
    · rw [hu x hx,hu y hy]
      exact dj x hx y hy ne
    · rw [hu x hx,hv y hy]
      exact dis.mono (loc x hx).1 (loc' y hy).1
    · rw [hv x hx,hu y hy]
      exact dis.symm.mono (loc' x hx).1 (loc y hy).1
    · rw [hv x hx,hv y hy]
      exact dj' x hx y hy ne
  · rintro x (hx|hx) y (hy|hy) e
    · rw [hu x hx,hu y hy]
      exact edge x hx y hy e
    · exact (sep.2 x hx y hy e).elim
    · exact (sep.2 y hy x hx e.symm).elim
    · rw [hv x hx,hv y hy]
      exact edge' x hx y hy e

theorem assembleModels {l m : List (Set ℕ)} :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let Apart (G : SimpleGraph ℕ) (U V : Set ℕ) : Prop :=
      Disjoint U V ∧ ∀ x ∈ U, ∀ y ∈ V, ¬ G.Adj x y
    let supportList (l : List (Set ℕ)) : Set ℕ := {x | ∃ A ∈ l, x ∈ A}
    ∀ (_ : List.SublistForall₂ (LabelModel G w c) l m) (_ : l.Pairwise (Apart G))
      (_ : m.Pairwise (Apart G)),
    LabelModel G w c (supportList l) (supportList m) := by
  intro LabelModel Apart supportList matchup hl hm
  have step (U : Set ℕ) (xs : List (Set ℕ)) :
      supportList (U :: xs) = U ∪ supportList xs := support_cons U xs
  induction matchup with
  | nil =>
    rw [show supportList [] = ∅ by ext x; simp [supportList]]
    exact ⟨fun x => {x},fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
  | cons h _ ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hl
    obtain ⟨h3,h4⟩ := List.pairwise_cons.mp hm
    rw [step,step]
    exact unionLabelModels h (ih h2 h4) (apart_support h1) (apart_support h3).1
  | cons_right _ ih =>
    rw [step]
    exact enlargeLabelModel (ih hl (List.pairwise_cons.mp hm).2) Set.subset_union_right

theorem componentList (G : SimpleGraph ℕ) (S : Set ℕ) (fin : S.Finite) :
    let Apart (G : SimpleGraph ℕ) (U V : Set ℕ) : Prop :=
      Disjoint U V ∧ ∀ x ∈ U, ∀ y ∈ V, ¬ G.Adj x y
    let supportList (l : List (Set ℕ)) : Set ℕ := {x | ∃ A ∈ l, x ∈ A}
    ∃ L : List (Set ℕ), S = supportList L ∧ L.Pairwise (Apart G) ∧
      ∀ U ∈ L, U ⊆ S ∧ (G.induce U).Connected := by
  intro Apart supportList
  classical
  let H := G.induce S
  have : Finite S := fin
  let P (a : H.ConnectedComponent) : Set ℕ := Subtype.val '' a.supp
  have sub (a) : P a ⊆ S := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have cl (a) : ∀ x ∈ P a, ∀ y ∈ S, G.Adj x y → y ∈ P a := by
    rintro _ ⟨x,hx,rfl⟩ y hy e
    exact ⟨⟨y,hy⟩,a.mem_supp_of_adj_mem_supp hx e,rfl⟩
  let A := (Set.finite_range P).toFinset
  have mem (U : Set ℕ) : U ∈ A.toList ↔ ∃ a, P a = U := by
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    rfl
  refine ⟨A.toList,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      let a : S := ⟨x,hx⟩
      let b := H.connectedComponentMk a
      exact ⟨P b,(mem _).mpr ⟨b,rfl⟩,a,rfl,rfl⟩
    · rintro ⟨U,hU,hu⟩
      obtain ⟨a,rfl⟩ := (mem U).mp hU
      exact sub a hu
  · apply A.nodup_toList.pairwise_of_forall_ne
    intro U hu V hv ne
    obtain ⟨a,rfl⟩ := (mem _).mp hu
    obtain ⟨b,rfl⟩ := (mem _).mp hv
    have dj : Disjoint (P a) (P b) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
      have : y = x := Subtype.ext eq
      subst y
      exact ne (congrArg P (ConnectedComponent.eq_of_common_vertex hx hy))
    exact ⟨dj,fun x hx y hy e => Set.disjoint_left.mp dj (cl a x hx y (sub b hy) e) hy⟩
  · intro U hu
    obtain ⟨a,rfl⟩ := (mem U).mp hu
    exact ⟨sub a,WeightedTree.connected_image a.connected_toSimpleGraph⟩

end

section

theorem sameListApart {G : SimpleGraph ℕ} {L : List (Set ℕ)} :
    let Apart (G : SimpleGraph ℕ) (U V : Set ℕ) : Prop :=
      Disjoint U V ∧ ∀ x ∈ U, ∀ y ∈ V, ¬ G.Adj x y
    ∀ (_ : L.Pairwise (Apart G)) {U V : Set ℕ} (_ : U ∈ L) (_ : V ∈ L) (_ : U ≠ V),
    Disjoint U V := by
  intro Apart h U V hu hv ne
  induction L with
  | nil => simp at hu
  | cons A L ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with rfl | hU <;> rcases List.mem_cons.mp hv with rfl | hV
    · exact (ne rfl).elim
    · exact (head _ hV).1
    · exact (head _ hU).1.symm
    · exact ih tail hU hV

-- Compare the lists of connected components using Higman and assemble their branch sets.
theorem componentPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) (fin : ∀ n, (P n).Finite)
    (dis : Pairwise fun i j => Disjoint (P i) (P j)) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    ∀ (_ : ∀ V : ℕ → Set ℕ, (∀ i, ∃ n, V i ⊆ P n) →
      (Pairwise fun i j => Disjoint (V i) (V j)) →
      (∀ i, (G.induce (V i)).Connected) → LabelPairs G w V),
    LabelPairs G w P := by
  intro GoodPairs LabelModel LabelPairs connected
  classical
  choose L cover apart comp using fun n => componentList G (P n) (fin n)
  intro D _ c s _
  let X := {U | ∃ i, U ∈ L i}
  have pre := labelPreorder G w c
  have ok : X.PartiallyWellOrderedOn (LabelModel G w c) := by
    rw [Set.partiallyWellOrderedOn_iff_exists_lt]
    intro V hv
    change ∀ i, ∃ n, V i ∈ L n at hv
    choose n hn using hv
    by_cases dupe : ∃ i j, i < j ∧ V i = V j
    · obtain ⟨i,j,lt,eq⟩ := dupe
      exact ⟨i,j,lt,eq ▸ pre.refl _⟩
    have sub (i : ℕ) : V i ⊆ P (n i) := (comp _ _ (hn i)).1
    have dist : Pairwise fun i j => Disjoint (V i) (V j) := by
      intro i j ne
      by_cases eq : n i = n j
      · have diff : V i ≠ V j := by
          intro h
          exact (lt_or_gt_of_ne ne).elim (fun l => dupe ⟨i,j,l,h⟩) (fun l => dupe ⟨j,i,l,h.symm⟩)
        exact sameListApart (apart _) (hn i) (eq.symm ▸ hn j) diff
      · exact (dis eq).mono (sub i) (sub j)
    exact connected V (fun i => ⟨_,sub i⟩) dist (fun i => (comp _ _ (hn i)).2) D c id strictMono_id
  have lists := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (LabelModel G w c) ok
  obtain ⟨i,j,lt,h⟩ := lists.exists_lt (f := L ∘ s) (fun i U hu => ⟨s i,hu⟩)
  refine ⟨i,j,lt,?_⟩
  change LabelModel G w c (P (s i)) (P (s j))
  rw [cover,cover]
  exact assembleModels h (apart _) (apart _)

theorem forestPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) (fin : ∀ n, (P n).Finite)
    (dis : Pairwise fun i j => Disjoint (P i) (P j)) (acyc : ∀ n, (G.induce (P n)).IsAcyclic) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    LabelPairs G w P := by
  intro GoodPairs LabelModel LabelPairs
  apply componentPairs G w P fin dis
  intro V sub _ conn
  choose n hn using sub
  exact treePairs G w V (fun i => (fin _).subset (hn i))
    (fun i => ⟨conn i,acyclic_sub (acyc (n i)) (hn i)⟩)

end

section

theorem restoreApex {D : Type} {G : SimpleGraph ℕ} {w : ℕ → ℕ} {c : ℕ → D} {d : ℕ → Prop} {U V : Set ℕ} {a b : ℕ}
    (_ha : a ∈ U) (hb : b ∈ V) (le : w a ≤ w b) (col : c a = c b)
    (left : ∀ x ∈ U, d x ↔ G.Adj x a) (right : ∀ x ∈ V, d x ↔ G.Adj x b) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    ∀ (_ : LabelModel G w (fun x => (c x,d x)) (U \ {a}) (V \ {b})),
    LabelModel G w c U V := by
  intro LabelModel tail
  obtain ⟨B,loc,dis,edge⟩ := tail
  let C (x : ℕ) : Set ℕ := if x = a then {b} else B x
  have root : C a = {b} := if_pos rfl
  have other (x : ℕ) (h : x ≠ a) : C x = B x := if_neg h
  have touch {x : ℕ} (hx : x ∈ U) (e : G.Adj x a) :
      ∃ y ∈ C x, G.Adj y b := by
    obtain ⟨sub,_,y,hy,_,eq⟩ := loc x ⟨hx,e.ne⟩
    rw [other x e.ne]
    exact ⟨y,hy,(right y (sub hy).1).mp ((congrArg Prod.snd eq).mp ((left _ hx).mpr e))⟩
  have away {x : ℕ} (hx : x ∈ U) (h : x ≠ a) : Disjoint (C x) (C a) := by
    rw [other x h,root,Set.disjoint_singleton_right]
    exact fun hm => (loc x ⟨hx,h⟩).1 hm |>.2 rfl
  refine ⟨C,?_,?_,?_⟩
  · intro x hx
    by_cases eq : x = a
    · subst x
      rw [root]
      exact ⟨Set.singleton_subset_iff.mpr hb,Connected.of_subsingleton,b,rfl,le,col⟩
    · rw [other x eq]
      obtain ⟨sub,con,y,hy,le',col'⟩ := loc x ⟨hx,eq⟩
      exact ⟨sub.trans Set.sdiff_subset,con,y,hy,le',congrArg Prod.fst col'⟩
  · intro x hx y hy ne
    by_cases eq : x = a
    · subst x
      exact (away hy ne.symm).symm
    by_cases eq' : y = a
    · subst y
      exact away hx ne
    rw [other x eq,other y eq']
    exact dis _ ⟨hx,eq⟩ _ ⟨hy,eq'⟩ ne
  · intro x hx y hy e
    by_cases eq : x = a
    · subst x
      obtain ⟨z,hz,h⟩ := touch hy e.symm
      exact ⟨b,by rw [root]; rfl,z,hz,h.symm⟩
    by_cases eq' : y = a
    · subst y
      obtain ⟨z,hz,h⟩ := touch hx e
      exact ⟨z,hz,b,by rw [root]; rfl,h⟩
    rw [other x eq,other y eq']
    exact edge _ ⟨hx,eq⟩ _ ⟨hy,eq'⟩ e

-- Restore a deleted vertex after recording its neighbourhood by a bit in each colour.
theorem apexPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ)
    (dis : Pairwise fun i j => Disjoint (P i) (P j)) (a : ℕ → ℕ) (ha : ∀ i, a i ∈ P i) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    ∀ (_ : LabelPairs G w (fun i => P i \ {a i})),
    LabelPairs G w P := by
  intro GoodPairs LabelModel LabelPairs tails D _ c s hs
  let d (x : ℕ) := ∃ i, x ∈ P i ∧ G.Adj x (a i)
  have mark (i : ℕ) (x : ℕ) (hx : x ∈ P i) : d x ↔ G.Adj x (a i) := by
    constructor
    · rintro ⟨j,hj,e⟩
      have eq : i = j := by
        by_contra ne
        exact Set.disjoint_left.mp (dis ne) hx hj
      exact eq.symm ▸ e
    · exact fun e => ⟨i,hx,e⟩
  obtain ⟨t,ht⟩ := constantSubseq (fun i => c (a (s i)))
  obtain ⟨u,hu⟩ := monotoneRoots (fun i => w (a (s (t i))))
  have strict := t.strictMono.comp u.strictMono
  obtain ⟨i,j,lt,h⟩ := tails (D × Prop) (fun x => (c x,d x)) _ (hs.comp strict)
  exact ⟨t (u i),t (u j),strict lt,restoreApex (ha _) (ha _) (hu lt.le)
    ((ht (u i)).trans (ht (u j)).symm) (mark _) (mark _) h⟩

-- Each round deletes one vertex from each connected piece. At depth zero only forests remain.
theorem eliminationPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (n : ℕ) (P : ℕ → Set ℕ) (fin : ∀ i, (P i).Finite)
    (dis : Pairwise fun i j => Disjoint (P i) (P j)) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    let ToForest (G : SimpleGraph ℕ) : ℕ → Set ℕ → Prop :=
      Nat.rec (motive := fun _ => Set ℕ → Prop) (fun S => (G.induce S).IsAcyclic)
        (fun _ prev S => ∀ U ⊆ S, (G.induce U).Connected → ∃ a ∈ U, prev (U \ {a}))
    ∀ (_ : ∀ i, ToForest G n (P i)),
    LabelPairs G w P := by
  intro GoodPairs LabelModel LabelPairs ToForest small
  induction n generalizing P with
  | zero => exact forestPairs G w P fin dis small
  | succ n ih =>
    apply componentPairs G w P fin dis
    intro V sub apart con
    choose k hk using sub
    choose a ha below using fun i => small (k i) (V i) (hk i) (con i)
    apply apexPairs G w V apart a ha
    exact ih _ (fun i => ((fin _).subset (hk i)).sdiff)
      (fun _ _ h => (apart h).mono Set.sdiff_subset Set.sdiff_subset) below

theorem feedbackBound (G : SimpleGraph ℕ) (n : ℕ) (S : Set ℕ) (T : Finset ℕ) (size : T.card ≤ n)
    (forest : (G.induce (S \ (T : Set ℕ))).IsAcyclic) :
    let ToForest (G : SimpleGraph ℕ) : ℕ → Set ℕ → Prop :=
      Nat.rec (motive := fun _ => Set ℕ → Prop) (fun S => (G.induce S).IsAcyclic)
        (fun _ prev S => ∀ U ⊆ S, (G.induce U).Connected → ∃ a ∈ U, prev (U \ {a}))
    ToForest G n S := by
  intro ToForest
  induction n generalizing S T with
  | zero =>
    have eq : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    rw [eq,Finset.coe_empty,Set.sdiff_empty] at forest
    exact forest
  | succ n ih =>
    intro U sub con
    by_cases ex : ∃ a ∈ U, a ∈ T
    · obtain ⟨a,ha,mem⟩ := ex
      refine ⟨a,ha,ih _ (T.erase a) ?_ (acyclic_sub forest ?_)⟩
      · rw [Finset.card_erase_of_mem mem]
        omega
      · rintro x ⟨⟨hx,ne⟩,off⟩
        exact ⟨sub hx,fun h => off (Finset.mem_erase.mpr ⟨ne,h⟩)⟩
    · obtain ⟨a,ha⟩ := Set.nonempty_coe_sort.mp con.nonempty
      refine ⟨a,ha,ih _ ∅ (by simp) (acyclic_sub forest ?_)⟩
      exact fun x hx => ⟨sub hx.1.1,fun h => ex ⟨x,hx.1.1,h⟩⟩

end

section

theorem subsequenceSplit (a : ℕ → ℕ) :
    ∃ s : ℕ ↪o ℕ, StrictMono (fun i => a (s i)) ∨ ∃ N, ∀ i, a (s i) ≤ N := by
  obtain ⟨s,up | down⟩ := exists_increasing_or_nonincreasing_subseq' (· < ·) a
  · exact ⟨s,Or.inl (strictMono_nat_of_lt_succ up)⟩
  · refine ⟨s,Or.inr ⟨a (s 0),fun i => ?_⟩⟩
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · exact le_rfl
    · exact not_lt.mp (down 0 i pos)

theorem feedbackRanks (G : SimpleGraph ℕ) (P : ℕ → Set ℕ) (fin : ∀ i, (P i).Finite) :
    ∃ r : ℕ → ℕ, (∀ i, ∃ T : Finset ℕ, T.card ≤ r i ∧
        (G.induce (P i \ (T : Set ℕ))).IsAcyclic) ∧
      ∀ i (T : Finset ℕ), (G.induce (P i \ (T : Set ℕ))).IsAcyclic → r i ≤ T.card := by
  classical
  have ex (i : ℕ) : ∃ n, ∃ T : Finset ℕ, T.card ≤ n ∧
      (G.induce (P i \ (T : Set ℕ))).IsAcyclic := by
    refine ⟨_,(fin i).toFinset,le_rfl,?_⟩
    rw [(fin i).coe_toFinset,Set.sdiff_self]
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro x
    exact x.property.elim
  exact ⟨fun i => Nat.find (ex i),fun i => Nat.find_spec (ex i),
    fun i T h => Nat.find_min' (ex i) ⟨T,le_rfl,h⟩⟩

end

/-!
### Comparing graphs with bounded coloured partitions

Fix a vertex colouring on each finite support once and for all. Every
induced subset of order at least two must split into at least two nonempty
parts. Between different parts, adjacency depends only on the two part
numbers and the two fixed colours. Both the partition and the table may
change with the subset. The recursion depth need not be bounded.
-/

section

-- A minimal bad sequence has well-quasi-ordered proper subpieces.
-- Adaptation of the minimality argument in rooted_wqo, credited above.
theorem properSubsets {R : Set ℕ → Set ℕ → Prop} [IsPreorder (Set ℕ) R]
    (X : Set (Set ℕ)) (finite : ∀ U ∈ X, U.Finite)
    (down : ∀ U ∈ X, ∀ V ⊆ U, V ∈ X) (introR : ∀ U V, U ⊆ V → R U V)
    {f : ℕ → Set ℕ} (hf : Set.PartiallyWellOrderedOn.IsBadSeq R X f)
    (minimal : ∀ n, Set.PartiallyWellOrderedOn.IsMinBadSeq R Set.ncard X n f) :
    {U | ∃ i, U ⊂ f i}.PartiallyWellOrderedOn R := by
  classical
  rw [Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq]
  intro g hg
  choose p hp using (show ∀ n, ∃ i, g n ⊂ f i from hg.1)
  have existsP : ∃ k, k ∈ Set.range p := Set.range_nonempty _
  let k := Nat.find existsP
  obtain ⟨t,ht⟩ := (show k ∈ Set.range p from Nat.find_spec existsP)
  have lb {i : ℕ} (h : i ∈ Set.range p) : k ≤ i := Nat.find_min' existsP h
  let u (i : ℕ) := if i < k then f i else g (t + (i-k))
  apply minimal k u (fun i h => (if_pos h).symm)
  · have h := Set.ncard_lt_ncard (hp t) (finite _ (hf.1 _))
    rw [ht] at h
    simpa [u] using h
  refine ⟨?_,?_⟩
  · intro i
    dsimp only [u]
    split
    · exact hf.1 _
    · exact down _ (hf.1 _) _ (hp _).1
  intro i j ij e
  by_cases hj : j < k
  · exact hf.2 i j ij (by simpa only [u,if_pos hj,if_pos (ij.trans hj)] using e)
  by_cases hi : i < k
  · let n := t + (j-k)
    have e' : R (f i) (g n) := by simpa only [u,if_pos hi,if_neg hj] using e
    exact hf.2 i (p n) (hi.trans_le (lb (Set.mem_range_self n)))
      (_root_.trans e' (introR _ _ (hp n).1))
  exact hg.2 (t+(i-k)) (t+(j-k)) (by omega)
    (by simpa only [u,if_neg hi,if_neg hj] using e)

-- Same-block edges come from the local models. Cross-block edges use the
-- pair of representatives carrying the fixed vertex colours at their ends.
theorem mergeParts {D I : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D) (a : ℕ → I) {U V : Set ℕ}
    {d e : ℕ → I} (M : I → I → I → I → Prop)
    (left : ∀ x ∈ U, ∀ y ∈ U, d x ≠ d y → (G.Adj x y ↔ M (d x) (a x) (d y) (a y)))
    (right : ∀ x ∈ V, ∀ y ∈ V, e x ≠ e y → (G.Adj x y ↔ M (e x) (a x) (e y) (a y))) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    ∀ (_ : ∀ i, LabelModel G w (fun x => (c x,a x))
       {x | x ∈ U ∧ d x = i} {x | x ∈ V ∧ e x = i}),
    LabelModel G w (fun x => (c x,a x)) U V := by
  intro LabelModel each
  choose B inc dj edge using each
  refine ⟨fun x => B (d x) x,?_,?_,?_⟩
  · intro x hx
    have p := inc (d x) x ⟨hx,rfl⟩
    exact ⟨fun _ h => (p.1 h).1,p.2⟩
  · intro x hx y hy ne
    by_cases eq : d x = d y
    · dsimp only
      rw [eq]
      exact dj _ _ ⟨hx,eq⟩ _ ⟨hy,rfl⟩ ne
    apply Set.disjoint_left.mpr
    intro z hz gz
    exact eq (((inc (d x) x ⟨hx,rfl⟩).1 hz).2.symm.trans ((inc (d y) y ⟨hy,rfl⟩).1 gz).2)
  · intro x hx y hy adj
    by_cases eq : d x = d y
    · dsimp only
      rw [eq]
      exact edge _ _ ⟨hx,eq⟩ _ ⟨hy,rfl⟩ adj
    obtain ⟨u,hu,_,eu⟩ := (inc (d x) x ⟨hx,rfl⟩).2.2
    obtain ⟨v,hv,_,ev⟩ := (inc (d y) y ⟨hy,rfl⟩).2.2
    obtain ⟨su,du⟩ := (inc (d x) x ⟨hx,rfl⟩).1 hu
    obtain ⟨sv,dv⟩ := (inc (d y) y ⟨hy,rfl⟩).1 hv
    have au : a x = a u := (Prod.mk.inj eu).2
    have av : a y = a v := (Prod.mk.inj ev).2
    refine ⟨u,hu,v,hv,(right u su v sv (by rwa [du,dv])).mpr ?_⟩
    rw [du,dv,← au,← av]
    exact (left x hx y hy eq).mp adj

-- Pass to a single finite contact table. Use a product of the orders on
-- proper subpieces to compare the children of two different pieces.
set_option maxHeartbeats 800000 in
theorem splitWqo {D : Type} [Finite D] (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D) (k : ℕ) (a : ℕ → Fin (k+2))
    (X : Set (Set ℕ)) (fin : ∀ U ∈ X, U.Finite) (down : ∀ U ∈ X, ∀ V ⊆ U, V ∈ X)
    (split : ∀ U ∈ X, 1 < U.ncard →
      ∃ (d : ℕ → Fin (k+2)) (M : Fin (k+2) → Fin (k+2) → Fin (k+2) → Fin (k+2) → Prop),
        (∃ x ∈ U, ∃ y ∈ U, d x ≠ d y) ∧
        ∀ x ∈ U, ∀ y ∈ U, d x ≠ d y → (G.Adj x y ↔ M (d x) (a x) (d y) (a y))) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    X.PartiallyWellOrderedOn (LabelModel G w (fun x => (c x,a x))) := by
  intro LabelModel
  classical
  let col (x : ℕ) := (c x,a x)
  let R := LabelModel G w col
  have pre : IsPreorder (Set ℕ) R := labelPreorder G w col
  have subR (U V : Set ℕ) (sub : U ⊆ V) : R U V :=
    enlargeLabelModel (pre.refl U) sub
  change X.PartiallyWellOrderedOn R
  rw [Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq Set.ncard]
  rintro ⟨f,hf,minimal⟩
  have small := properSubsets X fin down subR hf minimal
  obtain ⟨s,up | ⟨n,h⟩⟩ := subsequenceSplit (fun i => (f i).ncard)
  · let L (i : ℕ) := f (s (i+2))
    have big (i : ℕ) : 1 < (L i).ncard :=
      lt_of_lt_of_le (by omega : 1 < i + 2) (up.id_le _)
    choose d M diff template using fun i => split (L i) (hf.1 _) (big i)
    let B (i : ℕ) (b : Fin (k+2)) := {x | x ∈ L i ∧ d i x = b}
    have proper (i : ℕ) (b : Fin (k+2)) : B i b ⊂ L i := by
      refine ⟨fun _ h => h.1,fun bad => ?_⟩
      obtain ⟨x,hx,y,hy,ne⟩ := diff i
      exact ne ((bad hx).2.trans (bad hy).2.symm)
    obtain ⟨t,ht⟩ := constantSubseq M
    have products := Set.PartiallyWellOrderedOn.pi
      (α := fun _ : Fin (k+2) => Set ℕ) (r := fun _ => R)
      (s := fun _ => {U | ∃ i, U ⊂ f i}) (fun _ => small)
    obtain ⟨i,j,lt,links⟩ := products.exists_lt (f := B ∘ t)
      (fun n b _ => ⟨s (t n+2),proper _ b⟩)
    have order := s.strictMono (Nat.add_lt_add_right (t.strictMono lt) 2)
    apply hf.2 _ _ order
    have right := template (t j)
    rw [show M (t j) = M (t i) from (ht j).trans (ht i).symm] at right
    exact mergeParts G w c a _ (template (t i)) right links
  · obtain ⟨i,j,lt,pair⟩ := boundedLabelPair G w col (f ∘ s)
      (fun i => fin _ (hf.1 _)) n h
    exact hf.2 _ _ (s.strictMono lt) pair

-- Disjoint supports let us combine the individual colourings into one.
theorem splitPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) (fin : ∀ i, (P i).Finite)
    (apart : Pairwise fun i j => Disjoint (P i) (P j)) (k : ℕ) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    let CanDivide (G : SimpleGraph ℕ) (k : ℕ) (S : Set ℕ) : Prop :=
      ∃ a : ℕ → Fin (k+2), ∀ U ⊆ S, 1 < U.ncard →
        ∃ (d : ℕ → Fin (k+2)) (M : Fin (k+2) → Fin (k+2) → Fin (k+2) → Fin (k+2) → Prop),
          (∃ x ∈ U, ∃ y ∈ U, d x ≠ d y) ∧
          ∀ x ∈ U, ∀ y ∈ U, d x ≠ d y → (G.Adj x y ↔ M (d x) (a x) (d y) (a y))
    ∀ (_ : ∀ i, CanDivide G k (P i)),
    LabelPairs G w P := by
  intro GoodPairs LabelModel LabelPairs CanDivide easy
  classical
  choose tag cut using easy
  let a (x : ℕ) : Fin (k+2) :=
    if h : ∃ i, x ∈ P i then tag h.choose x else 0
  have atPiece (i x : ℕ) (hx : x ∈ P i) : a x = tag i x := by
    have h : ∃ n, x ∈ P n := ⟨i,hx⟩
    have same : h.choose = i := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) h.choose_spec hx
    simp only [a,dif_pos h,same]
  let X := {U | ∃ i, U ⊆ P i}
  have finite : ∀ U ∈ X, U.Finite := fun _ ⟨i,sub⟩ => (fin i).subset sub
  have down : ∀ U ∈ X, ∀ V ⊆ U, V ∈ X :=
    fun _ ⟨i,h⟩ _ sub => ⟨i,sub.trans h⟩
  intro D _ c s _
  have pw := splitWqo G w c k a X finite down (by
    rintro U ⟨i,sub⟩ size
    obtain ⟨d,M,h1,h2⟩ := cut i U sub size
    refine ⟨d,M,h1,?_⟩
    intro x hx y hy ne
    rw [atPiece i x (sub hx),atPiece i y (sub hy)]
    exact h2 x hx y hy ne)
  obtain ⟨i,j,lt,B,inc,dj,edge⟩ := pw.exists_lt (f := P ∘ s)
    (fun n => ⟨s n,Set.Subset.rfl⟩)
  refine ⟨i,j,lt,B,?_,dj,edge⟩
  intro x hx
  obtain ⟨sub,conn,y,hy,le,eq⟩ := inc x hx
  exact ⟨sub,conn,y,hy,le,(Prod.mk.inj eq).1⟩

theorem sparseAlternative (B : ℕ → ℕ → Prop) :
    (∃ k, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, B k (s i)) ∨
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ¬ B i (s i) := by
  classical
  by_cases often : ∃ k, ∀ N, ∃ n > N, B k n
  · obtain ⟨k,hk⟩ := often
    obtain ⟨t,ht,ok⟩ := Nat.exists_strictMono_subsequence hk
    exact Or.inl ⟨k,t,ht,ok⟩
  have far (i N : ℕ) : ∃ n > N, ¬ B i n := by
    by_contra! h
    exact often ⟨i,fun l => ⟨N+l+1,by omega,h _ (by omega)⟩⟩
  choose pick gt bad using far
  let s : ℕ → ℕ := Nat.rec (pick 0 0) (fun i n => pick (i+1) n)
  refine Or.inr ⟨s,strictMono_nat_of_lt_succ (fun i => gt (i+1) (s i)),?_⟩
  rintro (_ | i)
  · exact bad 0 0
  · exact bad (i+1) (s i)

/-!
### Common neighbours and disjoint length-two paths

If the minimum common-neighbour count grows, thin the sequence so
that every later graph has room for a distinct intermediate vertex
for each ordered pair of an earlier graph. Higman's lemma on the
lists of vertices first matches all weights and colours injectively.
The intermediate vertices then realise the edges without reusing
a vertex or consuming a representative.
-/

theorem pickFresh {α : Type} (A : Finset α) (Z : Finset ℕ) (S : α → Finset ℕ)
    (large : ∀ a ∈ A, A.card + Z.card ≤ (S a).card) :
    ∃ f : α → ℕ, Set.InjOn f (A : Set α) ∧ ∀ a ∈ A, f a ∈ S a ∧ f a ∉ Z := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert a A ha ih =>
    have step := Finset.card_insert_of_notMem ha
    obtain ⟨f,inj,ok⟩ := ih (fun x hx => by
      have h := large x (Finset.mem_insert_of_mem hx)
      omega)
    have bound := large a (Finset.mem_insert_self _ _)
    have miss : ¬ S a ⊆ Z ∪ A.image f := by
      intro sub
      have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have c : (A.image f).card ≤ A.card := Finset.card_image_le
      omega
    obtain ⟨z,hz,off⟩ := Finset.not_subset.mp miss
    have no (x : α) (hx : x ∈ A) : z ≠ f x :=
      fun eq => off (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,eq.symm⟩))
    let g (x : α) := if x = a then z else f x
    have keep (x) (hx : x ∈ A) : g x = f x :=
      if_neg (fun eq : x = a => ha (eq ▸ hx))
    refine ⟨g,?_,?_⟩
    · intro x hx y hy eq
      have base : g a = z := if_pos rfl
      rcases Finset.mem_insert.mp hx with hx' | hx'
      · subst x
        rcases Finset.mem_insert.mp hy with hy' | hy'
        · exact hy'.symm
        exact (no y hy' (by rwa [base,keep y hy'] at eq)).elim
      rcases Finset.mem_insert.mp hy with hy' | hy'
      · subst y
        rw [keep x hx',base] at eq
        exact (no x hx' eq.symm).elim
      exact inj hx' hy' (by rwa [keep _ hx',keep _ hy'] at eq)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa only [g,if_pos rfl] using
        (show z ∈ S x ∧ z ∉ Z from ⟨hz,fun h => off (Finset.mem_union_left _ h)⟩)
    rw [keep x hx]
    exact ok _ hx

theorem matchLabels (A : ℕ → Finset ℕ) (w : ℕ → ℕ) {D : Type} [Finite D] (c : ℕ → D) :
    ∃ i j, i < j ∧ ∃ f : ℕ → ℕ, Set.InjOn f (A i : Set ℕ) ∧
      ∀ x ∈ A i, f x ∈ A j ∧ w x ≤ w (f x) ∧ c x = c (f x) := by
  let R (x y : ℕ) := w x ≤ w y ∧ c x = c y
  have wn : (Set.univ : Set ℕ).PartiallyWellOrderedOn (· ≤ ·) :=
    Set.partiallyWellOrderedOn_univ_iff.mpr wellQuasiOrdered_le
  have wc : (Set.univ : Set D).PartiallyWellOrderedOn Eq :=
    Set.partiallyWellOrderedOn_univ_iff.mpr (Finite.wellQuasiOrdered Eq)
  have wr : (Set.univ : Set ℕ).PartiallyWellOrderedOn R := by
    rw [Set.partiallyWellOrderedOn_iff_exists_lt]
    intro f _
    exact (wn.prod wc).exists_lt (f := fun i => (w (f i),c (f i))) (fun _ => ⟨trivial,trivial⟩)
  let : IsPreorder ℕ R := {
    refl _ := ⟨le_rfl,rfl⟩
    trans _ _ _ h g := ⟨h.1.trans g.1,h.2.trans g.2⟩ }
  have wl := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ R wr
  obtain ⟨i,j,lt,h⟩ := wl.exists_lt (f := fun n => (A n).toList) (fun _ _ _ => trivial)
  obtain ⟨m,hm,inj⟩ := sublist_match h (Finset.nodup_toList _) (Finset.nodup_toList _)
  refine ⟨i,j,lt,m,?_,?_⟩
  · exact fun _ x _ y => inj (Finset.mem_toList.mpr x) (Finset.mem_toList.mpr y)
  intro x hx
  obtain ⟨hit,ok⟩ := hm x (Finset.mem_toList.mpr hx)
  exact ⟨Finset.mem_toList.mp hit,ok⟩

theorem denseModel (G : SimpleGraph ℕ) (w : ℕ → ℕ) {D : Type} (c : ℕ → D)
    (U V : Finset ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f (U : Set ℕ))
    (ports : ∀ x ∈ U, f x ∈ V ∧ w x ≤ w (f x) ∧ c x = c (f x))
    (large : ∀ a ∈ V, ∀ b ∈ V, U.card * U.card + U.card ≤ {z ∈ (V : Set ℕ) | G.Adj a z ∧ G.Adj b z}.ncard) :
    ∃ B : ℕ → Set ℕ,
      (∀ x ∈ U, B x ⊆ ↑V ∧ (G.induce (B x)).Connected ∧
        ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) := by
  classical
  let S (p : ℕ × ℕ) := V.filter fun z => G.Adj (f p.1) z ∧ G.Adj (f p.2) z
  obtain ⟨g,dj,free⟩ := pickFresh (U ×ˢ U) (U.image f) S (by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    have eq : (↑(S (x,y)) : Set ℕ) =
        {z ∈ (V : Set ℕ) | G.Adj (f x) z ∧ G.Adj (f y) z} := by ext; simp [S]
    rw [Finset.card_product,← Set.ncard_coe_finset (S (x,y)),eq]
    apply le_trans _ (large _ (ports x hx).1 _ (ports y hy).1)
    exact Nat.add_le_add_left Finset.card_image_le _)
  have info (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      g (x,y) ∈ V ∧ G.Adj (f x) (g (x,y)) ∧ G.Adj (f y) (g (x,y)) :=
    Finset.mem_filter.mp (free (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)).1
  have diff (x) (hx : x ∈ U) (y) (hy : y ∈ U) (z) (hz : z ∈ U) : g (x,y) ≠ f z :=
    fun eq => (free (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)).2
      (Finset.mem_image.mpr ⟨z,hz,eq.symm⟩)
  let B (x : ℕ) := {z | z = f x ∨ ∃ t ∈ U, g (x,t) = z}
  refine ⟨B,?_,?_,?_⟩
  · intro x hx
    refine ⟨?_,?_,f x,Or.inl rfl,(ports x hx).2⟩
    · rintro z (rfl|⟨u,hu,rfl⟩)
      · exact (ports x hx).1
      exact (info x hx u hu).1
    apply (G.induce (B x)).connected_iff_exists_forall_reachable.mpr
    refine ⟨⟨f x,Or.inl rfl⟩,?_⟩
    rintro ⟨z,rfl|⟨u,hu,rfl⟩⟩
    · exact .rfl
    exact Adj.reachable (info x hx u hu).2.1
  · intro x hx y hy ne
    apply Set.disjoint_left.mpr
    rintro z (rfl|⟨a,ha,rfl⟩) h
    · rcases h with eq|⟨b,hb,eq⟩
      · exact ne (inj hx hy eq)
      exact diff _ hy _ hb _ hx eq
    rcases h with eq|⟨b,hb,eq⟩
    · exact diff _ hx _ ha _ hy eq
    exact ne (Prod.mk.inj (dj (Finset.mem_product.mpr ⟨hx,ha⟩)
      (Finset.mem_product.mpr ⟨hy,hb⟩) eq.symm)).1
  · intro x hx y hy _
    exact ⟨_,Or.inr ⟨y,hy,rfl⟩,_,Or.inl rfl,(info _ hx _ hy).2.2.symm⟩

theorem manyCommon (G : SimpleGraph ℕ) (w : ℕ → ℕ) {D : Type} [Finite D]
    (c : ℕ → D) (P : ℕ → Set ℕ) (fin : ∀ i, (P i).Finite)
    (large : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i,
      i ≤ {z ∈ P i | G.Adj x z ∧ G.Adj y z}.ncard) :
    ∃ i j, i < j ∧ ∃ B : ℕ → Set ℕ,
      (∀ x ∈ P i, B x ⊆ P j ∧ (G.induce (B x)).Connected ∧
        ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → Disjoint (B x) (B y)) ∧
      (∀ x ∈ P i, ∀ y ∈ P i, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b) := by
  classical
  let A (i) := (fin i).toFinset
  let s : ℕ → ℕ := Nat.rec 0 (fun _ n => n+1+(A n).card*(A n).card+(A n).card)
  have next (i : ℕ) : s (i+1) = s i+1+(A (s i)).card*(A (s i)).card+(A (s i)).card := rfl
  have inc := strictMono_nat_of_lt_succ (f := s) (by intro i; rw [next]; omega)
  obtain ⟨i,j,lt,f,inj,ok⟩ := matchLabels (A ∘ s) w c
  have b : (A (s i)).card*(A (s i)).card+(A (s i)).card ≤ s j := by
    apply le_trans _ (inc.monotone (show i+1 ≤ j from lt))
    rw [next]
    omega
  obtain ⟨M,h1,h2,h3⟩ := denseModel G w c (A (s i)) (A (s j)) f inj ok (by
    intro a ha d hd
    rw [show (↑(A (s j)) : Set ℕ) = P (s j) from (fin _).coe_toFinset]
    exact b.trans (large (s j) a ((fin _).mem_toFinset.mp ha) d ((fin _).mem_toFinset.mp hd)))
  refine ⟨s i,s j,inc lt,M,?_⟩
  simpa only [A,Set.Finite.mem_toFinset,Set.Finite.coe_toFinset] using And.intro h1 (And.intro h2 h3)

-- Thin the supports once more. Their feedback lower bounds can only grow.
theorem highFromSplit (high : H1) (G : SimpleGraph ℕ) (w : ℕ → ℕ) (D : Type) [Finite D] (c : ℕ → D) (P : ℕ → Set ℕ)
    (fin : ∀ i, (P i).Finite) (apart : Pairwise fun i j => Disjoint (P i) (P j))
    (conn : ∀ i, (G.induce (P i)).Connected) (inc : StrictMono (fun i => Nat.card ↥(P i)))
    (cycles : ∀ i (T : Finset ℕ), T.card ≤ i → ¬ (G.induce (P i \ (T : Set ℕ))).IsAcyclic) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    ∃ i j, i < j ∧ LabelModel G w c (P i) (P j) := by
  intro LabelModel
  let CanDivide (G : SimpleGraph ℕ) (k : ℕ) (S : Set ℕ) : Prop :=
    ∃ a : ℕ → Fin (k+2), ∀ U ⊆ S, 1 < U.ncard →
      ∃ (d : ℕ → Fin (k+2)) (M : Fin (k+2) → Fin (k+2) → Fin (k+2) → Fin (k+2) → Prop),
        (∃ x ∈ U, ∃ y ∈ U, d x ≠ d y) ∧
        ∀ x ∈ U, ∀ y ∈ U, d x ≠ d y → (G.Adj x y ↔ M (d x) (a x) (d y) (a y))
  let Small (k n : ℕ) := ∃ x ∈ P n, ∃ y ∈ P n,
    {z ∈ P n | G.Adj x z ∧ G.Adj y z}.ncard ≤ k
  rcases sparseAlternative Small with ⟨k,s,hs,low⟩ | ⟨s,hs,high⟩
  · rcases sparseAlternative (fun r i => CanDivide G r (P (s i))) with
      ⟨r,t,ht,ok⟩ | ⟨t,ht,bad⟩
    · obtain ⟨i,j,lt,h⟩ := splitPairs G w (P ∘ s ∘ t) (fun _ => fin _)
        (fun _ _ ne => apart ((hs.comp ht).injective.ne ne)) r ok D c id strictMono_id
      exact ⟨s (t i),s (t j),hs (ht lt),h⟩
    · obtain ⟨i,j,lt,h⟩ := high G w D c (P ∘ s ∘ t) (fun _ => fin _)
        (fun _ _ ne => apart ((hs.comp ht).injective.ne ne)) (fun _ => conn _)
        (inc.comp (hs.comp ht)) (fun i T b => cycles _ T (b.trans ((hs.comp ht).id_le i)))
        ⟨k,fun _ => low _⟩ bad
      exact ⟨s (t i),s (t j),hs (ht lt),h⟩
  · obtain ⟨i,j,lt,h⟩ := manyCommon G w c (P ∘ s) (fun _ => fin _) (by
      intro i x hx y hy
      exact (lt_of_not_ge (fun le => high i ⟨x,hx,y,hy,le⟩)).le)
    exact ⟨s i,s j,hs lt,h⟩

end

section

theorem growingPair (high : H1) (G : SimpleGraph ℕ) (w : ℕ → ℕ) {D : Type} [Finite D] (c : ℕ → D) (P : ℕ → Set ℕ)
    (fin : ∀ i, (P i).Finite) (dis : Pairwise fun i j => Disjoint (P i) (P j))
    (con : ∀ i, (G.induce (P i)).Connected) (inc : StrictMono (fun i => Nat.card ↥(P i))) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    ∃ i j, i < j ∧ LabelModel G w c (P i) (P j) := by
  intro LabelModel
  let ToForest (G : SimpleGraph ℕ) : ℕ → Set ℕ → Prop :=
    Nat.rec (motive := fun _ => Set ℕ → Prop) (fun S => (G.induce S).IsAcyclic)
      (fun _ prev S => ∀ U ⊆ S, (G.induce U).Connected → ∃ a ∈ U, prev (U \ {a}))
  obtain ⟨r,wit,lower⟩ := feedbackRanks G P fin
  obtain ⟨s,up | ⟨N,bound⟩⟩ := subsequenceSplit r
  · let t (i : ℕ) := s (i+1)
    have strict : StrictMono t := fun _ _ h => s.strictMono (Nat.succ_lt_succ h)
    have hard (i) (T : Finset ℕ) (size : T.card ≤ i)
        (forest : (G.induce (P (t i) \ (T : Set ℕ))).IsAcyclic) : False :=
      Nat.not_succ_le_self i (((up.id_le (i+1)).trans (lower (t i) T forest)).trans size)
    obtain ⟨i,j,lt,h⟩ := highFromSplit high G w D c (P ∘ t) (fun _ => fin _)
      (fun _ _ ne => dis (strict.injective.ne ne)) (fun _ => con _) (inc.comp strict) hard
    exact ⟨t i,t j,strict lt,h⟩
  · have small (i : ℕ) : ToForest G N (P (s i)) := by
      obtain ⟨T,size,h⟩ := wit (s i)
      exact feedbackBound G N _ T (size.trans (bound i)) h
    obtain ⟨i,j,lt,h⟩ := eliminationPairs G w N (P ∘ s) (fun _ => fin _)
      (fun _ _ ne => dis (s.injective.ne ne)) small D c id strictMono_id
    exact ⟨s i,s j,s.strictMono lt,h⟩

theorem connectedPairs (high : H1) (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) (fin : ∀ i, (P i).Finite)
    (dis : Pairwise fun i j => Disjoint (P i) (P j)) (con : ∀ i, (G.induce (P i)).Connected) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    LabelPairs G w P := by
  intro GoodPairs LabelModel LabelPairs D _ c s mono
  obtain ⟨t,up | ⟨N,bound⟩⟩ := subsequenceSplit (fun i => Nat.card ↥(P (s i)))
  · obtain ⟨i,j,lt,h⟩ := growingPair high G w c (fun i => P (s (t i))) (fun _ => fin _)
      (fun _ _ ne => dis (mono.injective.ne (t.injective.ne ne))) (fun _ => con _) up
    exact ⟨t i,t j,t.strictMono lt,h⟩
  · obtain ⟨i,j,lt,h⟩ := boundedLabelPair G w c (fun i => P (s (t i)))
      (fun _ => fin _) N bound
    exact ⟨t i,t j,t.strictMono lt,h⟩

-- The restricted hypothesis now suffices for all finite disjoint pieces of increasing order.
theorem finiteFromHigh (high : H1) :
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let FiniteLabelledPair : Prop :=
      ∀ (G : SimpleGraph ℕ) (w : ℕ → ℕ) (D : Type) [Finite D] (c : ℕ → D) (P : ℕ → Set ℕ),
        (∀ n, (P n).Finite) → (Pairwise fun i j => Disjoint (P i) (P j)) →
        StrictMono (fun n => Nat.card ↥(P n)) →
        ∃ i j, i < j ∧ LabelModel G w c (P i) (P j)
    FiniteLabelledPair := by
  intro LabelModel FiniteLabelledPair
  let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
    ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
  let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
    ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
  intro G w D _ c P fin dis _
  have pairs : LabelPairs G w P := by
    apply componentPairs G w P fin dis
    intro V sub dj conn
    choose s hs using sub
    exact connectedPairs high G w V (fun i => (fin _).subset (hs i)) dj conn
  exact pairs D c id strictMono_id

end

/-!
## 5. Recurrent strips with finite attachments

Each mobile set A i has contacts with the rail vertices of its own level
and a fixed finite set Q. The rails may have further stationary contacts.
Drop the edges incident with the mobile sets temporarily. Choose one
schedule for both the remaining rails and the labelled mobile sets.
Every missed level is free of representatives, including its attachments.
-/

section

variable {D K : Type}

-- Intersect the two requirements using transitivity on the rail side.
theorem simultaneous {F R : ℕ → ℕ → Prop} (refl : ∀ i, F i i) (trans : ∀ i j k, F i j → F j k → F i k) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    ∀ (_ : GoodPairs F) (_ : GoodPairs R),
    GoodPairs (fun i j => F i j ∧ R i j) := by
  intro GoodPairs left right s hs
  obtain ⟨u,up | down⟩ := exists_increasing_or_nonincreasing_subseq' F s
  · have chain (i j : ℕ) (le : i ≤ j) : F (s (u i)) (s (u j)) := by
      induction j, le using Nat.le_induction with
      | base => exact refl _
      | succ j _ ih => exact trans _ _ _ ih (up j)
    obtain ⟨i,j,lt,h⟩ := right (s ∘ u) (hs.comp u.strictMono)
    exact ⟨u i,u j,u.strictMono lt,chain i j lt.le,h⟩
  · obtain ⟨i,j,lt,h⟩ := left (s ∘ u) (hs.comp u.strictMono)
    exact (down i j lt h).elim

set_option maxHeartbeats 1200000 in
theorem movingLayers [Finite D] [Finite K] (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → K) (e : ℕ × D ↪ ℕ)
    (A : ℕ → Set ℕ) (Q : Finset ℕ) (apart : Pairwise fun i j => Disjoint (A i) (A j)) :
    let Stationary {V : Type} (A : ℕ → Set V) (x : V) : Prop := ∀ i, x ∉ A i
    let Skeleton {V : Type} (G : SimpleGraph V) (A : ℕ → Set V) : SimpleGraph V := {
      Adj x y := G.Adj x y ∧ Stationary A x ∧ Stationary A y
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    let StripExterior {D : Type} (G : SimpleGraph ℕ) (e : ℕ × D ↪ ℕ) (i : ℕ) (z : D × ℕ) : Prop :=
      z.2 ∉ Set.range e ∧ G.Adj (e (i,z.1)) z.2
    let Strip {D : Type} (G : SimpleGraph ℕ) (e : ℕ × D ↪ ℕ) : Prop :=
      (∀ i a, G.Adj (e (i,a)) (e (i+1,a))) ∧
      (∀ i j a b, i+1 < j → ¬ G.Adj (e (i,a)) (e (j,b))) ∧
      TailCover (StripExterior G e)
    ∀ (_ : ∀ i a, Stationary A (e (i,a))) (_ : ∀ q ∈ Q, q ∉ Set.range e ∧ Stationary A q)
      (_ : ∀ i x, x ∈ A i → ∀ y, G.Adj x y → y ∈ A i ∨ (∃ a, y = e (i,a)) ∨ y ∈ Q)
      (_ : Strip (Skeleton G A) e) (_ : LabelPairs G w A),
    ∃ k, ∀ L : ℕ, ∃ (J : Set ℕ) (B : ℕ → Set ℕ) (f : ℕ → ℕ),
      Set.Ico k L ⊆ J ∧ J.Infinite ∧ IsSelfMinorModel G B ∧
      (∀ x, f x ∈ B x ∧ w x ≤ w (f x) ∧ c x = c (f x)) ∧
      ∀ j ∈ J, ∀ x, f x ∉ A j ∧ ∀ a, f x ≠ e (j,a) := by
  intro Stationary Skeleton GoodPairs LabelModel LabelPairs Covers TailCover StripExterior Strip roots hubs closed config pairs
  let LayerFits {D K : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → K)
      (e : ℕ × D ↪ ℕ) (i j : ℕ) : Prop :=
    (∀ a, w (e (i,a)) ≤ w (e (j,a)) ∧ c (e (i,a)) = c (e (j,a))) ∧
    (∀ a b, G.Adj (e (i,a)) (e (i,b)) → G.Adj (e (j,a)) (e (j,b))) ∧
    (∀ a b, G.Adj (e (i,a)) (e (i+1,b)) → G.Adj (e (j,a)) (e (j+1,b)))
  classical
  let S := Skeleton G A
  let d (x : ℕ) : K × Set D × Set ↥Q :=
    (c x,{a | ∃ n, G.Adj x (e (n,a))},{q | G.Adj x q.val})
  let F := LayerFits S w c e
  let R (i j : ℕ) := LabelModel G w d (A i) (A j)
  have refl (i : ℕ) : F i i :=
    ⟨fun _ => ⟨le_rfl,rfl⟩,fun _ _ h => h,fun _ _ h => h⟩
  have combine (i j k : ℕ) (h : F i j) (g : F j k) : F i k :=
    ⟨fun a => ⟨(h.1 a).1.trans (g.1 a).1,(h.1 a).2.trans (g.1 a).2⟩,
      fun a b t => g.2.1 a b (h.2.1 a b t),fun a b t => g.2.2 a b (h.2.2 a b t)⟩
  have joint : GoodPairs (fun i j => F i j ∧ R i j) :=
    simultaneous refl combine (layerPairs S w c e) (pairs _ d)
  have self (i : ℕ) : F i i ∧ R i i :=
    ⟨refl i,(labelPreorder G w d).refl _⟩
  obtain ⟨k,hk⟩ := cutSchedule (E := StripExterior S e) (F := fun i j => F i j ∧ R i j) self joint config.2.2
  refine ⟨k,fun L => ?_⟩
  obtain ⟨b,t,sched,sites,sub,inf⟩ := hk L
  have ht : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact Nat.lt_of_succ_le ((sites i).2.1.le.trans (sites (i+1)).1)
  obtain ⟨C,g,cm,ports,along,off⟩ := stripRealize S w c e config b t sched
    (fun i => ⟨(sites i).1,(sites i).2.1,(sites i).2.2.1⟩)
  choose T inside sep edges using fun i => (sites i).2.2.2
  have uniq {i j x : ℕ} (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) hi hj
  let B (x : ℕ) : Set ℕ := if h : ∃ i, x ∈ A i then T h.choose x else C x
  have fixed {x : ℕ} (hx : Stationary A x) : B x = C x :=
    dif_neg (fun ⟨i,hi⟩ => hx i hi)
  have mobile {x i : ℕ} (hx : x ∈ A i) : B x = T i x := by
    have h : ∃ j, x ∈ A j := ⟨i,hx⟩
    simp only [B,dif_pos h,uniq h.choose_spec hx]
  have parts (x : ℕ) : Stationary A x ∨ ∃ i, x ∈ A i := by
    by_cases h : ∃ i, x ∈ A i
    · exact Or.inr h
    exact Or.inl fun i hi => h ⟨i,hi⟩
  have away {i x : ℕ} (hx : x ∈ A i) : x ∉ Set.range e := by
    rintro ⟨⟨j,a⟩,rfl⟩
    exact roots j a i hx
  have stays {x y : ℕ} (hx : Stationary A x) (hy : y ∈ C x) : Stationary A y := by
    intro i hi
    have selfY : y ∈ C y := by simpa only [off y (away hi)] using (ports y).1
    exact Set.disjoint_left.mp (cm.2.1 (show x ≠ y from fun h => hx i (h.symm ▸ hi))) hy selfY
  have mark {i x : ℕ} (hx : x ∈ A i) (j : ℕ) (a : D) (edge : G.Adj x (e (j,a))) :
      j = i := by
    rcases closed i x hx _ edge with h | ⟨b,h⟩ | h
    · exact (roots j a i h).elim
    · exact (Prod.mk.inj (e.injective h)).1
    · exact ((hubs _ h).1 ⟨_,rfl⟩).elim
  have crossDis {x y i : ℕ} (hx : x ∈ A i) (hy : Stationary A y) :
      Disjoint (B x) (B y) := by
    rw [mobile hx,fixed hy]
    exact Set.disjoint_left.mpr fun _ hu hv => stays hy hv (t i) ((inside i x hx).1 hu)
  have crossEdge {x y i : ℕ} (hx : x ∈ A i) (hy : Stationary A y)
      (edge : G.Adj x y) : ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v := by
    rw [mobile hx,fixed hy]
    obtain ⟨z,hz,_,same⟩ := (inside i x hx).2.2
    rcases closed i x hx _ edge with h | ⟨a,rfl⟩ | h
    · exact (hy i h).elim
    · have found : a ∈ (d x).2.1 := ⟨i,edge⟩
      rw [same] at found
      obtain ⟨j,hj⟩ := found
      have eq := mark ((inside i x hx).1 hz) j a hj
      subst j
      exact ⟨z,hz,e (t i,a),by rw [← along]; exact (ports _).1,hj⟩
    · have found : (⟨y,h⟩ : ↥Q) ∈ (d x).2.2 := edge
      rw [same] at found
      exact ⟨z,hz,y,by simpa only [off y (hubs y h).1] using (ports y).1,found⟩
  have model : IsSelfMinorModel G B := by
    refine ⟨?_,?_,?_⟩
    · intro x
      rcases parts x with hx | ⟨i,hx⟩
      · rw [fixed hx]
        have subG : S.induce (C x) ≤ G.induce (C x) := fun _ _ h => h.1
        exact (cm.1 x).mono subG
      · rw [mobile hx]
        exact (inside i x hx).2.1
    · intro x y ne
      rcases parts x with hx | ⟨i,hx⟩ <;> rcases parts y with hy | ⟨j,hy⟩
      · rw [fixed hx,fixed hy]
        exact cm.2.1 ne
      · exact (crossDis hy hx).symm
      · exact crossDis hx hy
      · rw [mobile hx,mobile hy]
        by_cases eq : i = j
        · subst j
          exact sep i x hx y hy ne
        exact (apart (ht.injective.ne eq)).mono (inside i x hx).1 (inside j y hy).1
    · intro x y edge
      rcases parts x with hx | ⟨i,hx⟩ <;> rcases parts y with hy | ⟨j,hy⟩
      · rw [fixed hx,fixed hy]
        obtain ⟨u,hu,v,hv,h⟩ := cm.2.2 x y ⟨edge,hx,hy⟩
        exact ⟨u,hu,v,hv,h.1⟩
      · obtain ⟨v,hv,u,hu,h⟩ := crossEdge hy hx edge.symm
        exact ⟨u,hu,v,hv,h.symm⟩
      · exact crossEdge hx hy edge
      · have eq : i = j := by
          rcases closed i x hx _ edge with h | ⟨a,rfl⟩ | h
          · exact uniq h hy
          · exact (roots i a j hy).elim
          · exact ((hubs _ h).2 j hy).elim
        subst j
        rw [mobile hx,mobile hy]
        exact edges i x hx y hy edge
  have represent (x : ℕ) : ∃ y ∈ B x, w x ≤ w y ∧ c x = c y ∧
      ∀ j ∉ Set.range t, y ∉ A j ∧ ∀ a, y ≠ e (j,a) := by
    rcases parts x with hx | ⟨i,hx⟩
    · rw [fixed hx]
      refine ⟨g x,(ports x).1,(ports x).2.1,(ports x).2.2,fun j hj =>
        ⟨stays hx (ports x).1 j,?_⟩⟩
      intro a eq
      by_cases h : x ∈ Set.range e
      · obtain ⟨⟨n,d'⟩,rfl⟩ := h
        rw [along] at eq
        exact hj ⟨n,(Prod.mk.inj (e.injective eq)).1⟩
      · rw [off x h] at eq
        exact h ⟨_,eq.symm⟩
    · rw [mobile hx]
      obtain ⟨y,hy,le,cl⟩ := (inside i x hx).2.2
      have mem := (inside i x hx).1 hy
      exact ⟨y,hy,le,congrArg Prod.fst cl,fun j hj =>
        ⟨fun h => hj ⟨i,uniq mem h⟩,fun a eq => away mem ⟨_,eq.symm⟩⟩⟩
  choose f mem le col skip using represent
  exact ⟨_,B,f,sub,inf,model,fun x => ⟨mem x,le x,col x⟩,fun j hj x => skip x j hj⟩

-- A single late layer with no selected representative suffices.
theorem layerMove [Finite D] [Nonempty D] (G : SimpleGraph ℕ) (w : ℕ → ℕ) (e : ℕ × D ↪ ℕ) (A : ℕ → Set ℕ)
    (Q : Finset ℕ) (apart : Pairwise fun i j => Disjoint (A i) (A j)) :
    let Stationary {V : Type} (A : ℕ → Set V) (x : V) : Prop := ∀ i, x ∉ A i
    let Moves (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, t k ≠ k
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    ∀ (_ : ∀ i a, Stationary A (e (i,a))) (_ : ∀ q ∈ Q, q ∉ Set.range e ∧ Stationary A q)
      (_ : ∀ i x, x ∈ A i → ∀ y, G.Adj x y → y ∈ A i ∨ (∃ a, y = e (i,a)) ∨ y ∈ Q)
      (_ : ∀ i a, G.Adj (e (i,a)) (e (i+1,a)))
      (_ : ∀ i j a b, i+1 < j → ¬ G.Adj (e (i,a)) (e (j,b)))
      (_ : ∃ k, ∀ i ≥ k, ∀ l : ℕ, ∃ h : ℕ, ∀ z : D × ℕ,
        z.2 ∉ Set.range e ∧ (∀ j, z.2 ∉ A j) ∧ G.Adj (e (i,z.1)) z.2 →
        ∃ j, l ≤ j ∧ j < h ∧ z.2 ∉ Set.range e ∧ (∀ m, z.2 ∉ A m) ∧ G.Adj (e (j,z.1)) z.2)
      (_ : LabelPairs G w A),
    Moves G w := by
  intro Stationary Moves GoodPairs LabelModel LabelPairs roots hubs closed rails short tail pairs
  let Skeleton {V : Type} (G : SimpleGraph V) (A : ℕ → Set V) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ Stationary A x ∧ Stationary A y
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
    ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
  let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
    ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
  let StripExterior {D : Type} (G : SimpleGraph ℕ) (e : ℕ × D ↪ ℕ) (i : ℕ) (z : D × ℕ) : Prop :=
    z.2 ∉ Set.range e ∧ G.Adj (e (i,z.1)) z.2
  let Strip {D : Type} (G : SimpleGraph ℕ) (e : ℕ × D ↪ ℕ) : Prop :=
    (∀ i a, G.Adj (e (i,a)) (e (i+1,a))) ∧
    (∀ i j a b, i+1 < j → ¬ G.Adj (e (i,a)) (e (j,b))) ∧
    TailCover (StripExterior G e)
  have config : Strip (Skeleton G A) e := by
    refine ⟨fun i a => ⟨rails i a,roots i a,roots (i+1) a⟩,
      fun i j a d h z => short i j a d h z.1,?_⟩
    obtain ⟨k,hk⟩ := tail
    refine ⟨k,fun i hi l => ?_⟩
    obtain ⟨h,hh⟩ := hk i hi l
    refine ⟨h,fun z hz => ?_⟩
    obtain ⟨j,lj,jh,off,stat,edge⟩ := hh z ⟨hz.1,hz.2.2.2,hz.2.1⟩
    exact ⟨j,lj,jh,off,edge,roots _ _,stat⟩
  obtain ⟨k,hk⟩ := movingLayers G w (fun _ => ()) e A Q apart roots hubs closed config pairs
  obtain ⟨J,C,f,sub,_,m,ports,skip⟩ := hk (k+1)
  obtain ⟨a⟩ := ‹Nonempty D›
  exact ⟨C,f,m,fun x => ⟨(ports x).1,(ports x).2.1⟩,e (k,a),
    (skip k (sub ⟨le_rfl,Nat.lt_succ_self _⟩) _).2 a⟩

end

/-!
## 6. Infinite induced forests with a finite boundary

Adapted from the cut and branching arguments by @Eloitor. The model
retains an unused representative and controls the weights at every site.
-/

-- Credit: @Eloitor
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9be8aed2c14afcbdfd263944984a435974435c7/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L690-L734 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9be8aed2c14afcbdfd263944984a435974435c7/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L945-L1147 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9be8aed2c14afcbdfd263944984a435974435c7/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L95-L146 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9be8aed2c14afcbdfd263944984a435974435c7/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean#L1294-L1425 (via LTS Wiki)
namespace WeightedTree

section

theorem SpareRep.moves {G : SimpleGraph ℕ} {w : ℕ → ℕ} :
    let Moves (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, t k ≠ k
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    ∀ (_ : SpareRep G w),
    Moves G w := by
  intro Moves SpareRep m
  obtain ⟨C,t,h,p,k,hk⟩ := m
  exact ⟨C,t,h,p,k,hk k⟩

-- Compare whole attachments, preserving contacts with the moving root and fixed exterior.
theorem attachmentSpare (G : SimpleGraph ℕ) (w : ℕ → ℕ) (r : ℕ ↪ ℕ) (A : ℕ → Set ℕ) (Q : Finset ℕ) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    let Covers {X : Type} (E : ℕ → X → Prop) (i l h : ℕ) : Prop :=
      ∀ x, E i x → ∃ j, l ≤ j ∧ j < h ∧ E j x
    let TailCover {X : Type} (E : ℕ → X → Prop) : Prop :=
      ∃ k, ∀ i ≥ k, ∀ l, ∃ h, Covers E i l h
    let Exterior {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (i : ℕ) (x : V) : Prop :=
      x ∉ Set.range r ∧ G.Adj (r i) x
    let Stationary {V : Type} (A : ℕ → Set V) (x : V) : Prop := ∀ i, x ∉ A i
    let Skeleton {V : Type} (G : SimpleGraph V) (A : ℕ → Set V) : SimpleGraph V := {
      Adj x y := G.Adj x y ∧ Stationary A x ∧ Stationary A y
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    let Attached (G : SimpleGraph ℕ) (r : ℕ ↪ ℕ) (A : ℕ → Set ℕ) (Q : Finset ℕ) : Prop :=
      (∀ i, G.Adj (r i) (r (i+1))) ∧
      (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      (∀ i, Stationary A (r i)) ∧
      (∀ q ∈ Q, q ∉ Set.range r ∧ Stationary A q) ∧
      (∀ i x, x ∈ A i → ∀ y, G.Adj x y → y ∈ A i ∨ y = r i ∨ y ∈ Q) ∧
      TailCover (Exterior (Skeleton G A) r)
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    ∀ (_ : Attached G r A Q) (_ : LabelPairs G w A),
    SpareRep G w := by
  intro GoodPairs LabelModel LabelPairs Covers TailCover Exterior Stationary Skeleton Attached SpareRep config pairs
  let Transfer {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (A : ℕ → Set V)
      (i j : ℕ) (T : V → Set V) : Prop :=
    (∀ x ∈ A i, T x ⊆ A j) ∧
    (∀ x ∈ A i, (G.induce (T x)).Connected) ∧
    (∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → Disjoint (T x) (T y)) ∧
    (∀ x ∈ A i, ∀ y ∈ A i, G.Adj x y → ∃ u ∈ T x, ∃ v ∈ T y, G.Adj u v) ∧
    (∀ x ∈ A i, G.Adj x (r i) → ∃ u ∈ T x, G.Adj u (r j)) ∧
    (∀ x ∈ A i, ∀ y, Stationary A y → y ∉ Set.range r →
      G.Adj x y → ∃ u ∈ T x, G.Adj u y)
  let Carries {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V) (A : ℕ → Set V) (w : V → ℕ) (i j : ℕ) : Prop :=
    w (r i) ≤ w (r j) ∧
    ∃ T, Transfer G r A i j T ∧ ∀ x ∈ A i, ∃ y ∈ T x, w x ≤ w y
  classical
  obtain ⟨ray,induced,apart,roots,away,closed,tail⟩ := config
  have attach (i x : ℕ) (hx : x ∈ A i) (j : ℕ) (e : G.Adj x (r j)) : i = j := by
    rcases closed i x hx _ e with h | eq | h
    · exact (roots j i h).elim
    · exact (r.injective eq).symm
    · exact ((away _ h).1 ⟨j,rfl⟩).elim
  have split (i x : ℕ) (hx : x ∈ A i) (j y : ℕ) (hy : y ∈ A j)
      (e : G.Adj x y) : i = j := by
    rcases closed i x hx y e with h | eq | h
    · by_contra ne
      exact Set.disjoint_left.mp (apart ne) h hy
    · exact (roots i j (eq ▸ hy)).elim
    · exact ((away _ h).2 j hy).elim
  let c (x : ℕ) : Prop × Set ↥Q := (∃ n, G.Adj x (r n), {q | G.Adj x q.val})
  have good : GoodPairs (Carries G r A w) := by
    intro s hs
    obtain ⟨t,ht⟩ := monotoneRoots (fun i => w (r (s i)))
    obtain ⟨i,j,lt,B,inside,sep,edges⟩ := pairs _ c (s ∘ t) (hs.comp t.strictMono)
    refine ⟨t i,t j,t.strictMono lt,ht lt.le,B,?_,?_⟩
    · refine ⟨fun _ hx => (inside _ hx).1,fun _ hx => (inside _ hx).2.1,sep,edges,?_,?_⟩
      · intro x hx e
        obtain ⟨y,hy,_,same⟩ := (inside x hx).2.2
        have adj : ∃ n, G.Adj y (r n) :=
          (congrArg Prod.fst same).mp (show ∃ n, G.Adj x (r n) from ⟨_,e⟩)
        obtain ⟨n,hn⟩ := adj
        have eq : s (t j) = n := attach _ y ((inside x hx).1 hy) n hn
        exact ⟨y,hy,by rwa [eq]⟩
      · intro x hx y hy off e
        have hq : y ∈ Q := by
          rcases closed _ x hx y e with h | eq | h
          · exact (hy _ h).elim
          · exact (off ⟨_,eq.symm⟩).elim
          · exact h
        obtain ⟨z,hz,_,same⟩ := (inside x hx).2.2
        have mem : (⟨y,hq⟩ : ↥Q) ∈ (c x).2 := e
        rw [same] at mem
        exact ⟨z,hz,mem⟩
    · intro x hx
      obtain ⟨y,hy,le,_⟩ := (inside x hx).2.2
      exact ⟨y,hy,le⟩
  obtain ⟨_,sch⟩ := sparseMixedModel G r A apart roots ray induced attach split tail
    w good Set.univ (fun _ => Set.mem_univ _) (fun _ => Set.subset_univ _)
  obtain ⟨B,m,_,_,far⟩ := sch 0
  obtain ⟨j,_,_,ports⟩ := far 0
  choose t ht using ports
  exact ⟨B,t,m,fun i => ⟨(ht i).1,(ht i).2.1⟩,r j,fun i => (ht i).2.2⟩

end

section
variable {G : SimpleGraph ℕ}

theorem rootDeletedPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) (r : ℕ → ℕ) (hr : ∀ i, r i ∈ P i)
    (fin : ∀ i, (P i).Finite) (tree : ∀ i, (G.induce (P i)).IsTree) :
    let GoodPairs (F : ℕ → ℕ → Prop) : Prop :=
      ∀ s : ℕ → ℕ, StrictMono s → ∃ i j, i < j ∧ F (s i) (s j)
    let LabelModel {D : Type} (G : SimpleGraph ℕ) (w : ℕ → ℕ) (c : ℕ → D)
        (U V : Set ℕ) : Prop :=
      ∃ B : ℕ → Set ℕ,
        (∀ x ∈ U, B x ⊆ V ∧ (G.induce (B x)).Connected ∧
          ∃ y ∈ B x, w x ≤ w y ∧ c x = c y) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (B x) (B y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    let LabelPairs (G : SimpleGraph ℕ) (w : ℕ → ℕ) (P : ℕ → Set ℕ) : Prop :=
      ∀ (D : Type) [Finite D] (c : ℕ → D), GoodPairs (fun i j => LabelModel G w c (P i) (P j))
    LabelPairs G w (fun i => P i \ {r i}) := by
  intro GoodPairs LabelModel LabelPairs D _ c s _
  obtain ⟨i,j,lt,B,root,loc,sep,adj,col⟩ :=
    finite_trees c w (P ∘ s) (r ∘ s) (fun _ => fin _) (fun _ => tree _) (fun _ => hr _)
  refine ⟨i,j,lt,B,?_,fun _ hx _ hy => sep _ hx.1 _ hy.1,
    fun _ hx _ hy => adj _ hx.1 _ hy.1⟩
  intro x hx
  obtain ⟨z,hz,e,le⟩ := col x hx.1
  refine ⟨?_,(loc x hx.1).2,z,hz,le,e.symm⟩
  intro y hy
  refine ⟨(loc x hx.1).1 hy,?_⟩
  rintro (rfl : y = r (s j))
  exact Set.disjoint_left.mp (sep _ hx.1 _ (hr (s i)) hx.2) hy root

theorem treeShift (G : SimpleGraph ℕ) (w : ℕ → ℕ) (F : Set ℕ) (hf : F.Finite) (P : ℕ → Set ℕ)
    (fin : ∀ i, (P i).Finite) (tree : ∀ i, (G.induce (P i)).IsTree)
    (away : ∀ i, Disjoint (P i) F) (apart : Pairwise fun i j => Disjoint (P i) (P j))
    (closed : ∀ i x, x ∈ P i → ∀ y, G.Adj x y → y ∈ P i ∨ y ∈ F) :
    let Skips (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, k ∉ C i
    Skips G w := by
  intro Skips
  let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
    (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
    (Pairwise fun i j => Disjoint (P i) (P j)) ∧
    ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
  let Q := hf.toFinset
  have same : (↑Q : Set ℕ) = F := hf.coe_toFinset
  have sep : Separated G Q P := by
    refine ⟨fun i => Set.nonempty_coe_sort.mp (tree i).connected.nonempty,?_,apart,?_⟩
    · rw [same]
      exact away
    · intro i x hx y e
      rcases closed i x hx y e with h | h
      · exact Or.inr h
      · exact Or.inl (hf.mem_toFinset.mpr h)
  apply comparisonChain G w Q P sep
  intro s mono
  obtain ⟨i,j,lt,h⟩ := treePairs G w P fin tree (Set ↥Q)
    (fun x => {q : ↥Q | G.Adj x q.val}) s mono
  exact ⟨i,j,lt,fromBoundaryColours G w Q _ _ h⟩

theorem treeRail (w : ℕ → ℕ) {F : Set ℕ} (hf : F.Finite) (P : ℕ → Set ℕ)
    (trees : ∀ i, (G.induce (P i)).IsAcyclic) (r : ℕ → ℕ) (hr : ∀ i, r i ∈ P i)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (fin : ∀ i, (P i).Finite)
    (con : ∀ i, (G.induce (P i)).Connected) (away : ∀ i, Disjoint (P i) F)
    (apart : Pairwise fun i j => Disjoint (P i) (P j))
    (cross : ∀ i j, i < j → ∀ x ∈ P i, ∀ y ∈ P j, G.Adj x y →
       x = r i ∧ y = r j ∧ j = i+1)
    (closed : ∀ x ∈ ⋃ i, P i, ∀ y, G.Adj x y → y ∈ ⋃ i, P i ∨ y ∈ F) :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    SpareRep G w := by
  intro SpareRep
  let Stationary {V : Type} (A : ℕ → Set V) (x : V) : Prop := ∀ i, x ∉ A i
  classical
  let s : ℕ ↪ ℕ := ⟨r, fun i j he => by
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (hr i) (he.symm ▸ hr j)⟩
  let A (i : ℕ) := P i \ {r i}
  have roots (i : ℕ) : Stationary A (r i) := by
    intro j h
    by_cases eq : i = j
    · exact h.2 (congrArg r eq)
    exact Set.disjoint_left.mp (apart eq) (hr i) h.1
  have link (i j x y : ℕ) (hx : x ∈ P i) (hy : y ∈ P j) (e : G.Adj x y) (ne : i ≠ j) :
      x = r i ∧ y = r j := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · have h := cross i j lt x hx y hy e
      exact ⟨h.1,h.2.1⟩
    · have h := cross j i gt y hy x hx e.symm
      exact ⟨h.2.1,h.1⟩
  apply attachmentSpare G w s A hf.toFinset _
    (rootDeletedPairs G w P r hr fin (fun i => ⟨con i,trees i⟩))
  refine ⟨ray,?_,fun _ _ ne => (apart ne).mono Set.sdiff_subset Set.sdiff_subset,
    roots,?_,?_,?_⟩
  · intro i j gap e
    have d := (cross i j (by omega) _ (hr i) _ (hr j) e).2.2
    omega
  · intro q hq
    have nq (i : ℕ) : q ∉ P i :=
      fun h => Set.disjoint_left.mp (away i) h (hf.mem_toFinset.mp hq)
    refine ⟨?_, fun i h => nq i h.1⟩
    rintro ⟨i,rfl⟩
    exact nq i (hr i)
  · intro i x hx y e
    rcases closed x (Set.mem_iUnion.mpr ⟨i,hx.1⟩) y e with h | h
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      have eq : i = j := by
        by_contra ne
        exact hx.2 (link i j x y hx.1 hj e ne).1
      subst j
      by_cases same : y = r i
      · exact Or.inr (Or.inl same)
      exact Or.inl ⟨hj,same⟩
    · exact Or.inr (Or.inr (hf.mem_toFinset.mpr h))
  · apply tail_of_finite_boundary F hf 0
    intro i _ x hx
    rcases closed (r i) (Set.mem_iUnion.mpr ⟨i,hr i⟩) x hx.2.1 with h | h
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact (hx.2.2.2 j ⟨hj,fun eq => hx.1 ⟨j,eq.symm⟩⟩).elim
    exact h

end

section
variable {G : SimpleGraph ℕ} {w : ℕ → ℕ}

theorem skipSpare :
    let Skips (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, k ∉ C i
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    ∀ (_ : Skips G w),
    SpareRep G w := by
  intro Skips SpareRep h
  obtain ⟨C,t,m,p,k,hk⟩ := h
  exact ⟨C,t,m,p,k,fun i e => hk i (by simpa only [e] using (p i).1)⟩

theorem large_component {X : Set ℕ} (cmp : (G.induce X).IsAcyclic) :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    ∀ (_ : ¬ SpareRep G w) {F : Set ℕ} (_ : X.Infinite) (_ : F.Finite)
      (_ : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ F),
    ∃ A ⊆ X, A.Infinite ∧ (G.induce A).Connected ∧
      ∀ x ∈ A, ∀ y ∈ X, G.Adj x y → y ∈ A := by
  intro SpareRep bad F inf fin closed
  classical
  let P (c : (G.induce X).ConnectedComponent) : Set ℕ := Subtype.val '' c.supp
  have sub (c) : P c ⊆ X := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have cl (c) : ∀ x ∈ P c, ∀ y ∈ X, G.Adj x y → y ∈ P c := by
    rintro _ ⟨x,hx,rfl⟩ y hy e
    exact ⟨⟨y,hy⟩, c.mem_supp_of_adj_mem_supp hx e, rfl⟩
  by_cases h : ∃ c, (P c).Infinite
  · obtain ⟨c,hc⟩ := h
    exact ⟨P c, sub c, hc, connected_image c.connected_toSimpleGraph, cl c⟩
  have small (c) : (P c).Finite := by
    by_contra hc
    exact h ⟨c,hc⟩
  have : Infinite (G.induce X).ConnectedComponent := by
    refine ⟨fun hfin => inf ((Set.finite_iUnion small).subset ?_)⟩
    intro x hx
    let a : X := ⟨x,hx⟩
    exact Set.mem_iUnion.mpr ⟨(G.induce X).connectedComponentMk a, a, rfl, rfl⟩
  let t := Infinite.natEmbedding (G.induce X).ConnectedComponent
  exfalso
  apply bad
  apply skipSpare
  apply treeShift G w (F \ X) fin.sdiff (P ∘ t) (fun _ => small _)
  · exact fun i => ⟨connected_image (t i).connected_toSimpleGraph,acyclic_sub cmp (sub (t i))⟩
  · intro i
    exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (sub (t i) hx)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have : y = x := Subtype.ext eq
    subst y
    exact hij (t.injective (ConnectedComponent.eq_of_common_vertex hx hy))
  · intro i x hx y e
    by_cases hy : y ∈ X
    · exact Or.inl (cl _ x hx y hy e)
    exact Or.inr ⟨(closed _ (sub _ hx) _ e).resolve_left hy,hy⟩

theorem closed_connected {A C : Set ℕ} (conn : (G.induce A).Connected)
    (meet : (A ∩ C).Nonempty)
    (step : ∀ x ∈ C, ∀ y ∈ A, G.Adj x y → y ∈ C) : A ⊆ C := by
  obtain ⟨x,hx,hc⟩ := meet
  have aux {a b : A} (p : (G.induce A).Walk a b) : a.val ∈ C → b.val ∈ C := by
    induction p with
    | nil => exact id
    | @cons v w z e _ ih => exact fun h => ih (step _ h _ w.property e)
  intro y hy
  exact aux (conn ⟨x,hx⟩ ⟨y,hy⟩).some hc

theorem prune :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    ∀ (_ : ¬ SpareRep G w) {S F : Set ℕ} (_ : (G.induce S).IsAcyclic) (_ : F.Finite)
      (_ : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F)
      (_ : ∀ D ⊆ S, D.Finite → ∃ A ⊆ S \ D, (S \ A).Finite ∧ (G.induce A).Connected)
      {X : Set ℕ} (_ : X ⊆ S) (_ : X.Infinite) (_ : (S \ X).Finite)
      (_ : (G.induce X).Connected) {x : ℕ} (_ : x ∈ X),
    ∃ C ⊆ X \ {x}, C.Infinite ∧ (S \ C).Finite ∧ (G.induce C).Connected ∧
      ∃ c ∈ C, G.Adj x c ∧
        ∀ u ∈ X \ C, ∀ v ∈ C, G.Adj u v → u = x ∧ v = c := by
  intro SpareRep bad S F acyc fin closed one X xs inf cof conn x hx
  classical
  let D := insert x (S \ X)
  have ds : D ⊆ S := Set.insert_subset (xs hx) Set.sdiff_subset
  have df : D.Finite := cof.insert _
  have cl : ∀ a ∈ X \ {x}, ∀ b, G.Adj a b → b ∈ X \ {x} ∨ b ∈ F ∪ D := by
    intro a ha b e
    by_cases h : b ∈ D
    · exact Or.inr (Or.inr h)
    rcases closed _ (xs ha.1) _ e with hb|hb
    · exact Or.inl ⟨by by_contra n; exact h (Or.inr ⟨hb,n⟩), fun he => h (Or.inl he)⟩
    exact Or.inr (Or.inl hb)
  obtain ⟨C,cs,ci,cc,ccl⟩ := large_component
    (acyclic_sub acyc (fun _ h => xs h.1)) bad (inf.sdiff (Set.finite_singleton x))
    (fin.union df) cl
  obtain ⟨A,asub,af,ac⟩ := one D ds df
  have ax : A ⊆ X \ {x} := by
    intro a ha
    obtain ⟨hs,hd⟩ := asub ha
    exact ⟨by by_contra n; exact hd (Or.inr ⟨hs,n⟩), fun he => hd (Or.inl he)⟩
  have ca : A ⊆ C := by
    obtain ⟨a,ha,na⟩ := ci.exists_notMem_finite af
    have mem : a ∈ A := by
      by_contra h
      exact na ⟨xs (cs ha).1,h⟩
    exact closed_connected ac ⟨a,mem,ha⟩ (fun u hu v hv => ccl u hu v (ax hv))
  obtain ⟨c,hc,y,hy,e⟩ := touches conn (Set.singleton_nonempty x)
    (Set.singleton_subset_iff.mpr hx) ci.nonempty cs ccl
  obtain rfl : y = x := hy
  refine ⟨C,cs,ci,af.subset (fun _ h => ⟨h.1,fun h' => h.2 (ca h')⟩),cc,c,hc,e.symm,?_⟩
  intro u hu v hv edge
  have ux : u = y := by
    by_contra n
    exact hu.2 (ccl _ hv _ ⟨hu.1,n⟩ edge.symm)
  subst u
  have : Nonempty ({y} : Set ℕ) := ⟨⟨y,rfl⟩⟩
  exact ⟨rfl,attachment acyc (fun _ h => xs (cs h).1)
    (Set.singleton_subset_iff.mpr (xs hx))
    (Set.disjoint_left.mpr fun _ h => (cs h).2) cc Connected.of_subsingleton
    hc rfl e hv rfl edge.symm⟩

-- Follow the unique infinite side of each cut. The intervening finite trees form a decorated ray.
set_option maxHeartbeats 1000000 in
theorem one_tree :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    ∀ (_ : ¬ SpareRep G w) {S F : Set ℕ} (_ : S.Infinite) (_ : (G.induce S).Connected) (_ : F.Finite)
      (_ : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F)
      (_ : ∀ D ⊆ S, D.Finite → ∃ A ⊆ S \ D, (S \ A).Finite ∧ (G.induce A).Connected),
    ¬ (G.induce S).IsAcyclic := by
  intro SpareRep bad S F inf conn fin closed one
  classical
  intro acyc
  let α := {p : Set ℕ × ℕ // p.1 ⊆ S ∧ p.1.Infinite ∧ (S \ p.1).Finite ∧
    (G.induce p.1).Connected ∧ p.2 ∈ p.1}
  have step (p : α) : ∃ q : α, q.val.1 ⊆ p.val.1 \ {p.val.2} ∧ G.Adj p.val.2 q.val.2 ∧
      ∀ u ∈ p.val.1 \ q.val.1, ∀ v ∈ q.val.1, G.Adj u v → u = p.val.2 ∧ v = q.val.2 := by
    obtain ⟨ps,pi,pf,pc,hp⟩ := p.property
    obtain ⟨C,cs,ci,cf,cc,c,hc,e,h⟩ := prune bad acyc fin closed one ps pi pf pc hp
    exact ⟨⟨(C,c),fun _ h => ps (cs h).1,ci,cf,cc,hc⟩,cs,e,h⟩
  choose f sub link sep using step
  obtain ⟨x,hx⟩ := inf.nonempty
  let start : α := ⟨(S,x),Set.Subset.rfl,inf,by simp,conn,hx⟩
  let p : ℕ → α := Nat.rec start (fun _ a => f a)
  let X (i) := (p i).val.1
  let r (i) := (p i).val.2
  let P (i) := X i \ X (i+1)
  have down (i) : X (i+1) ⊆ X i \ {r i} := sub _
  have dec : Antitone X := antitone_nat_of_succ_le fun i _ h => (down i h).1
  have hr (i) : r i ∈ P i :=
    ⟨(p i).property.2.2.2.2,fun h => (down i h).2 rfl⟩
  have ps (i) : P i ⊆ S := fun _ h => (p i).property.1 h.1
  have dis (i j) (lt : i < j) : Disjoint (P i) (P j) :=
    Set.disjoint_left.mpr fun _ a b => a.2 (dec lt b.1)
  have first (i) : S \ X i ⊆ ⋃ j, P j := by
    induction i with
    | zero => exact fun _ h => (h.2 h.1).elim
    | succ i ih =>
      intro y hy
      by_cases h : y ∈ X i
      · exact Set.mem_iUnion.mpr ⟨i,h,hy.2⟩
      exact ih ⟨hy.1,h⟩
  apply bad
  apply treeRail w (fin.sdiff : (F \ S).Finite) P (fun i => acyclic_sub acyc (ps i)) r hr (fun i => link (p i))
  · intro i
    exact (p (i+1)).property.2.2.1.subset (fun _ h => ⟨ps i h,h.2⟩)
  · intro i
    exact pruned_connected (p i).property.2.2.2.1 (hr i)
      (fun _ hu _ hv e => (sep (p i) _ hu _ hv e).1)
  · exact fun i => Set.disjoint_left.mpr fun _ h k => k.2 (ps i h)
  · exact fun i j ne => (lt_or_gt_of_ne ne).elim (dis i j) (fun h => (dis j i h).symm)
  · intro i j lt a ha b hb e
    obtain ⟨ea,eb⟩ := sep (p i) _ ha _ (dec lt hb.1) e
    change b = r (i+1) at eb
    have eq : j = i+1 := by
      by_contra h
      exact (hr (i+1)).2 (dec (show i+1+1 ≤ j by omega) (eb ▸ hb.1))
    subst j
    exact ⟨ea,eb,rfl⟩
  · intro a ha b e
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    by_cases h : b ∈ S
    · left
      by_cases hb : b ∈ X (i+1)
      · have he : b = r (i+1) := (sep (p i) _ hi _ hb e).2
        exact Set.mem_iUnion.mpr ⟨i+1,he.symm ▸ hr (i+1)⟩
      exact first (i+1) ⟨h,hb⟩
    exact Or.inr ⟨(closed _ (ps i hi) _ e).resolve_left h,h⟩

-- Enclose a prescribed finite set in a cut with two disjoint infinite children.
theorem fork_cut {S : Set ℕ} (cmp : (G.induce S).IsAcyclic) :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    ∀ (_ : ¬ SpareRep G w) {F : Set ℕ} (_ : S.Infinite) (_ : (G.induce S).Connected) (_ : F.Finite)
      (_ : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F) {K : Set ℕ} (_ : K ⊆ S) (_ : K.Finite)
      (_ : K.Nonempty),
    ∃ T ⊆ S, K ⊆ T ∧ T.Finite ∧ (G.induce T).Connected ∧
      ∃ U : Bool → Set ℕ, Disjoint (U false) (U true) ∧
        ∀ b, U b ⊆ S \ T ∧ (U b).Infinite ∧ (G.induce (U b)).Connected ∧
          ∀ x ∈ U b, ∀ y ∈ S \ T, G.Adj x y → y ∈ U b := by
  intro SpareRep bad F inf conn fin closed K ks kf kn
  have no : ¬ (∀ D ⊆ S, D.Finite →
      ∃ A ⊆ S \ D, (S \ A).Finite ∧ (G.induce A).Connected) := by
    intro h
    exact one_tree bad inf conn fin closed h cmp
  have large {X : Set ℕ} (hs : X ⊆ S) : (G.induce X).IsAcyclic := acyclic_sub cmp hs
  push Not at no
  obtain ⟨D,ds,df,hD⟩ := no
  obtain ⟨T,ts,dt,tf,tc⟩ := finite_hull conn (Set.union_subset ds ks)
    (df.union kf) (kn.mono Set.subset_union_right)
  have cut : ∀ x ∈ S \ T, ∀ y, G.Adj x y → y ∈ S \ T ∨ y ∈ F ∪ T := by
    intro x hx y e
    by_cases hy : y ∈ T
    · exact Or.inr (Or.inr hy)
    exact (closed x hx.1 y e).imp (fun h => ⟨h,hy⟩) Or.inl
  obtain ⟨A,asub,ai,ac,acl⟩ := large_component (large Set.sdiff_subset) bad (inf.sdiff tf) (fin.union tf) cut
  have rest : ((S \ T) \ A).Infinite := by
    intro small
    have sa : (S \ A).Finite := (small.union tf).subset (by
      intro x hx
      by_cases h : x ∈ T
      · exact Or.inr h
      exact Or.inl ⟨⟨hx.1,h⟩,hx.2⟩)
    exact hD A (asub.trans (fun _ h => ⟨h.1,fun hd => h.2 (dt (Or.inl hd))⟩)) sa ac
  have cut' : ∀ x ∈ (S \ T) \ A, ∀ y, G.Adj x y →
      y ∈ (S \ T) \ A ∨ y ∈ F ∪ T := by
    intro x hx y e
    exact (cut x hx.1 y e).imp_left fun hy =>
      ⟨hy,fun ha => hx.2 (acl y ha x hx.1 e.symm)⟩
  obtain ⟨B,bs,bi,bc,bcl⟩ := large_component (large (fun _ h => h.1.1)) bad rest (fin.union tf) cut'
  refine ⟨T, ts, Set.subset_union_right.trans dt, tf, tc, fun b => if b then B else A,
    Set.disjoint_left.mpr (fun _ ha hb => (bs hb).2 ha), ?_⟩
  rintro (_|_)
  · exact ⟨asub,ai,ac,acl⟩
  · refine ⟨fun _ h => (bs h).1,bi,bc,?_⟩
    intro x hx y hy e
    exact bcl x hx y ⟨hy,fun ha => (bs hx).2 (acl _ ha _ (bs hx).1 e.symm)⟩ e

end

section
variable {G : SimpleGraph ℕ} {w : ℕ → ℕ}

theorem spareOfLarge (C : ℕ → Set ℕ) (h : IsSelfMinorModel G C) (ports : ∀ x, ∃ y ∈ C x, w x ≤ w y)
    (large : ∃ x, (C x).Nontrivial) :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    SpareRep G w := by
  intro SpareRep
  choose t ht hw using ports
  obtain ⟨x,a,ha,b,hb,ne⟩ := large
  have ex : ∃ k ∈ C x, t x ≠ k := by
    by_cases e : t x = a
    · exact ⟨b,hb,e.symm ▸ ne⟩
    · exact ⟨a,ha,e⟩
  obtain ⟨k,hk,nk⟩ := ex
  refine ⟨C,t,h,fun i => ⟨ht i,hw i⟩,k,?_⟩
  intro i eq
  by_cases e : i = x
  · exact nk (e ▸ eq)
  exact Set.disjoint_left.mp (h.2.1 e) (ht i) (eq.symm ▸ hk)

theorem extend_model {S : Set ℕ} {B : ℕ → Set ℕ} (inside : ∀ x ∈ S, B x ⊆ S ∧ (G.induce (B x)).Connected)
    (disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (B x) (B y))
    (adj : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b)
    (outer : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → ∃ a ∈ B x, G.Adj a y)
    (ports : ∀ x ∈ S, ∃ y ∈ B x, w x ≤ w y) (large : ∃ x ∈ S, (B x).Nontrivial) :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    SpareRep G w := by
  intro SpareRep
  classical
  let C (x : ℕ) := if x ∈ S then B x else {x}
  have onS (x) (hx : x ∈ S) : C x = B x := if_pos hx
  have offS (x) (hx : x ∉ S) : C x = {x} := if_neg hx
  refine spareOfLarge C ⟨?_,?_,?_⟩ ?_ ?_
  · intro x
    by_cases h : x ∈ S
    · rw [onS x h]
      exact (inside x h).2
    rw [offS x h]
    have : Nonempty ({x} : Set ℕ) := ⟨⟨x, rfl⟩⟩
    exact Connected.of_subsingleton
  · intro x y ne
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [onS x hx, onS y hy]
      exact disj x hx y hy ne
    · rw [onS x hx, offS y hy, Set.disjoint_singleton_right]
      exact fun h => hy ((inside x hx).1 h)
    · rw [offS x hx, onS y hy, Set.disjoint_singleton_left]
      exact fun h => hx ((inside y hy).1 h)
    · simp [offS x hx, offS y hy, ne]
  · intro x y e
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [onS x hx, onS y hy]
      exact adj x hx y hy e
    · rw [onS x hx, offS y hy]
      obtain ⟨a, ha, he⟩ := outer x hx y hy e
      exact ⟨a, ha, y, rfl, he⟩
    · rw [offS x hx, onS y hy]
      obtain ⟨a, ha, he⟩ := outer y hy x hx e.symm
      exact ⟨x, rfl, a, ha, he.symm⟩
    · rw [offS x hx, offS y hy]
      exact ⟨x, rfl, y, rfl, e⟩
  · intro x
    by_cases hx : x ∈ S
    · rw [onS x hx]
      exact ports x hx
    rw [offS x hx]
    exact ⟨x,rfl,le_rfl⟩
  · obtain ⟨x,hx,h⟩ := large
    exact ⟨x,by rwa [onS x hx]⟩

-- In the branching case minimize the finite exterior, then build a weighted fan of subtrees.
set_option maxHeartbeats 1500000 in
theorem cyclic_region [Countable ℕ] :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    ∀ (_ : ¬ SpareRep G w) {S F : Set ℕ} (_ : S.Infinite) (_ : (G.induce S).Connected) (_ : F.Finite)
      (_ : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ F),
    ¬ (G.induce S).IsAcyclic := by
  intro SpareRep bad S F inf conn fin closed
  classical
  intro acyc
  let P (D : Set ℕ) (x : ℕ) := D ⊆ S ∧ D.Infinite ∧ (G.induce D).Connected ∧ x ∈ D ∧
    (∀ a ∈ D, ∀ b ∈ S, b ∉ D → G.Adj a b → a = x) ∧
    ∃ I : Set ℕ, I.Finite ∧ ∀ a ∈ D, ∀ b, G.Adj a b → b ∈ D ∨ b ∈ I
  let N (D : Set ℕ) := {y | y ∉ S ∧ ∃ x ∈ D, G.Adj x y}
  let palettes := {L : Set ℕ | ∃ D x, P D x ∧ N D = L}
  have bound : palettes ⊆ 𝒫 F := by
    rintro _ ⟨D,x,h,rfl⟩ y ⟨ny,z,hz,e⟩
    exact (closed _ (h.1 hz) _ e).resolve_left ny
  obtain ⟨x,hx⟩ := inf.nonempty
  have full : P S x :=
    ⟨Set.Subset.rfl,inf,conn,hx,fun _ _ _ h n => (n h).elim, F,fin,closed⟩
  have small := fin.powerset.subset bound
  obtain ⟨L,⟨D0,o0,hD0,eq0⟩,minimal⟩ :=
    small.exists_minimal (show palettes.Nonempty from ⟨N S,S,x,full,rfl⟩)
  obtain ⟨D,o,⟨hD,eq⟩,rich⟩ :=
    uniformWeights (fun A a => P A a ∧ N A = L) w ⟨D0,o0,hD0,eq0⟩
  let request (n z : ℕ) := n ∈ D → w n ≤ w z
  have lf : L.Finite := fin.subset (bound ⟨D,o,hD,eq⟩)
  let α := {p : Set ℕ × ℕ // P p.1 p.2 ∧ p.1 ⊆ D}
  let R (p : α) := p.val.1
  let r (p : α) := p.val.2
  let start : α := ⟨(D,o),hD,Set.Subset.rfl⟩
  have split (p : α) (n : ℕ) : ∃ T ⊆ R p, r p ∈ T ∧ (G.induce T).Connected ∧
      (∀ y ∈ L, ∃ z ∈ T, G.Adj z y) ∧
      (∃ x ∈ T, request n x) ∧
      ∃ b c, R b ⊆ R p \ T ∧ R c ⊆ R p \ T ∧ Disjoint (R b) (R c) ∧
        (∃ z ∈ T, G.Adj z (r b)) ∧ ∃ z ∈ T, G.Adj z (r c) := by
    obtain ⟨ps,pi,pc,pr,gate,I,fi,cl⟩ : P (R p) (r p) := p.property.1
    have nl : L ⊆ N (R p) := by
      apply minimal (show N (R p) ∈ palettes from ⟨R p, r p, p.property.1, rfl⟩)
      rw [← eq]
      rintro y ⟨hy,z,hz,e⟩
      exact ⟨hy,z,p.property.2 hz,e⟩
    have eqP : N (R p) = L := by
      refine Set.Subset.antisymm ?_ nl
      rw [← eq]
      rintro y ⟨hy,z,hz,e⟩
      exact ⟨hy,z,p.property.2 hz,e⟩
    have ex : ∃ v ∈ R p, request n v := by
      by_cases hn : n ∈ D
      · obtain ⟨v,hv,le⟩ := rich (R p) (r p) ⟨p.property.1,eqP⟩ n hn
        exact ⟨v,hv,fun _ => le⟩
      · exact ⟨r p,pr,fun h => (hn h).elim⟩
    obtain ⟨v,hv,vw⟩ := ex
    choose z hz using fun y : L => (nl y.property).2
    have : Finite L := lf
    let K := insert (r p) (insert v (Set.range z))
    have ks : K ⊆ R p := by
      rintro _ (rfl|rfl|⟨y,rfl⟩)
      · exact pr
      · exact hv
      · exact (hz y).1
    have kr : r p ∈ K := Set.mem_insert _ _
    obtain ⟨T,ts,kt,tf,tc,U,dj,cu⟩ := fork_cut (acyclic_sub acyc ps) bad pi pc fi cl ks
      (((Set.finite_range z).insert v).insert _) ⟨_,kr⟩
    have rt := kt kr
    have child (b : Bool) : ∃ q : α, R q = U b ∧ ∃ v ∈ T, G.Adj v (r q) := by
      obtain ⟨us,ui,uc,ucl⟩ := cu b
      have ur : U b ⊆ R p := fun _ h => (us h).1
      obtain ⟨a,ha,v,hv,e⟩ := touches pc ⟨_,rt⟩ ts ui.nonempty us ucl
      have forced (u) (hu : u ∈ U b) (w) (hw : w ∈ R p) (nw : w ∉ U b)
          (edge : G.Adj u w) : w ∈ T := by
        by_contra n
        exact nw (ucl _ hu _ ⟨hw,n⟩ edge)
      have good : P (U b) a := by
        refine ⟨ur.trans ps,ui,uc,ha,?_,I ∪ T,fi.union tf,?_⟩
        · intro u hu w hw nw edge
          have wr : w ∈ R p := by
            by_contra h
            exact (us hu).2 ((gate u (ur hu) w hw h edge).symm ▸ rt)
          exact attachment acyc (ur.trans ps) (ts.trans ps)
            (Set.disjoint_left.mpr fun _ h => (us h).2) uc tc ha hv e hu
            (forced _ hu _ wr nw edge) edge
        · intro u hu w edge
          by_cases h : w ∈ U b
          · exact Or.inl h
          exact Or.inr ((cl _ (ur hu) _ edge).elim
            (fun hw => Or.inr (forced _ hu _ hw h edge)) Or.inl)
      exact ⟨⟨(U b,a),good,ur.trans p.property.2⟩,rfl,v,hv,e.symm⟩
    obtain ⟨b,hb,eb⟩ := child false
    obtain ⟨c,hc,ec⟩ := child true
    refine ⟨T,ts,rt,tc,?_,⟨v,kt (Or.inr (Or.inl rfl)),vw⟩,b,c,by rw [hb]; exact (cu false).1,
      by rw [hc]; exact (cu true).1,by rwa [hb,hc],eb,ec⟩
    intro y hy
    exact ⟨z ⟨y,hy⟩,kt (Or.inr (Or.inr ⟨_,rfl⟩)),(hz ⟨y,hy⟩).2⟩
  have tree : (G.induce D).IsTree := by
    let f : G.induce D →g G.induce S := ⟨fun a => ⟨a.val,hD.1 a.property⟩,fun {_ _} e => e⟩
    exact ⟨hD.2.2.1, acyc.comap f
      (fun _ _ h => Subtype.ext (congrArg (fun z : S => z.val) h))⟩
  have ho : o ∈ D := hD.2.2.2.1
  obtain ⟨B,hroot,inside,disj,adj⟩ := universal_tree tree ⟨o,ho⟩ R r L request split start
  let C (a : ℕ) := if h : a ∈ D then B ⟨a,h⟩ else ∅
  have onD (a) (ha : a ∈ D) : C a = B ⟨a,ha⟩ := dif_pos ha
  apply bad
  apply extend_model (S := D) (B := C)
  · intro a ha
    rw [onD a ha]
    exact ⟨(inside _).1,(inside _).2.1⟩
  · intro a ha b hb ne
    rw [onD a ha, onD b hb]
    exact disj (fun h => ne (congrArg Subtype.val h))
  · intro a ha b hb e
    rw [onD a ha, onD b hb]
    exact adj _ _ e
  · intro a ha b hb e
    rw [onD a ha]
    by_cases h : b ∈ S
    · have he := hD.2.2.2.2.1 a ha b h hb e
      subst a
      exact ⟨o,hroot,e⟩
    exact (inside ⟨a,ha⟩).2.2.2.1 b (by rw [← eq]; exact ⟨h,a,ha,e⟩)
  · intro a ha
    rw [onD a ha]
    obtain ⟨z,hz,h⟩ := (inside ⟨a,ha⟩).2.2.2.2 a
    exact ⟨z,hz,h ha⟩
  · refine ⟨o,ho,?_⟩
    rw [onD o ho]
    exact (inside _).2.2.1

-- An infinite induced forest with finite exterior gives a self-model missing a representative.
theorem forest_region (G : SimpleGraph ℕ) (w : ℕ → ℕ) (X F : Set ℕ) (inf : X.Infinite) (fin : F.Finite)
    (forest : (G.induce X).IsAcyclic) (closed : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ F) :
    let SpareRep (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
      ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
        (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, ∀ i, t i ≠ k
    SpareRep G w := by
  intro SpareRep
  by_contra bad
  obtain ⟨A,asub,ai,ac,cl⟩ := large_component forest bad inf fin closed
  apply cyclic_region bad ai ac fin _ (acyclic_sub forest asub)
  intro x hx y e
  exact (closed _ (asub hx) _ e).imp_left fun hy => cl x hx y hy e

end

end WeightedTree

/-!
## 7. Branches with a fixed graph on the children

Words index a rooted tree. Each set of children induces a copy of H.
Exterior contacts may depend on the child label. The root stays in its
own branch set, so it can have any additional contacts outside the tree.
By stretching the path before choosing the next child we produce the
required capacity for arbitrary weights, even when they grow without bound.
-/

-- Stretch each node into a path with a prescribed number of extra vertices.
-- A decoder identifies the source node and position from the target word.
theorem stretchWords {D : Type} (r : D) (N : List D → ℕ) :
    ∃ f : List D → ℕ → List D,
      f [] 0 = [] ∧ (∀ l n, f l (n+1) = r :: f l n) ∧
      (∀ a l, f (a::l) 0 = a :: f l (N l)) ∧
      ∀ l i, i ≤ N l → ∀ t j, j ≤ N t → f l i = f t j → l = t ∧ i = j := by
  let advance (a : D) (p : List D × ℕ) : List D × ℕ :=
    if p.2 < N p.1 then (p.1,p.2+1) else (a::p.1,0)
  let decode : List D → List D × ℕ :=
    List.rec (motive := fun _ => List D × ℕ) ([],0) (fun a _ state => advance a state)
  let grow (s : List D) : ℕ → List D := Nat.rec s (fun _ t => r::t)
  let start : List D → List D :=
    List.rec (motive := fun _ => List D) [] (fun a l s => a::grow s (N l))
  let f (l : List D) (n : ℕ) := grow (start l) n
  have read (l : List D) (n : ℕ) (le : n ≤ N l) : decode (f l n) = (l,n) := by
    induction l generalizing n with
    | nil =>
      induction n with
      | zero => rfl
      | succ n ih =>
        change advance r (decode (f [] n)) = _
        rw [ih (by omega)]
        simp only [advance,if_pos (show n < N [] by omega)]
    | cons a l tail =>
      induction n with
      | zero =>
        change advance a (decode (f l (N l))) = _
        rw [tail _ le_rfl]
        simp [advance]
      | succ n ih =>
        change advance r (decode (f (a::l) n)) = _
        rw [ih (by omega)]
        simp only [advance,if_pos (show n < N (a::l) by omega)]
  refine ⟨f,rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro l i hi t j hj eq
  exact Prod.mk.inj ((read _ _ hi).symm.trans ((congrArg decode eq).trans (read _ _ hj)))

-- The image of every stretched interval has a connected induced graph.
-- One possible loss at the designated node is allowed in the budget.
theorem pathBudget (G : SimpleGraph ℕ) (w : ℕ → ℕ) (k : ℕ) (v : ℕ → ℕ)
    (rail : ∀ i, G.Adj (v i) (v (i+1))) (n : ℕ)
    (inj : ∀ i, i ≤ n → ∀ j, j ≤ n → v i = v j → i = j) :
    let T := (Finset.range (n+1)).image v
    (G.induce (↑T : Set ℕ)).Connected ∧
      n ≤ ∑ j ∈ T, (w j + (if j = k then 0 else 1)) := by
  intro T
  have eq : (↑T : Set ℕ) = v '' Set.Ico 0 (n+1) := by
    ext x
    simp [T,Set.mem_image]
  refine ⟨eq.symm ▸ railInterval G v rail (show 0 < n+1 by omega),?_⟩
  have size : T.card = n+1 := by
    unfold T
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj h
    exact inj i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h
  have lo : n ≤ (T.erase k).card := by
    by_cases mem : k ∈ T
    · rw [Finset.card_erase_of_mem mem,size]; omega
    rw [Finset.erase_eq_of_notMem mem,size]
    omega
  calc
    n ≤ (T.erase k).card := lo
    _ = ∑ _j ∈ T.erase k, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ T.erase k, (w j + (if j = k then 0 else 1)) :=
      Finset.sum_le_sum (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)

-- The common root may have arbitrary neighbours outside the copy.
-- The other exterior contacts may depend on the last chosen direction.
theorem branchBudget (G : SimpleGraph ℕ) (w : ℕ → ℕ)
    {D : Type} [Nonempty D] (e : List D ↪ ℕ) (H : SimpleGraph D)
    (shape : ∀ a l y, G.Adj (e (a::l)) y ↔ y = e l ∨ (∃ b, y = e (b::a::l)) ∨
        (∃ b, H.Adj a b ∧ y = e (b::l)) ∨ y ∉ Set.range e ∧ G.Adj (e [a]) y) :
    ∃ (k : ℕ) (C : ℕ → Set ℕ) (T R : ℕ → Finset ℕ), IsSelfMinorModel G C ∧
      (∀ i, (↑(T i) : Set ℕ) ⊆ C i) ∧ (Pairwise fun i j => Disjoint (R i) (R j)) ∧
      (∀ i x, x ∈ R i → (∀ j, x ∉ C j) ∧ ∃ y ∈ C i, G.Adj x y) ∧
      ∀ i, w i + (if i = k then 1 else 0) ≤
        (∑ j ∈ T i, (w j + (if j = k then 0 else 1))) + (R i).card := by
  classical
  obtain ⟨r⟩ := ‹Nonempty D›
  let N (l : List D) := w (e l)+1
  obtain ⟨f,root,step,cons,inj⟩ := stretchWords r N
  let v (l : List D) (n : ℕ) := e (f l n)
  let S (l : List D) := (Finset.range (N l+1)).image (v l)
  let T (i : ℕ) : Finset ℕ :=
    if i ∈ Set.range e then S (Function.invFun e i) else {i}
  let C (i : ℕ) : Set ℕ := ↑(T i)
  have on (l : List D) : T (e l) = S l := by
    unfold T
    rw [if_pos (Set.mem_range_self l),Function.leftInverse_invFun e.injective l]
  have off (i : ℕ) (hi : i ∉ Set.range e) : T i = {i} := if_neg hi
  have mem (l : List D) (n : ℕ) (hn : n ≤ N l) : e (f l n) ∈ C (e l) := by
    change v l n ∈ T (e l)
    rw [on]
    exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),rfl⟩
  have valid (l : List D) :
      (G.induce (↑(S l) : Set ℕ)).Connected ∧
        N l ≤ ∑ j ∈ S l, (w j + (if j = e [] then 0 else 1)) := by
    apply pathBudget G w (e []) (v l) _ (N l)
    · exact fun i hi j hj eq => (inj _ _ hi _ _ hj (e.injective eq)).2
    intro i
    change G.Adj (e (f l i)) (e (f l (i+1)))
    rw [step]
    exact ((shape _ _ _).mpr (Or.inl rfl)).symm
  have connected (i : ℕ) : (G.induce (C i)).Connected := by
    unfold C
    by_cases hi : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := hi
      rw [on]
      exact (valid l).1
    rw [off i hi,Finset.coe_singleton]
    exact Connected.of_subsingleton
  have within {l : List D} {x : ℕ} (hx : x ∈ C (e l)) :
      ∃ n, n ≤ N l ∧ e (f l n) = x := by
    change x ∈ T (e l) at hx
    rw [on] at hx
    obtain ⟨n,h,eq⟩ := Finset.mem_image.mp hx
    exact ⟨n,Nat.le_of_lt_succ (Finset.mem_range.mp h),eq⟩
  have singleton (i) (hi : i ∉ Set.range e) : C i = {i} := by
    unfold C
    rw [off _ hi,Finset.coe_singleton]
  have apart : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    by_cases left : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := left
      obtain ⟨n,hn,rfl⟩ := within hx
      by_cases right : j ∈ Set.range e
      · obtain ⟨t,rfl⟩ := right
        obtain ⟨m,hm,eq⟩ := within hy
        exact ne (congrArg e (inj _ _ hn _ _ hm (e.injective eq.symm)).1)
      rw [singleton j right,Set.mem_singleton_iff] at hy
      exact right ⟨_,hy⟩
    rw [singleton i left,Set.mem_singleton_iff] at hx
    subst x
    by_cases right : j ∈ Set.range e
    · obtain ⟨t,rfl⟩ := right
      obtain ⟨m,_,eq⟩ := within hy
      exact left ⟨_,eq⟩
    rw [singleton j right,Set.mem_singleton_iff] at hy
    exact ne hy
  have start (a : D) (l : List D) : e (a::f l (N l)) ∈ C (e (a::l)) := by
    rw [← cons]
    exact mem _ _ (Nat.zero_le _)
  have nonroot (a : D) (l : List D) (y : ℕ) (adj : G.Adj (e (a::l)) y) :
      ∃ x ∈ C (e (a::l)), ∃ z ∈ C y, G.Adj x z := by
    rcases (shape a l y).mp adj with rfl|⟨b,rfl⟩|⟨b,h,rfl⟩|⟨hy,h⟩
    · exact ⟨_,start a l,_,mem l _ le_rfl,(shape _ _ _).mpr (Or.inl rfl)⟩
    · exact ⟨_,mem (a::l) _ le_rfl,_,start b (a::l),((shape _ _ _).mpr (Or.inl rfl)).symm⟩
    · exact ⟨_,start a l,_,start b l,(shape _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨b,h,rfl⟩)))⟩
    · exact ⟨_,start a l,y,(singleton y hy).symm ▸ Set.mem_singleton _,
        (shape _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hy,h⟩)))⟩
  have stationary (i : ℕ) (hi : ¬ ∃ a l, e (a::l) = i) : i ∈ C i := by
    by_cases hit : i ∈ Set.range e
    · obtain ⟨_ | ⟨a,l⟩,rfl⟩ := hit
      · have h := mem [] 0 (Nat.zero_le _)
        rwa [root] at h
      · exact (hi ⟨a,l,rfl⟩).elim
    rw [singleton i hit]
    exact Set.mem_singleton _
  have edges (i j : ℕ) (adj : G.Adj i j) : ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y := by
    by_cases hi : ∃ a l, e (a::l) = i
    · obtain ⟨a,l,rfl⟩ := hi
      exact nonroot a l _ adj
    by_cases hj : ∃ a l, e (a::l) = j
    · obtain ⟨a,l,rfl⟩ := hj
      obtain ⟨x,hx,y,hy,h⟩ := nonroot a l _ adj.symm
      exact ⟨y,hy,x,hx,h.symm⟩
    exact ⟨i,stationary i hi,j,stationary j hj,adj⟩
  refine ⟨e [],C,T,fun _ => ∅,⟨connected,apart,edges⟩,fun _ => Set.Subset.rfl,
    fun _ _ _ => disjoint_bot_left,by simp,?_⟩
  intro i
  simp only [Finset.card_empty,add_zero]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨l,rfl⟩ := hi
    rw [on]
    apply le_trans _ (valid l).2
    unfold N
    split <;> omega
  have ne : i ≠ e [] := fun h => hi ⟨[],h.symm⟩
  simp [off i hi,ne]


/-!
## 8. Reduction to active bases and assembly
-/

open WeightedTree

section
variable {W : Type} {H : SimpleGraph W} {S : Set W} {p u : ℕ ↪ W}

theorem heavy_on_base (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) {x : W} (hx : x ∈ S) :
    let Heavy {W : Type} (H : SimpleGraph W) (U : Set W) (x : W) : Prop :=
      ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ H.Adj x y ∧ H.Adj x z
    ∀ (_ : Heavy H S x),
    x ∈ Set.range p := by
  intro Heavy h
  by_contra off
  obtain ⟨i,hi⟩ := fixed x hx off
  obtain ⟨a,_,b,_,ne,ea,eb⟩ := h
  exact ne (((leaf_adj hi).mp ea).trans ((leaf_adj hi).mp eb).symm)

theorem fewActive (conn : (H.induce S).Connected) (pin : ∀ i, p i ∈ S)
    (fixed : ∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) :
    let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
      (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
      (Pairwise fun i j => Disjoint (P i) (P j)) ∧
      ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
    let BoundedFamily (G : SimpleGraph ℕ) : Prop :=
      ∃ (Q : Finset ℕ) (P : ℕ → Set ℕ) (N : ℕ), Separated G Q P ∧
        (∀ n, (P n).Finite) ∧ ∀ n, Nat.card ↥(P n) ≤ N
    let Heavy {W : Type} (H : SimpleGraph W) (U : Set W) (x : W) : Prop :=
      ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ H.Adj x y ∧ H.Adj x z
    ∀ (_ : {i | Heavy H S (p i)}.Finite),
    BoundedFamily (H.comap p) := by
  intro Separated BoundedFamily Heavy small
  classical
  let T := {i | Heavy H S (p i)}
  have inf : Tᶜ.Infinite := (Set.infinite_univ.sdiff small).mono (by simp [T])
  let e := inf.natEmbedding _
  let f := e.trans (Function.Embedding.subtype _)
  have out (n : ℕ) : ¬ Heavy H S (p (f n)) := (e n).property
  refine ⟨small.toFinset,fun n => {f n},1,⟨fun _ => Set.singleton_nonempty _,?_,?_,?_⟩,
    fun _ => Set.finite_singleton _,fun _ => by simp⟩
  · exact fun n => Set.disjoint_singleton_left.mpr fun h => out n (small.mem_toFinset.mp h)
  · exact fun _ _ ne => Set.disjoint_singleton.mpr (f.injective.ne ne)
  · rintro n x (rfl : x = f n) y edge
    obtain ⟨z,hz,adj,heavy⟩ := light_has_heavy conn pin Set.Subset.rfl fixed (pin _) (out n)
    have eq := light_unique (out n) (pin y) hz edge adj
    exact Or.inl (small.mem_toFinset.mpr (show Heavy H S (p y) from eq.symm ▸ heavy))

-- Lift both switch sets by the same embedding of indices and restore the ambient edges.
theorem pullbackGoal (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) (e : ℕ ↪ ℕ) :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Goal {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) : Prop :=
      ∃ A B : Set ℕ, ¬ A ⊆ B ∧ Models H (S ∪ u '' A) (S ∪ u '' B)
    let withinGraph {W : Type} (H : SimpleGraph W) (D : Set W) : SimpleGraph W := {
      Adj x y := H.Adj x y ∧ x ∈ D ∧ y ∈ D
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    ∀ (_ : Goal (withinGraph H (S ∪ Set.range (e.trans u))) S (e.trans u)),
    Goal H S u := by
  intro Models Goal withinGraph small
  obtain ⟨A,B,ne,M,inside,dj,edge⟩ := small
  have mis : ¬ e '' A ⊆ e '' B := by
    intro sub
    apply ne
    intro i hi
    obtain ⟨j,hj,eq⟩ := sub ⟨i,hi,rfl⟩
    exact e.injective eq ▸ hj
  have eq (X : Set ℕ) : u '' (e '' X) = (e.trans u) '' X := Set.image_image u e X
  refine ⟨e '' A,e '' B,mis,?_⟩
  rw [eq,eq]
  refine ⟨M,?_,dj,?_⟩
  · intro x hx
    have sub : (withinGraph H (S ∪ Set.range (e.trans u))).induce (M x) ≤ H.induce (M x) :=
      fun _ _ h => h.1
    exact ⟨(inside x hx).1.mono sub,(inside x hx).2⟩
  · have sub : S ∪ (e.trans u) '' A ⊆ S ∪ Set.range (e.trans u) :=
      Set.union_subset_union_right _ (Set.image_subset_range _ _)
    intro x hx y hy adj
    obtain ⟨a,ha,b,hb,h⟩ := edge x hx y hy ⟨adj,sub hx,sub hy⟩
    exact ⟨a,ha,b,hb,h.1⟩

-- Restrict edges before treating degree-one bases as permanent leaves. Reindex the other bases.
theorem activeSuffices :
    let Models {W : Type} (H : SimpleGraph W) (U V : Set W) : Prop :=
      ∃ M : W → Set W,
        (∀ x ∈ U, (H.induce (M x)).Connected ∧ M x ⊆ V) ∧
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (M x) (M y)) ∧
        (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → ∃ z ∈ M x, ∃ t ∈ M y, H.Adj z t)
    let Goal {W : Type} (H : SimpleGraph W) (S : Set W) (u : ℕ ↪ W) : Prop :=
      ∃ A B : Set ℕ, ¬ A ⊆ B ∧ Models H (S ∪ u '' A) (S ∪ u '' B)
    let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
      {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
    let Heavy {W : Type} (H : SimpleGraph W) (U : Set W) (x : W) : Prop :=
      ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ H.Adj x y ∧ H.Adj x z
    let ActiveProblem : Prop :=
      ∀ (W : Type) [Countable W] (H : SimpleGraph W) (S : Set W) (p u : ℕ ↪ W),
        (H.induce S).Connected →
        (∀ i, p i ∈ S ∧ u i ∉ S ∧ H.neighborSet (u i) = {p i}) →
        (∀ z ∈ S, z ∉ Set.range p → ∃ i, H.neighborSet z = {p i}) →
        (∀ i, Heavy H S (p i)) → (∀ i, (Fibre H S p i).Finite) → Goal H S u
    ∀ (_ : ActiveProblem),
    OMA.R_opg_seymours_self_minor_conjecture_R4_H2_R2.H2 := by
  intro Models Goal Fibre Heavy ActiveProblem thm
  let withinGraph {W : Type} (H : SimpleGraph W) (D : Set W) : SimpleGraph W := {
    Adj x y := H.Adj x y ∧ x ∈ D ∧ y ∈ D
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  intro W _ H S p u conn hs fixed
  classical
  change Goal H S u
  let T := {i | Heavy H S (p i)}
  by_cases small : T.Finite
  · obtain ⟨k,om⟩ := boundedOmit H S p u hs fixed (fewActive conn (fun i => (hs i).1) fixed small)
    exact Omit.goal om ⟨k,rfl⟩
  have : Infinite T := Set.Infinite.to_subtype small
  obtain ⟨b⟩ : Nonempty (ℕ ≃ ↥T) := nonempty_equiv_of_countable
  let e := b.toEmbedding.trans (Function.Embedding.subtype _)
  let q := e.trans p
  let v := e.trans u
  let G := withinGraph H (S ∪ Set.range v)
  have active (i) : Heavy H S (q i) := (b i).property
  have cover (x) (hx : x ∈ S) (h : Heavy H S x) : x ∈ Set.range q := by
    obtain ⟨j,rfl⟩ := heavy_on_base fixed hx h
    obtain ⟨i,hi⟩ := b.surjective ⟨j,h⟩
    exact ⟨i,congrArg p (congrArg Subtype.val hi)⟩
  have con : (G.induce S).Connected :=
    conn.mono (fun x y h => ⟨h,Or.inl x.property,Or.inl y.property⟩)
  have hv (i) : q i ∈ S ∧ v i ∉ S ∧ G.neighborSet (v i) = {q i} := by
    refine ⟨(hs (e i)).1,(hs (e i)).2.1,?_⟩
    ext x
    change G.Adj (v i) x ↔ x = q i
    constructor
    · exact fun h => (leaf_adj (hs (e i)).2.2).mp h.1
    · rintro rfl
      exact ⟨(leaf_adj (hs (e i)).2.2).mpr rfl,Or.inr ⟨i,rfl⟩,Or.inl (hs (e i)).1⟩
  have rest : ∀ z ∈ S, z ∉ Set.range q → ∃ i, G.neighborSet z = {q i} := by
    intro z hz off
    have light : ¬ Heavy H S z := fun h => off (cover z hz h)
    obtain ⟨x,hx,edge,heavy⟩ := light_has_heavy conn (fun i => (hs i).1) Set.Subset.rfl fixed hz light
    obtain ⟨i,rfl⟩ := cover x hx heavy
    refine ⟨i,?_⟩
    ext y
    change G.Adj z y ↔ y = q i
    constructor
    · rintro ⟨adj,_,hy|⟨j,rfl⟩⟩
      · exact light_unique light hy hx adj edge
      · exact (off ⟨j,((leaf_adj (hs (e j)).2.2).mp adj.symm).symm⟩).elim
    · rintro rfl
      exact ⟨edge,Or.inl hz,Or.inl hx⟩
  apply pullbackGoal H S u e
  by_cases all : ∀ i, (Fibre G S q i).Finite
  · apply thm W G S q v con hv rest _ all
    intro i
    obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := active i
    exact ⟨x,hx,y,hy,ne,⟨ex,Or.inl (hv i).1,Or.inl hx⟩,⟨ey,Or.inl (hv i).1,Or.inl hy⟩⟩
  · push Not at all
    obtain ⟨k,hk⟩ := all
    exact Omit.goal (infiniteFibre G S q v hv rest k hk) ⟨k,rfl⟩

end

section

-- Assemble the finite comparison and the residual capacity certificate for the exact parent step.
theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R4_H2_R2.H2 := by
  let Moves (G : SimpleGraph ℕ) (w : ℕ → ℕ) : Prop :=
    ∃ (C : ℕ → Set ℕ) (t : ℕ → ℕ), IsSelfMinorModel G C ∧
      (∀ i, t i ∈ C i ∧ w i ≤ w (t i)) ∧ ∃ k, t k ≠ k
  let Fibre {W : Type} (H : SimpleGraph W) (U : Set W) (p : ℕ ↪ W) (i : ℕ) : Set W :=
    {x | x ∈ U ∧ x ∉ Set.range p ∧ H.neighborSet x = {p i}}
  let weight {W : Type} (H : SimpleGraph W) (S : Set W) (p : ℕ ↪ W) (i : ℕ) : ℕ :=
    Nat.card ↥(Fibre H S p i)
  let HasCliqueMinor (G : SimpleGraph ℕ) : Prop :=
    ∃ C : ℕ → Set ℕ, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ a ∈ C i, ∃ b ∈ C j, G.Adj a b
  let Separated (G : SimpleGraph ℕ) (Q : Finset ℕ) (P : ℕ → Set ℕ) : Prop :=
    (∀ n, (P n).Nonempty) ∧ (∀ n, Disjoint (P n) (↑Q : Set ℕ)) ∧
    (Pairwise fun i j => Disjoint (P i) (P j)) ∧
    ∀ n x, x ∈ P n → ∀ y, G.Adj x y → y ∈ Q ∨ y ∈ P n
  let FiniteFamily (G : SimpleGraph ℕ) : Prop :=
    ∃ (Q : Finset ℕ) (P : ℕ → Set ℕ), Separated G Q P ∧ ∀ n, (P n).Finite
  intro high remaining
  apply activeSuffices
  intro W _ H S p u conn hs fixed active fin
  let G := H.comap p
  let w := weight H S p
  have connG := core_connected H S p conn (fun i => (hs i).1) fixed
  have rich := rich_of_active fixed active fin
  by_contra bad
  have noMove : ¬ Moves G w := fun m => bad (moves_goal H S p u hs fixed fin m)
  have noClique : ¬ HasCliqueMinor G :=
    fun c => bad (Omit.goal (cliqueOmit H S p u (fun i => (hs i).1) c) ⟨0,Set.mem_univ _⟩)
  have noFam : ¬ FiniteFamily G :=
    fun f => noMove (Skips.moves (finiteSkips (finiteFromHigh high) G w f))
  have ray := (ray_or_finite_family G).resolve_right noFam
  have cyclic : ∀ X F : Set ℕ, X.Infinite → F.Finite →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ F) →
      ¬ (G.induce X).IsAcyclic := by
    intro X F inf small closed acyc
    exact noMove (SpareRep.moves (forest_region G w X F inf small acyc closed))
  have cert : ∃ (k : ℕ) (C : ℕ → Set ℕ) (T R : ℕ → Finset ℕ), IsSelfMinorModel G C ∧
      (∀ i, (↑(T i) : Set ℕ) ⊆ C i) ∧ (Pairwise fun i j => Disjoint (R i) (R j)) ∧
      (∀ i x, x ∈ R i → (∀ j, x ∉ C j) ∧ ∃ y ∈ C i, G.Adj x y) ∧
      ∀ i, w i + (if i = k then 1 else 0) ≤
        (∑ j ∈ T i, (w j + (if j = k then 0 else 1))) + (R i).card := by
    by_cases branch : ∃ (D : Type) (_ : Nonempty D) (e : List D ↪ ℕ) (H : SimpleGraph D),
      ∀ a l y, G.Adj (e (a::l)) y ↔ y = e l ∨ (∃ b, y = e (b::a::l)) ∨
        (∃ b, H.Adj a b ∧ y = e (b::l)) ∨ y ∉ Set.range e ∧ G.Adj (e [a]) y
    · obtain ⟨D,ne,e,L,shape⟩ := branch
      exact branchBudget G w e L shape
    exact remaining G w connG rich ray noFam noClique cyclic
        (fun _ _ _ e A Q hf apart roots hubs closed rails short tail =>
          noMove (layerMove G w e A Q apart roots hubs closed rails short tail
            (allLabelPairs (finiteFromHigh high) G w A hf apart))) branch
  obtain ⟨k,C,T,R,m,sub,dj,free,budget⟩ := cert
  apply bad
  apply routeGoal H S p u hs fixed fin
  refine ⟨k,C,T,R,m,sub,dj,free,fun i => ?_⟩
  simpa only [Set.mem_singleton_iff,Set.mem_compl_iff,ite_not] using budget i

end

end OMA.R_opg_seymours_self_minor_conjecture_R4_H2_R2_H2_R1

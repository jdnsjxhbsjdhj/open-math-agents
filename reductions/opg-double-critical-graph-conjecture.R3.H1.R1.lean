import OMAReductions.R_opg_double_critical_graph_conjecture_R3
import Mathlib

/-!
# Totally odd clique immersions at tight edges

Write S for the common neighbours of a tight edge xy. Every colouring
of G - x - y with k colours restricts to a bijection on S. Swapping two
colours on a component therefore gives an odd path between any two
members of S. No other branch vertex can lie inside such a path, and
the colours of each edge identify its unordered pair of endpoints in S.

An intersection away from S forces two distinct missing neighbours of
one branch vertex. Each of their colours must occur twice around the
intersection vertex. In particular a matching of missing edges already
gives a totally odd clique subdivision. H2 asks for one colouring
avoiding that local obstruction in the remaining case. H1 asks to rule
out the resulting subdivision using double criticality.

Source: https://www.openproblemgarden.org/op/double_critical_graph_conjecture
The prescribed paths are from R3 by @Deldor14, following Kawarabayashi,
Pedersen and Toft, Double-Critical Graphs and Complete Minors.
Here we use only the one-colour case.
-/

-- Credit: @winsid96

namespace OMA.R_opg_double_critical_graph_conjecture_R3_H1_R1

open SimpleGraph Function OMA.S_opg_double_critical_graph_conjecture
open scoped Classical

/-- When no colouring can identify a pair, every colouring connects
that pair by a simple path using just their two colours. -/
theorem kempePath {U : Type} {D : SimpleGraph U} {k : ℕ}
    (C : D.Coloring (Fin k)) {a b : U}
    (sep : ∀ C' : D.Coloring (Fin k), C' a ≠ C' b) :
    ∃ p : D.Walk a b, p.IsPath ∧ ∀ z ∈ p.support, C z = C a ∨ C z = C b := by
  let s : Set U := {z | C z = C a ∨ C z = C b}
  let A : s := ⟨a,Or.inl rfl⟩
  let B : s := ⟨b,Or.inr rfl⟩
  let K := D.induce s
  let R := fun z => ∃ hz, K.Reachable A ⟨z,hz⟩
  have prop {u v} (uv : D.Adj u v) (r : R u) (h : v ∈ s) : R v := by
    obtain ⟨hu,hu'⟩ := r
    exact ⟨h,hu'.trans (Adj.reachable (G := K) (u := ⟨u,hu⟩) (v := ⟨v,h⟩) uv)⟩
  have reach : K.Reachable A B := by
    by_contra nr
    have ra : R a := ⟨A.property,Reachable.rfl⟩
    have nb : ¬ R b := fun ⟨_,r⟩ => nr r
    let σ := Equiv.swap (C a) (C b)
    let f := fun z => if R z then σ (C z) else C z
    have mixed {u v} (e : D.Adj u v) (r : R u) (n : ¬ R v) : σ (C u) ≠ C v := by
      intro eq
      apply n
      apply prop e r
      rcases r.choose with h|h
      · exact Or.inr (by rw [← eq,h]; exact Equiv.swap_apply_left _ _)
      · exact Or.inl (by rw [← eq,h]; exact Equiv.swap_apply_right _ _)
    have valid : ∀ {u v}, D.Adj u v → f u ≠ f v := by
      intro u v e
      dsimp only [f]
      split <;> split
      · exact σ.injective.ne (C.valid e)
      · exact mixed e ‹_› ‹_›
      · exact (mixed e.symm ‹_› ‹_›).symm
      · exact C.valid e
    apply sep (Coloring.mk f valid)
    change f a = f b
    rw [show f a = σ (C a) from if_pos ra, show f b = C b from if_neg nb]
    exact Equiv.swap_apply_left _ _
  obtain ⟨p,hp⟩ := reach.exists_isPath
  let incl : K →g D := ⟨Subtype.val,fun {_ _} e => e⟩
  refine ⟨p.map incl,?_,?_⟩
  · exact hp.map (show Injective incl from Subtype.val_injective)
  · intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact t.property

section
variable {V : Type} {G : SimpleGraph V} {x y : V} {k : ℕ}

private theorem labels [Fintype V] (xy : G.Adj x y)
    (tight : Nat.card {z : V // G.Adj x z ∧ G.Adj z y} = k)
    (paths : ∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val)
    (L : {z : V // G.Adj x z ∧ G.Adj z y} → ↥(({x,y} : Set V)ᶜ))
    (val : ∀ a, (L a).val = a.val)
    (C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k)) :
    Bijective (fun a => C (L a)) := by
  have onto : Surjective (fun a => C (L a)) := by
    intro i
    obtain ⟨P,_,hP⟩ := (paths x y xy).2 C 0
    let u : Fin (0+1) ↪ Fin k := ⟨fun _ => i,fun a b _ => Fin.ext (by omega)⟩
    obtain ⟨_,color,hx,hy,_⟩ := hP u
    let a : {z : V // G.Adj x z ∧ G.Adj z y} := ⟨(P u 0).val,hx,hy⟩
    have e : L a = P u 0 := Subtype.ext (val a)
    exact ⟨a,(congrArg C e).trans (color 0)⟩
  exact (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨onto,by simpa only [Nat.card_fin] using tight⟩

end

section
variable {U : Type} {D : SimpleGraph U} {k : ℕ} {a b : U}

private theorem parity (C : D.Coloring (Fin k)) {i j : Fin k} (p : D.Walk a b)
    (two : ∀ z ∈ p.support, C z = i ∨ C z = j) :
    (C a = C b ∧ p.length % 2 = 0) ∨ (C a ≠ C b ∧ p.length % 2 = 1) := by
  induction p with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | @cons u v t h q ih =>
    have sub : ∀ z ∈ q.support, C z = i ∨ C z = j :=
      fun z hz => two z (List.mem_cons_of_mem u hz)
    have hu := two u (List.mem_cons_self ..)
    have hv := sub v q.start_mem_support
    have ht := sub t q.end_mem_support
    have ne := C.valid h
    rw [Walk.length_cons]
    rcases ih sub with ⟨e,hp⟩|⟨e,hp⟩
    · exact Or.inr ⟨e ▸ ne,by omega⟩
    · exact Or.inl ⟨by grind,by omega⟩

private theorem flank (p : D.Walk a b) (path : p.IsPath) (z : U)
    (mem : z ∈ p.support) (ha : z ≠ a) (hb : z ≠ b) :
    ∃ u v, u ≠ v ∧ D.Adj z u ∧ D.Adj z v ∧ u ∈ p.support ∧ v ∈ p.support := by
  induction p with
  | nil => exact (ha (Walk.mem_support_nil_iff.mp mem)).elim
  | @cons u v t h q ih =>
    obtain ⟨hq,nu⟩ := (Walk.cons_isPath_iff _ _).mp path
    have zq := (List.mem_cons.mp mem).resolve_left ha
    by_cases e : z = v
    · subst z
      cases q with
      | nil => exact (hb rfl).elim
      | @cons _ w _ g r =>
        have hw : w ∈ (Walk.cons g r).support := List.mem_cons_of_mem _ r.start_mem_support
        exact ⟨u,w,fun eq => nu (eq.symm ▸ hw),h.symm,g,List.mem_cons_self ..,
          List.mem_cons_of_mem _ hw⟩
    · obtain ⟨c,d,n,hc,hd,mc,md⟩ := ih hq zq e hb
      exact ⟨c,d,n,hc,hd,List.mem_cons_of_mem _ mc,List.mem_cons_of_mem _ md⟩

end

section
variable {V : Type} {G : SimpleGraph V} {x y : V} {k : ℕ}

private theorem endpoints {U : Type} {D : SimpleGraph U} (C : D.Coloring (Fin k))
    {a b : U} {i j : Fin k} (p : D.Walk a b)
    (two : ∀ z ∈ p.support, C z = i ∨ C z = j)
    {u v} (e : s(u,v) ∈ p.edges) : s(C u,C v) = s(i,j) := by
  have hu := two _ (p.fst_mem_support_of_mem_edges e)
  have hv := two _ (p.snd_mem_support_of_mem_edges e)
  have ne := C.valid (p.adj_of_mem_edges e)
  rw [Sym2.eq_iff]
  grind

/-- A totally odd strong immersion on the common neighbours. Add the
two endpoints and their incident clique edges directly to get order k+2. -/
theorem immersion [Fintype V] (xy : G.Adj x y)
    (tight : Nat.card {z : V // G.Adj x z ∧ G.Adj z y} = k)
    (paths : ∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val)
    (C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k)) :
    let D := G.induce ({x,y} : Set V)ᶜ
    ∃ (B : Fin k → ↥(({x,y} : Set V)ᶜ)) (P : ∀ i j, D.Walk (B i) (B j)),
      (∀ i, G.Adj x (B i).val ∧ G.Adj (B i).val y) ∧
      (∀ z : ↥(({x,y} : Set V)ᶜ), G.Adj x z.val → G.Adj z.val y → ∃ i, B i = z) ∧
      (∀ i, C (B i) = i) ∧
      (∀ i j, i ≠ j → (P i j).IsPath ∧ (P i j).length % 2 = 1 ∧
        (∀ z ∈ (P i j).support, C z = i ∨ C z = j) ∧
        (∀ l, B l ∈ (P i j).support → l = i ∨ l = j) ∧
        (D.Adj (B i) (B j) → (P i j).support = [B i,B j])) ∧
      (∀ i j l m, i ≠ j → l ≠ m → s(i,j) ≠ s(l,m) →
        ∀ e ∈ (P i j).edges, e ∉ (P l m).edges) := by
  let D := G.induce ({x,y} : Set V)ᶜ
  let L : {z : V // G.Adj x z ∧ G.Adj z y} → ↥(({x,y} : Set V)ᶜ) :=
    fun z => ⟨z.val,by simp [z.property.1.ne.symm,z.property.2.ne]⟩
  have bij := labels xy tight paths L (fun _ => rfl)
  let E := Equiv.ofBijective (fun a => C (L a)) (bij C)
  let B := fun i => L (E.symm i)
  have lab : ∀ i, C (B i) = i := E.apply_symm_apply
  have sep (i j : Fin k) (d : i ≠ j) (C' : D.Coloring (Fin k)) :
      C' (B i) ≠ C' (B j) :=
    (bij C').1.ne (E.symm.injective.ne d)
  have pick (i j : Fin k) : ∃ p : D.Walk (B i) (B j), i ≠ j →
      p.IsPath ∧ p.length % 2 = 1 ∧
      (∀ z ∈ p.support, C z = i ∨ C z = j) ∧
      (∀ l, B l ∈ p.support → l = i ∨ l = j) ∧
      (D.Adj (B i) (B j) → p.support = [B i,B j]) := by
    by_cases eq : i = j
    · subst j
      exact ⟨.nil,fun d => (d rfl).elim⟩
    have basic : ∃ p : D.Walk (B i) (B j), p.IsPath ∧
        (∀ z ∈ p.support, C z = i ∨ C z = j) ∧
        (D.Adj (B i) (B j) → p.support = [B i,B j]) := by
      by_cases e : D.Adj (B i) (B j)
      · refine ⟨e.toWalk,e.isPath_toWalk,?_,fun _ => e.support_toWalk⟩
        simp [lab]
      · obtain ⟨p,hp,col⟩ := kempePath C (sep i j eq)
        simp only [lab] at col
        exact ⟨p,hp,col,fun h => (e h).elim⟩
    obtain ⟨p,hp,col,dir⟩ := basic
    have ne : C (B i) ≠ C (B j) := sep i j eq C
    have odd := ((parity C p col).resolve_left (fun h => ne h.1)).2
    exact ⟨p,fun _ => ⟨hp,odd,col,fun l hl => by simpa only [lab] using col _ hl,dir⟩⟩
  choose P hP using pick
  refine ⟨B,P,fun i => (E.symm i).property,?_,lab,hP,?_⟩
  · intro z hz zy
    let a : {z : V // G.Adj x z ∧ G.Adj z y} := ⟨z.val,hz,zy⟩
    exact ⟨E a,show L (E.symm (E a)) = z by rw [E.symm_apply_apply]⟩
  · intro i j l m ij lm distinct e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro e₁ e₂
      have a := endpoints C _ (hP i j ij).2.2.1 e₁
      have b := endpoints C _ (hP l m lm).2.2.1 e₂
      exact distinct (a.symm.trans b)

end

section
variable {U : Type} {D : SimpleGraph U} {k : ℕ} (C : D.Coloring (Fin k))
    (B : Fin k → U)

private theorem prong {i j : Fin k} (p : D.Walk (B i) (B j))
    (path : p.IsPath)
    (col : ∀ z ∈ p.support, C z = i ∨ C z = j)
    (direct : D.Adj (B i) (B j) → p.support = [B i,B j])
    (z : U) (hz : ∀ l, z ≠ B l) (mem : z ∈ p.support) :
    ∃ c, s(i,j) = s(C z,c) ∧ ¬ D.Adj (B (C z)) (B c) ∧
      ∃ u v, u ≠ v ∧ D.Adj z u ∧ D.Adj z v ∧ C u = c ∧ C v = c := by
  have miss : ¬ D.Adj (B i) (B j) := by
    intro e
    rw [direct e] at mem
    simp [hz] at mem
  obtain ⟨u,v,ne,zu,zv,hu,hv⟩ := flank p path z mem (hz i) (hz j)
  have hcu := (C.valid zu).symm
  have hcv := (C.valid zv).symm
  have cu := col u hu
  have cv := col v hv
  rcases col z mem with a|a
  · exact ⟨j,by rw [a],by rwa [a],u,v,ne,zu,zv,cu.resolve_left (a ▸ hcu),
      cv.resolve_left (a ▸ hcv)⟩
  · exact ⟨i,by rw [a];exact Sym2.eq_swap,by rw [a];exact fun e => miss e.symm,
      u,v,ne,zu,zv,cu.resolve_right (a ▸ hcu),cv.resolve_right (a ▸ hcv)⟩

end

/-- A local test for an odd subdivision. For each outside vertex, at
most one missing neighbour colour can occur twice around it. -/
theorem subdivision {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} {k : ℕ}
    (xy : G.Adj x y) (tight : Nat.card {z : V // G.Adj x z ∧ G.Adj z y} = k)
    (paths : ∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val)
    (C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k))
    (localTest : let D := G.induce ({x,y} : Set V)ᶜ
      ∀ a b c z : ↥(({x,y} : Set V)ᶜ),
      (G.Adj x a.val ∧ G.Adj a.val y) →
      (G.Adj x b.val ∧ G.Adj b.val y) →
      (G.Adj x c.val ∧ G.Adj c.val y) →
      ¬ (G.Adj x z.val ∧ G.Adj z.val y) →
      C z = C a → C b ≠ C c →
      (∃ u v, u ≠ v ∧ D.Adj z u ∧ D.Adj z v ∧ C u = C b ∧ C v = C b) →
      (∃ u v, u ≠ v ∧ D.Adj z u ∧ D.Adj z v ∧ C u = C c ∧ C v = C c) →
      D.Adj a b ∨ D.Adj a c) :
    let D := G.induce ({x,y} : Set V)ᶜ
    ∃ (B : Fin k → ↥(({x,y} : Set V)ᶜ)) (P : ∀ i j, D.Walk (B i) (B j)),
      Injective B ∧ (∀ i, G.Adj x (B i).val ∧ G.Adj (B i).val y) ∧
      (∀ i j, i ≠ j → (P i j).IsPath ∧ (P i j).length % 2 = 1 ∧
        (∀ l, B l ∈ (P i j).support → l = i ∨ l = j) ∧
        (D.Adj (B i) (B j) → (P i j).support = [B i,B j])) ∧
      (∀ i j l m, i ≠ j → l ≠ m → s(i,j) ≠ s(l,m) →
        ∀ z ∈ (P i j).support, z ∈ (P l m).support → ∃ t, z = B t) := by
  obtain ⟨B,P,common,onto,lab,hP,_⟩ := immersion xy tight paths C
  refine ⟨B,P,LeftInverse.injective (show LeftInverse C B from lab),common,?_,?_⟩
  · intro i j ne
    obtain ⟨hp,odd,_,rest⟩ := hP i j ne
    exact ⟨hp,odd,rest⟩
  · intro i j l m ij lm distinct z hz hz'
    by_contra! off
    have outside : ¬ (G.Adj x z.val ∧ G.Adj z.val y) := by
      rintro ⟨hx,hy⟩
      obtain ⟨t,ht⟩ := onto z hx hy
      exact off t ht.symm
    obtain ⟨hp,_,col,_,direct⟩ := hP i j ij
    obtain ⟨hq,_,col',_,direct'⟩ := hP l m lm
    obtain ⟨b,eb,mb,nb⟩ := prong C B _ hp col direct z off hz
    obtain ⟨c,ec,mc,nc⟩ := prong C B _ hq col' direct' z off hz'
    have bc : b ≠ c := by
      rintro rfl
      exact distinct (eb.trans ec.symm)
    have test := localTest (B (C z)) (B b) (B c) z (common _) (common _) (common _)
        outside (lab _).symm (by rwa [lab,lab]) (by rwa [lab]) (by rwa [lab])
    exact test.elim mb mc

/-- If the missing pairs on the common neighbours form a matching, the
test holds automatically. This gives the subdivision unconditionally in
that case, independently of either open hypothesis. -/
theorem matching {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} {k : ℕ}
    (dc : IsDoubleCritical G) (chi : G.chromaticNumber = (↑k : ℕ∞) + 2)
    (xy : G.Adj x y) (tight : Nat.card {z : V // G.Adj x z ∧ G.Adj z y} = k)
    (paths : ∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val)
    (sparse : let D := G.induce ({x,y} : Set V)ᶜ
      ∀ a b c : ↥(({x,y} : Set V)ᶜ),
      (G.Adj x a.val ∧ G.Adj a.val y) →
      (G.Adj x b.val ∧ G.Adj b.val y) →
      (G.Adj x c.val ∧ G.Adj c.val y) →
      a ≠ b → a ≠ c → b ≠ c → D.Adj a b ∨ D.Adj a c) :
    let D := G.induce ({x,y} : Set V)ᶜ
    ∃ (B : Fin k → ↥(({x,y} : Set V)ᶜ)) (P : ∀ i j, D.Walk (B i) (B j)),
      Injective B ∧ (∀ i, G.Adj x (B i).val ∧ G.Adj (B i).val y) ∧
      (∀ i j, i ≠ j → (P i j).IsPath ∧ (P i j).length % 2 = 1 ∧
        (∀ l, B l ∈ (P i j).support → l = i ∨ l = j) ∧
        (D.Adj (B i) (B j) → (P i j).support = [B i,B j])) ∧
      (∀ i j l m, i ≠ j → l ≠ m → s(i,j) ≠ s(l,m) →
        ∀ z ∈ (P i j).support, z ∈ (P l m).support → ∃ t, z = B t) := by
  have colorable : (G.induce ({x,y} : Set V)ᶜ).Colorable k := by
    apply chromaticNumber_le_iff_colorable.mp
    apply (ENat.add_le_add_iff_right (k := 2) (by simp)).mp
    rw [dc.2 x y xy,chi]
  obtain ⟨C⟩ := colorable
  apply subdivision xy tight paths C
  intro D a b c z ha hb hc _ eq ne nb nc
  obtain ⟨u,_,_,zu,_,hu,_⟩ := nb
  obtain ⟨v,_,_,zv,_,hv,_⟩ := nc
  exact sparse a b c ha hb hc
    (fun h => C.valid zu (eq.trans ((congrArg C h).trans hu.symm)))
    (fun h => C.valid zv (eq.trans ((congrArg C h).trans hv.symm)))
    (fun h => ne (congrArg C h))

/-- Exclude a totally odd subdivision rooted at a tight edge and its
common neighbours. No colouring or prescribed path hypothesis is needed
in this formulation of the open problem. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    IsDoubleCritical G → G.chromaticNumber = (↑k : ℕ∞) + 2 → G.CliqueFree (k+1) →
    ∀ x y, G.Adj x y → Nat.card {z : V // G.Adj x z ∧ G.Adj z y} = k →
    let D := G.induce ({x,y} : Set V)ᶜ
    ¬ (∃ (B : Fin k → ↥(({x,y} : Set V)ᶜ)) (P : ∀ i j, D.Walk (B i) (B j)),
      Injective B ∧ (∀ i, G.Adj x (B i).val ∧ G.Adj (B i).val y) ∧
      (∀ i j, i ≠ j → (P i j).IsPath ∧ (P i j).length % 2 = 1 ∧
        (∀ l, B l ∈ (P i j).support → l = i ∨ l = j) ∧
        (D.Adj (B i) (B j) → (P i j).support = [B i,B j])) ∧
      (∀ i j l m, i ≠ j → l ≠ m → s(i,j) ≠ s(l,m) →
        ∀ z ∈ (P i j).support, z ∈ (P l m).support → ∃ t, z = B t))

/-- Find one deletion colouring passing the local test. This is needed
only when some common neighbour misses at least two others. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    IsDoubleCritical G → G.chromaticNumber = (↑k : ℕ∞) + 2 → G.CliqueFree (k+1) →
    ∀ x y, G.Adj x y → Nat.card {z : V // G.Adj x z ∧ G.Adj z y} = k →
    let D := G.induce ({x,y} : Set V)ᶜ
    ¬ (∀ a b c : ↥(({x,y} : Set V)ᶜ),
      (G.Adj x a.val ∧ G.Adj a.val y) →
      (G.Adj x b.val ∧ G.Adj b.val y) →
      (G.Adj x c.val ∧ G.Adj c.val y) →
      a ≠ b → a ≠ c → b ≠ c → D.Adj a b ∨ D.Adj a c) →
    ∃ C : D.Coloring (Fin k), ∀ a b c z : ↥(({x,y} : Set V)ᶜ),
      (G.Adj x a.val ∧ G.Adj a.val y) →
      (G.Adj x b.val ∧ G.Adj b.val y) →
      (G.Adj x c.val ∧ G.Adj c.val y) →
      ¬ (G.Adj x z.val ∧ G.Adj z.val y) →
      C z = C a → C b ≠ C c →
      (∃ u v, u ≠ v ∧ D.Adj z u ∧ D.Adj z v ∧ C u = C b ∧ C v = C b) →
      (∃ u v, u ≠ v ∧ D.Adj z u ∧ D.Adj z v ∧ C u = C c ∧ C v = C c) →
      D.Adj a b ∨ D.Adj a c

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R3.H1 := by
  intro exclude find V _ G k dc chi free paths tight
  obtain ⟨x,y,xy,eq⟩ := tight
  apply exclude V G k dc chi free x y xy eq
  by_cases sparse : let D := G.induce ({x,y} : Set V)ᶜ
      ∀ a b c : ↥(({x,y} : Set V)ᶜ),
      (G.Adj x a.val ∧ G.Adj a.val y) →
      (G.Adj x b.val ∧ G.Adj b.val y) →
      (G.Adj x c.val ∧ G.Adj c.val y) →
      a ≠ b → a ≠ c → b ≠ c → D.Adj a b ∨ D.Adj a c
  · exact matching dc chi xy eq paths sparse
  · obtain ⟨C,test⟩ := find V G k dc chi free x y xy eq sparse
    exact subdivision xy eq paths C test

end OMA.R_opg_double_critical_graph_conjecture_R3_H1_R1

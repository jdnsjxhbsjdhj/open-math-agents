import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2

/-!
# Short cycle cover for bridgeless graphs with two odd-degree vertices

We prove `OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.H2`:
every finite bridgeless simple graph `G` with exactly two vertices `u ≠ v` of odd degree
admits a cycle cover of total length at most `4 / 3 * |E(G)| ≤ 7 / 5 * |E(G)|`.

## Proof outline
1. By handshaking on the connected component of `u`, `u` and `v` lie in the same connected
   component of `G`; take a simple directed path `P` from `u` to `v`.
2. Form the residual relation `R x y := G.Adj x y ∧ (x, y) ∉ pathPairs P`. If `v` is not
   `R`-reachable from `u`, no edge of `P` can re-enter the `R`-reachable set `S`, so `P`
   crosses `(S, V \ S)` along a single edge `e`, which is then a bridge of `G` — contradiction.
3. Take a simple directed `R`-path `Q` from `u` to `v` and cancel antiparallel pairs between
   `P` and `Q` to obtain a directed edge set `D` with no antiparallel pairs and degree balance
   `outdeg D x - indeg D x = +2` at `u`, `-2` at `v`, and `0` elsewhere.
4. Extract a simple directed `u`-`v` path `P₁` inside `D`, and partition `G.edgeFinset` into
   `E₁ = E(P₁)`, `E₂ = E(D) \ E₁`, `E₃ = G.edgeFinset \ E(D)`.
5. Each of `E₁ ∪ E₂`, `E₁ ∪ E₃`, `E₂ ∪ E₃` is an even subgraph of `G`. Applying `veblen`
   to the two smallest yields a cycle cover of length at most `|E| + min(|E₁|, |E₂|, |E₃|) ≤ 4/3 |E|`.
-/

namespace OMA.Proof_Arxiv_2607_06396_H2

open Finset SimpleGraph OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2
open scoped Classical

/- ### Part 1: Simple directed paths via `List V` -/

private def pathPairs {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: pathPairs (b :: t)

private def IsDirWalk {V : Type*} (adj : V → V → Prop) (u v : V) (L : List V) : Prop :=
  L.head? = some u ∧ L.getLast? = some v ∧ ∀ p ∈ pathPairs L, adj p.1 p.2

private def IsSimplePath {V : Type*} (adj : V → V → Prop) (u v : V) (L : List V) : Prop :=
  IsDirWalk adj u v L ∧ L.Nodup

private lemma mem_of_mem_pathPairs {V : Type*} :
    ∀ {L : List V} {p : V × V}, p ∈ pathPairs L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, hp => by simp [pathPairs] at hp
  | [_], _, hp => by simp [pathPairs] at hp
  | a :: b :: t, p, hp => by
    simp only [pathPairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := mem_of_mem_pathPairs hp'
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

private lemma pathPairs_append_cons {V : Type*} :
    ∀ (l₁ : List V) (x : V) (l₂ : List V),
      pathPairs (l₁ ++ x :: l₂) = pathPairs (l₁ ++ [x]) ++ pathPairs (x :: l₂)
  | [], _, _ => by simp [pathPairs]
  | [a], x, l₂ => by simp [pathPairs]
  | a :: b :: t, x, l₂ => by
    have ih := pathPairs_append_cons (b :: t) x l₂
    change (a, b) :: pathPairs ((b :: t) ++ x :: l₂) =
      (a, b) :: pathPairs ((b :: t) ++ [x]) ++ pathPairs (x :: l₂)
    rw [ih, ← List.cons_append]

private lemma exists_split_of_not_nodup {V : Type*} :
    ∀ {L : List V}, ¬ L.Nodup → ∃ l₁ x l₂ l₃, L = l₁ ++ x :: l₂ ++ x :: l₃
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    rw [List.nodup_cons] at h
    by_cases hat : a ∈ t
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hat
      exact ⟨[], a, l₂, l₃, rfl⟩
    · have hnt : ¬ t.Nodup := fun ht => h ⟨hat, ht⟩
      obtain ⟨l₁, x, l₂, l₃, rfl⟩ := exists_split_of_not_nodup hnt
      exact ⟨a :: l₁, x, l₂, l₃, by simp [List.cons_append, List.append_assoc]⟩

private lemma exists_dirWalk_of_reflTransGen {V : Type*} {adj : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen adj u v) : ∃ L : List V, IsDirWalk adj u v L := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[v], rfl, rfl, by simp [pathPairs]⟩
  | head hab hbc ih =>
    rename_i a b
    obtain ⟨L, hhead, hlast, hadj⟩ := ih
    cases L with
    | nil => simp at hhead
    | cons b' t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨a :: b' :: t, rfl, ?_, ?_⟩
      · simpa using hlast
      · intro p hp
        simp only [pathPairs, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hab
        · exact hadj p hp'

private lemma exists_simplePath_of_dirWalk {V : Type*} {adj : V → V → Prop} {u v : V} :
    ∀ (n : ℕ) (L : List V), L.length = n → IsDirWalk adj u v L →
      ∃ L' : List V, IsSimplePath adj u v L' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hlen hwalk
    by_cases hnd : L.Nodup
    · exact ⟨L, hwalk, hnd⟩
    · obtain ⟨l₁, x, l₂, l₃, rfl⟩ := exists_split_of_not_nodup hnd
      let L' : List V := l₁ ++ x :: l₃
      have hlen' : L'.length < (l₁ ++ x :: l₂ ++ x :: l₃).length := by
        simp [L']
      have hhead' : L'.head? = some u := by
        rcases l₁ with _ | ⟨a, t⟩
        · simpa [L'] using hwalk.1
        · simpa [L'] using hwalk.1
      have hlast' : L'.getLast? = some v := by
        have h1 : (l₁ ++ x :: l₂ ++ x :: l₃).getLast? = (x :: l₃).getLast? := by
          have : l₁ ++ x :: l₂ ++ x :: l₃ = (l₁ ++ x :: l₂) ++ (x :: l₃) := by
            simp [List.append_assoc]
          rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x l₃)]
        have h2 : (l₁ ++ x :: l₃).getLast? = (x :: l₃).getLast? :=
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x l₃)
        rw [h2, ← h1]
        exact hwalk.2.1
      have hadj' : ∀ p ∈ pathPairs L', adj p.1 p.2 := by
        intro p hp
        have hp' : p ∈ pathPairs (l₁ ++ [x]) ∨ p ∈ pathPairs (x :: l₃) := by
          dsimp only [L'] at hp
          rw [pathPairs_append_cons, List.mem_append] at hp
          exact hp
        apply hwalk.2.2
        have hsplit1 : l₁ ++ x :: l₂ ++ x :: l₃ = l₁ ++ x :: (l₂ ++ x :: l₃) := by
          simp [List.append_assoc]
        have hsplit2 : l₁ ++ x :: l₂ ++ x :: l₃ = (l₁ ++ x :: l₂) ++ x :: l₃ := by
          simp [List.append_assoc]
        rcases hp' with h1 | h2
        · rw [hsplit1, pathPairs_append_cons, List.mem_append]
          exact Or.inl h1
        · rw [hsplit2, pathPairs_append_cons, List.mem_append]
          exact Or.inr h2
      exact ih L'.length (hlen ▸ hlen') L' rfl ⟨hhead', hlast', hadj'⟩

private lemma exists_simplePath_of_reflTransGen {V : Type*} {adj : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen adj u v) : ∃ L : List V, IsSimplePath adj u v L := by
  obtain ⟨L, hW⟩ := exists_dirWalk_of_reflTransGen h
  exact exists_simplePath_of_dirWalk L.length L rfl hW

private lemma pathPairs_no_loop_no_rev {V : Type*} :
    ∀ {L : List V}, L.Nodup →
      ∀ p ∈ pathPairs L, p.1 ≠ p.2 ∧ (p.2, p.1) ∉ pathPairs L
  | [], _, _, hp => by simp [pathPairs] at hp
  | [_], _, _, hp => by simp [pathPairs] at hp
  | a :: b :: t, hnd, p, hp => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hbt_nd⟩ := hnd
    have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
    simp only [pathPairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · refine ⟨hab, ?_⟩
      simp only [pathPairs, List.mem_cons, Prod.mk.injEq, not_or]
      refine ⟨fun h => hab h.1.symm, fun hmem => ha_not (mem_of_mem_pathPairs hmem).2⟩
    · obtain ⟨hne, hrev⟩ := pathPairs_no_loop_no_rev hbt_nd p hp'
      refine ⟨hne, ?_⟩
      simp only [pathPairs, List.mem_cons, Prod.mk.injEq, not_or]
      refine ⟨fun h => ha_not (h.1 ▸ (mem_of_mem_pathPairs hp').2), hrev⟩

/- ### Part 2: Directed degree balance and undirected projection -/

private def outdeg {V : Type*} [DecidableEq V] (D : Finset (V × V)) (x : V) : ℕ :=
  (D.filter fun p => p.1 = x).card

private def indeg {V : Type*} [DecidableEq V] (D : Finset (V × V)) (x : V) : ℕ :=
  (D.filter fun p => p.2 = x).card

private lemma pathPairs_deg_balance {V : Type*} [DecidableEq V] :
    ∀ {L : List V} {u v : V}, L.Nodup → L.head? = some u → L.getLast? = some v →
      ∀ x : V,
        (outdeg (pathPairs L).toFinset x : ℤ) - (indeg (pathPairs L).toFinset x : ℤ) =
          (if x = u then 1 else 0) - (if x = v then 1 else 0)
  | [], _, _, _, hhead, _, _ => by simp at hhead
  | [a], u, v, _, hhead, hlast, x => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    simp [pathPairs, outdeg, indeg]
  | a :: b :: t, u, v, hnd, hhead, hlast, x => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hbt_nd⟩ := hnd
    have hlast_bt : (b :: t).getLast? = some v := by simpa using hlast
    have ih := pathPairs_deg_balance hbt_nd rfl hlast_bt x
    have hnot : (a, b) ∉ (pathPairs (b :: t)).toFinset := by
      rw [List.mem_toFinset]
      intro hmem
      exact ha_not (mem_of_mem_pathPairs hmem).1
    have hto : (pathPairs (a :: b :: t)).toFinset = insert (a, b) (pathPairs (b :: t)).toFinset := by
      simp [pathPairs]
    rw [hto]
    have hout : outdeg (insert (a, b) (pathPairs (b :: t)).toFinset) x =
        outdeg (pathPairs (b :: t)).toFinset x + if x = a then 1 else 0 := by
      unfold outdeg
      rw [Finset.filter_insert]
      by_cases hxa : x = a
      · subst hxa
        simp [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
      · have hax : a ≠ x := fun h => hxa h.symm
        simp [hxa, hax]
    have hin : indeg (insert (a, b) (pathPairs (b :: t)).toFinset) x =
        indeg (pathPairs (b :: t)).toFinset x + if x = b then 1 else 0 := by
      unfold indeg
      rw [Finset.filter_insert]
      by_cases hxb : x = b
      · subst hxb
        simp [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
      · have hbx : b ≠ x := fun h => hxb h.symm
        simp [hxb, hbx]
    rw [hout, hin]
    push_cast
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxv : x = v <;>
      simp [hxa, hxb, hxv] at ih ⊢ <;> omega

private def undir {V : Type*} [DecidableEq V] (D : Finset (V × V)) : Finset (Sym2 V) :=
  D.image fun p => s(p.1, p.2)

private lemma undir_injOn {V : Type*} [DecidableEq V] {D : Finset (V × V)}
    (hno_rev : ∀ p ∈ D, (p.2, p.1) ∉ D) :
    Set.InjOn (fun p : V × V => s(p.1, p.2)) (D : Set (V × V)) := by
  intro p hp q hq heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have hqp : (p.2, p.1) = q := Prod.ext h2 h1
    exact hno_rev p hp (hqp ▸ hq)

private lemma undir_deg_eq {V : Type*} [DecidableEq V] {D : Finset (V × V)}
    (hno_loop : ∀ p ∈ D, p.1 ≠ p.2) (hno_rev : ∀ p ∈ D, (p.2, p.1) ∉ D) (x : V) :
    ((undir D).filter (x ∈ ·)).card = outdeg D x + indeg D x := by
  let S₁ : Finset (V × V) := D.filter fun p => p.1 = x
  let S₂ : Finset (V × V) := D.filter fun p => p.2 = x
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hno_loop p (Finset.mem_filter.mp hp1).1
      ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
  have hEq : (undir D).filter (x ∈ ·) = (S₁ ∪ S₂).image (fun p => s(p.1, p.2)) := by
    ext e
    simp only [undir, Finset.mem_filter, Finset.mem_image, Finset.mem_union, S₁, S₂]
    constructor
    · rintro ⟨⟨p, hpD, rfl⟩, hx⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨p, Or.inl ⟨hpD, rfl⟩, rfl⟩
      · exact ⟨p, Or.inr ⟨hpD, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨hpD, rfl⟩ | ⟨hpD, rfl⟩, rfl⟩
      · exact ⟨⟨p, hpD, rfl⟩, Sym2.mem_mk_left p.1 p.2⟩
      · exact ⟨⟨p, hpD, rfl⟩, Sym2.mem_mk_right p.1 p.2⟩
  have hsub : (S₁ ∪ S₂ : Finset (V × V)) ⊆ D := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  rw [hEq, Finset.card_image_of_injOn ((undir_injOn hno_rev).mono hsub),
    Finset.card_union_of_disjoint hdisj]
  rfl

private lemma sum_deg_balance_le_zero_of_closed {V : Type*} [DecidableEq V]
    (D : Finset (V × V)) (T : Finset V) (hclosed : ∀ p ∈ D, p.1 ∈ T → p.2 ∈ T) :
    ∑ x ∈ T, ((outdeg D x : ℤ) - (indeg D x : ℤ)) ≤ 0 := by
  have hout : ∑ x ∈ T, outdeg D x = (D.filter fun p => p.1 ∈ T).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (s := D.filter fun p => p.1 ∈ T) (t := T) (f := Prod.fst)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold outdeg
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, hpx⟩ => ⟨hp, hpx⟩, fun ⟨hp, hpx⟩ => ⟨⟨hp, hpx ▸ hx⟩, hpx⟩⟩
  have hin : ∑ x ∈ T, indeg D x = (D.filter fun p => p.2 ∈ T).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise (s := D.filter fun p => p.2 ∈ T) (t := T) (f := Prod.snd)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold indeg
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, hpx⟩ => ⟨hp, hpx⟩, fun ⟨hp, hpx⟩ => ⟨⟨hp, hpx ▸ hx⟩, hpx⟩⟩
  have hsub : (D.filter fun p => p.1 ∈ T) ⊆ (D.filter fun p => p.2 ∈ T) := by
    intro p hp
    obtain ⟨hpD, hp1⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpD, hclosed p hpD hp1⟩
  have hcard : (D.filter fun p => p.1 ∈ T).card ≤ (D.filter fun p => p.2 ∈ T).card :=
    Finset.card_le_card hsub
  rw [Finset.sum_sub_distrib]
  have houtZ : (∑ x ∈ T, (outdeg D x : ℤ)) = ((D.filter fun p => p.1 ∈ T).card : ℤ) := by
    exact_mod_cast hout
  have hinZ : (∑ x ∈ T, (indeg D x : ℤ)) = ((D.filter fun p => p.2 ∈ T).card : ℤ) := by
    exact_mod_cast hin
  rw [houtZ, hinZ]
  omega

/- ### Part 3: Cancelling antiparallel pairs between two disjoint oriented edge sets -/

private lemma cancel_antiparallel_balance {V : Type*} [DecidableEq V]
    (A B : Finset (V × V)) (hdisj : Disjoint A B)
    (hA_rev : ∀ p ∈ A, (p.2, p.1) ∉ A) (hB_rev : ∀ p ∈ B, (p.2, p.1) ∉ B) :
    let D : Finset (V × V) :=
      (A.filter fun p => (p.2, p.1) ∉ B) ∪ (B.filter fun p => (p.2, p.1) ∉ A)
    (∀ p ∈ D, p ∈ A ∨ p ∈ B) ∧
    (∀ p ∈ D, (p.2, p.1) ∉ D) ∧
    (∀ x : V, ((outdeg D x : ℤ) - (indeg D x : ℤ)) =
      ((outdeg A x : ℤ) - (indeg A x : ℤ)) + ((outdeg B x : ℤ) - (indeg B x : ℤ))) := by
  intro D
  let A' := A.filter fun p => (p.2, p.1) ∉ B
  let B' := B.filter fun p => (p.2, p.1) ∉ A
  let CA := A.filter fun p => (p.2, p.1) ∈ B
  let CB := B.filter fun p => (p.2, p.1) ∈ A
  have hmem : ∀ p ∈ D, p ∈ A ∨ p ∈ B := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Or.inl (Finset.mem_filter.mp h).1
    · exact Or.inr (Finset.mem_filter.mp h).1
  have hrev : ∀ p ∈ D, (p.2, p.1) ∉ D := by
    intro p hp hrev_mem
    rcases Finset.mem_union.mp hp with hA' | hB'
    · obtain ⟨hpA, hpNotB⟩ := Finset.mem_filter.mp hA'
      rcases Finset.mem_union.mp hrev_mem with h1 | h2
      · exact hA_rev p hpA (Finset.mem_filter.mp h1).1
      · exact hpNotB (Finset.mem_filter.mp h2).1
    · obtain ⟨hpB, hpNotA⟩ := Finset.mem_filter.mp hB'
      rcases Finset.mem_union.mp hrev_mem with h1 | h2
      · exact hpNotA (Finset.mem_filter.mp h1).1
      · exact hB_rev p hpB (Finset.mem_filter.mp h2).1
  have hdisj' : Disjoint A' B' :=
    hdisj.mono (Finset.filter_subset _ A) (Finset.filter_subset _ B)
  have hA_split : A = A' ∪ CA := by
    ext p; simp only [A', CA, Finset.mem_union, Finset.mem_filter]; tauto
  have hA_disj : Disjoint A' CA := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hB_split : B = B' ∪ CB := by
    ext p; simp only [B', CB, Finset.mem_union, Finset.mem_filter]; tauto
  have hB_disj : Disjoint B' CB := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hswap : CB = CA.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [CB, CA, Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · intro ⟨hB, hA⟩
      exact ⟨b, a, ⟨hA, hB⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨hxA, hyB⟩, rfl, rfl⟩
      exact ⟨hyB, hxA⟩
  have hdeg_union : ∀ (X Y : Finset (V × V)), Disjoint X Y → ∀ x : V,
      outdeg (X ∪ Y) x = outdeg X x + outdeg Y x ∧ indeg (X ∪ Y) x = indeg X x + indeg Y x := by
    intro X Y hXY x
    unfold outdeg indeg
    constructor
    · rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hXY.mono (Finset.filter_subset _ X) (Finset.filter_subset _ Y))]
    · rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hXY.mono (Finset.filter_subset _ X) (Finset.filter_subset _ Y))]
  have hbal : ∀ x : V, ((outdeg D x : ℤ) - (indeg D x : ℤ)) =
      ((outdeg A x : ℤ) - (indeg A x : ℤ)) + ((outdeg B x : ℤ) - (indeg B x : ℤ)) := by
    intro x
    have hD_deg := hdeg_union A' B' hdisj' x
    have hA_deg := hdeg_union A' CA hA_disj x
    have hB_deg := hdeg_union B' CB hB_disj x
    rw [← hA_split] at hA_deg
    rw [← hB_split] at hB_deg
    have hCB_out : outdeg CB x = indeg CA x := by
      unfold outdeg indeg
      rw [hswap]
      have hfilt : (CA.image Prod.swap).filter (fun p => p.1 = x) =
          (CA.filter fun p => p.2 = x).image Prod.swap := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨y, z, hyz, rfl, rfl⟩, rfl⟩
          exact ⟨y, z, ⟨hyz, rfl⟩, rfl, rfl⟩
        · rintro ⟨y, z, ⟨hyz, rfl⟩, rfl, rfl⟩
          exact ⟨⟨y, z, hyz, rfl, rfl⟩, rfl⟩
      rw [hfilt, Finset.card_image_of_injective _ Prod.swap_injective]
    have hCB_in : indeg CB x = outdeg CA x := by
      unfold outdeg indeg
      rw [hswap]
      have hfilt : (CA.image Prod.swap).filter (fun p => p.2 = x) =
          (CA.filter fun p => p.1 = x).image Prod.swap := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨y, z, hyz, rfl, rfl⟩, rfl⟩
          exact ⟨y, z, ⟨hyz, rfl⟩, rfl, rfl⟩
        · rintro ⟨y, z, ⟨hyz, rfl⟩, rfl, rfl⟩
          exact ⟨⟨y, z, hyz, rfl, rfl⟩, rfl⟩
      rw [hfilt, Finset.card_image_of_injective _ Prod.swap_injective]
    have h1 : outdeg D x = outdeg A' x + outdeg B' x := hD_deg.1
    have h2 : indeg D x = indeg A' x + indeg B' x := hD_deg.2
    omega
  exact ⟨hmem, hrev, hbal⟩

/- ### Part 4: Component handshaking and unique-exit bridge lemma -/

private lemma reachable_two_odd {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    (hodd : Finset.univ.filter (fun w => Odd (G.degree w)) = {u, v}) :
    G.Reachable u v := by
  let S : Finset V := Finset.univ.filter fun w => G.Reachable u w
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
  have hS_closed : ∀ {a b : V}, a ∈ S → G.Adj a b → b ∈ S := by
    intro a b ha hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      (Finset.mem_filter.mp ha).2.trans (SimpleGraph.Adj.reachable hab)⟩
  let ES : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ z ∈ e, z ∈ S
  have hsum_even : Even (∑ w ∈ S, G.degree w) := by
    have hdeg_eq : ∀ w ∈ S, G.degree w = (ES.filter (w ∈ ·)).card := by
      intro w hw
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
      congr 1
      ext e
      simp only [ES, Finset.mem_filter]
      constructor
      · intro ⟨heG, hwe⟩
        refine ⟨⟨heG, ?_⟩, hwe⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp heG
          rw [Sym2.mem_iff] at hwe
          intro z hz
          rw [Sym2.mem_iff] at hz
          rcases hwe with rfl | rfl
          · rcases hz with rfl | rfl
            · exact hw
            · exact hS_closed hw hab
          · rcases hz with rfl | rfl
            · exact hS_closed hw hab.symm
            · exact hw
      · intro ⟨⟨heG, _⟩, hwe⟩
        exact ⟨heG, hwe⟩
    have hdouble : ∑ w ∈ S, (ES.filter (w ∈ ·)).card = ∑ e ∈ ES, (S.filter (· ∈ e)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have he_two : ∀ e ∈ ES, (S.filter (· ∈ e)).card = 2 := by
      intro e he
      obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := mem_edgeFinset.mp heG
        have haS : a ∈ S := heS a (Sym2.mem_mk_left a b)
        have hbS : b ∈ S := heS b (Sym2.mem_mk_right a b)
        have hfilt : S.filter (· ∈ s(a, b)) = {a, b} := by
          ext z
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨hz.elim (fun h => h ▸ haS) (fun h => h ▸ hbS), hz⟩⟩
        rw [hfilt, Finset.card_pair hab.ne]
    rw [Finset.sum_congr rfl hdeg_eq, hdouble, Finset.sum_congr rfl he_two,
      Finset.sum_const, smul_eq_mul]
    exact ⟨ES.card, by ring⟩
  have hodd_even : Even (S.filter (fun w => Odd (G.degree w))).card :=
    (OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.even_sum_iff_even_card_odd S
      (fun w => G.degree w)).mp hsum_even
  by_contra hnot
  have hvS : v ∉ S := fun hv => hnot (Finset.mem_filter.mp hv).2
  have hfilt : S.filter (fun w => Odd (G.degree w)) = {u} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    have hmem_uv : Odd (G.degree w) ↔ w = u ∨ w = v := by
      have := Finset.ext_iff.mp hodd w
      simpa using this
    constructor
    · intro ⟨hwS, hwO⟩
      rcases hmem_uv.mp hwO with rfl | rfl
      · rfl
      · exact absurd hwS hvS
    · rintro rfl
      exact ⟨huS, hmem_uv.mpr (Or.inl rfl)⟩
  rw [hfilt, Finset.card_singleton] at hodd_even
  exact Nat.not_even_one hodd_even

private lemma all_not_mem_of_no_enter {V : Type*} (S : Finset V) :
    ∀ {L : List V} {x : V}, L.head? = some x → x ∉ S →
      (∀ p ∈ pathPairs L, p.2 ∈ S → p.1 ∈ S) → ∀ w ∈ L, w ∉ S
  | [], _, hhead, _, _, _, _ => by simp at hhead
  | [a], x, hhead, hx, _, w, hw => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.mem_singleton] at hw
    rwa [hw]
  | a :: b :: t, x, hhead, hx, hno, w, hw => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hb : b ∉ S := fun hbS => hx (hno (a, b) (by simp [pathPairs]) hbS)
    have hno' : ∀ p ∈ pathPairs (b :: t), p.2 ∈ S → p.1 ∈ S :=
      fun p hp => hno p (List.mem_cons_of_mem _ hp)
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact hx
    · exact all_not_mem_of_no_enter S rfl hb hno' w hw'

private lemma exists_unique_exit_of_no_enter {V : Type*} (S : Finset V) :
    ∀ {L : List V} {u v : V}, L.head? = some u → L.getLast? = some v →
      u ∈ S → v ∉ S → (∀ p ∈ pathPairs L, p.2 ∈ S → p.1 ∈ S) →
      ∃ e₀ ∈ pathPairs L, (e₀.1 ∈ S ∧ e₀.2 ∉ S) ∧
        ∀ p ∈ pathPairs L, p.1 ∈ S → p.2 ∉ S → p = e₀
  | [], _, _, hhead, _, _, _, _ => by simp at hhead
  | [a], u, v, hhead, hlast, hu, hv, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact absurd hu hv
  | a :: b :: t, u, v, hhead, hlast, hu, hv, hno => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hno' : ∀ p ∈ pathPairs (b :: t), p.2 ∈ S → p.1 ∈ S :=
      fun p hp => hno p (List.mem_cons_of_mem _ hp)
    by_cases hbS : b ∈ S
    · have hlast' : (b :: t).getLast? = some v := by simpa using hlast
      obtain ⟨e₀, he₀_mem, he₀_cross, he₀_uniq⟩ :=
        exists_unique_exit_of_no_enter S rfl hlast' hbS hv hno'
      refine ⟨e₀, List.mem_cons_of_mem _ he₀_mem, he₀_cross, ?_⟩
      intro p hp hp1 hp2
      simp only [pathPairs, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact absurd hbS hp2
      · exact he₀_uniq p hp' hp1 hp2
    · refine ⟨(a, b), List.mem_cons_self, ⟨hu, hbS⟩, ?_⟩
      intro p hp hp1 _
      simp only [pathPairs, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · rfl
      · exfalso
        have hp1_mem : p.1 ∈ b :: t := (mem_of_mem_pathPairs hp').1
        exact all_not_mem_of_no_enter S rfl hbS hno' p.1 hp1_mem hp1

private lemma walk_crosses_cut {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    ∀ {a b : V} (w : G.Walk a b), a ∈ S → b ∉ S →
      ∃ x y : V, x ∈ S ∧ y ∉ S ∧ G.Adj x y ∧ s(x, y) ∈ w.edges := by
  intro a b w
  induction w with
  | nil => intro ha hb; exact absurd ha hb
  | @cons a b c hab w' ih =>
    intro ha hc
    by_cases hb : b ∈ S
    · obtain ⟨x, y, hx, hy, hxy, hmem⟩ := ih hb hc
      exact ⟨x, y, hx, hy, hxy, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨a, b, ha, hb, hab, List.mem_cons_self⟩

private lemma union_pair_12_13 {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B) ∪ (A ∪ C) = A ∪ B ∪ C := by
  ext x; simp only [Finset.mem_union]; tauto

private lemma union_pair_12_23 {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B) ∪ (B ∪ C) = A ∪ B ∪ C := by
  ext x; simp only [Finset.mem_union]; tauto

private lemma union_pair_13_23 {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ C) ∪ (B ∪ C) = A ∪ B ∪ C := by
  ext x; simp only [Finset.mem_union]; tauto

/- ### Part 5: Lifting Veblen covers from even edge subsets -/

private lemma exists_cover_of_even_edge_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V))
    (hFG : F ⊆ G.edgeFinset) (heven : ∀ x : V, Even (F.filter (x ∈ ·)).card) :
    ∃ C : Multiset (Cycle G),
      (∀ e ∈ F, ∃ c ∈ C, e ∈ c.walk.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ F.card := by
  let H : SimpleGraph V := G.deleteEdges ((G.edgeFinset \ F : Finset (Sym2 V)) : Set (Sym2 V))
  have hHG : H ≤ G := deleteEdges_le _
  have hHE : H.edgeFinset = F := by
    have h1 : H.edgeFinset = G.edgeFinset \ (G.edgeFinset \ F) := by
      convert edgeFinset_deleteEdges (G := G) (G.edgeFinset \ F)
    rw [h1, Finset.sdiff_sdiff_eq_self hFG]
  have hH_even : ∀ x : V, Even (H.degree x) := by
    intro x
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hHE]
    exact heven x
  obtain ⟨CH, hCH_cov, hCH_len⟩ := veblen H.edgeFinset.card H rfl hH_even
  let liftCycle : Cycle H → Cycle G := fun c =>
    ⟨c.base, c.walk.mapLe hHG, (Walk.isCycle_mapLe hHG).mpr c.isCycle⟩
  refine ⟨CH.map liftCycle, ?_, ?_⟩
  · intro e heF
    have heH : e ∈ H.edgeFinset := hHE.symm ▸ heF
    obtain ⟨c, hcCH, hce⟩ := hCH_cov e heH
    refine ⟨liftCycle c, Multiset.mem_map_of_mem liftCycle hcCH, ?_⟩
    show e ∈ (c.walk.mapLe hHG).edges
    rw [Walk.edges_mapLe_eq_edges]
    exact hce
  · have hlen : Arxiv.«2607.06396».totalLength (CH.map liftCycle) =
        Arxiv.«2607.06396».totalLength CH := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro c _
      exact Walk.length_mapLe hHG c.walk
    rw [hlen, ← hHE]
    exact hCH_len

/- ### Part 6: Main proof of `H2` -/

private theorem h2_proof : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.H2 := by
  intro V _ _ G _ hbr hodd_card
  obtain ⟨u, v, huv, hodd_eq⟩ := Finset.card_eq_two.mp hodd_card
  have hodd_iff : ∀ x : V, Odd (G.degree x) ↔ x = u ∨ x = v := by
    intro x
    have := Finset.ext_iff.mp hodd_eq x
    simpa using this
  -- Step 1: u reaches v in G, giving a simple path P from u to v
  have hreachG : G.Reachable u v := reachable_two_odd G huv hodd_eq
  have hrtgG : Relation.ReflTransGen G.Adj u v := by
    have hwalk_rtg : ∀ {a b : V}, G.Walk a b → Relation.ReflTransGen G.Adj a b := by
      intro a b w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | cons hab _ ih => exact Relation.ReflTransGen.head hab ih
    obtain ⟨w⟩ := hreachG
    exact hwalk_rtg w
  obtain ⟨Lp, hLp_walk, hLp_nd⟩ := exists_simplePath_of_reflTransGen hrtgG
  let P : Finset (V × V) := (pathPairs Lp).toFinset
  have hP_adj : ∀ p ∈ P, G.Adj p.1 p.2 := fun p hp =>
    hLp_walk.2.2 p (List.mem_toFinset.mp hp)
  have hP_norev : ∀ p ∈ P, (p.2, p.1) ∉ P := fun p hp hrev =>
    (pathPairs_no_loop_no_rev hLp_nd p (List.mem_toFinset.mp hp)).2 (List.mem_toFinset.mp hrev)
  have hP_bal : ∀ x : V, (outdeg P x : ℤ) - (indeg P x : ℤ) =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) :=
    pathPairs_deg_balance hLp_nd hLp_walk.1 hLp_walk.2.1
  -- Step 2: Residual relation R x y := G.Adj x y ∧ (x, y) ∉ P; show v is R-reachable from u
  let R : V → V → Prop := fun x y => G.Adj x y ∧ (x, y) ∉ P
  have hreachR : Relation.ReflTransGen R u v := by
    by_contra hnotR
    let S : Finset V := Finset.univ.filter fun w => Relation.ReflTransGen R u w
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    have hvS : v ∉ S := fun hv => hnotR (Finset.mem_filter.mp hv).2
    have hS_no_enter : ∀ p ∈ pathPairs Lp, p.2 ∈ S → p.1 ∈ S := by
      intro p hp hp2S
      have hpP : p ∈ P := List.mem_toFinset.mpr hp
      have hRrev : R p.2 p.1 := ⟨(hP_adj p hpP).symm, hP_norev p hpP⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1,
        (Finset.mem_filter.mp hp2S).2.tail hRrev⟩
    obtain ⟨e₀, he₀_mem, ⟨he₀1S, he₀2notS⟩, he₀_uniq⟩ :=
      exists_unique_exit_of_no_enter S hLp_walk.1 hLp_walk.2.1 huS hvS hS_no_enter
    have he₀_adj : G.Adj e₀.1 e₀.2 := hP_adj e₀ (List.mem_toFinset.mpr he₀_mem)
    apply hbr s(e₀.1, e₀.2) he₀_adj
    rw [isBridge_iff_forall_walk_mem_edges]
    intro w
    obtain ⟨x, y, hxS, hyNotS, hxy_adj, hxy_mem⟩ := walk_crosses_cut S w he₀1S he₀2notS
    have hxyP : (x, y) ∈ P := by
      by_contra hnotP
      have hRxy : R x y := ⟨hxy_adj, hnotP⟩
      exact hyNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        (Finset.mem_filter.mp hxS).2.tail hRxy⟩)
    have hxy_eq : (x, y) = e₀ := he₀_uniq (x, y) (List.mem_toFinset.mp hxyP) hxS hyNotS
    obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hxy_eq
    simpa [hx_eq, hy_eq] using hxy_mem
  -- Step 3: Simple directed R-path Q from u to v, and antiparallel cancellation D
  obtain ⟨Lq, hLq_walk, hLq_nd⟩ := exists_simplePath_of_reflTransGen hreachR
  let Q : Finset (V × V) := (pathPairs Lq).toFinset
  have hQ_R : ∀ p ∈ Q, R p.1 p.2 := fun p hp =>
    hLq_walk.2.2 p (List.mem_toFinset.mp hp)
  have hQ_adj : ∀ p ∈ Q, G.Adj p.1 p.2 := fun p hp => (hQ_R p hp).1
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hpP hpQ
    exact (hQ_R p hpQ).2 hpP
  have hQ_norev : ∀ p ∈ Q, (p.2, p.1) ∉ Q := fun p hp hrev =>
    (pathPairs_no_loop_no_rev hLq_nd p (List.mem_toFinset.mp hp)).2 (List.mem_toFinset.mp hrev)
  have hQ_bal : ∀ x : V, (outdeg Q x : ℤ) - (indeg Q x : ℤ) =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) :=
    pathPairs_deg_balance hLq_nd hLq_walk.1 hLq_walk.2.1
  let D : Finset (V × V) :=
    (P.filter fun p => (p.2, p.1) ∉ Q) ∪ (Q.filter fun p => (p.2, p.1) ∉ P)
  obtain ⟨hD_sub, hD_norev, hD_bal_sum⟩ := cancel_antiparallel_balance P Q hPQ_disj hP_norev hQ_norev
  have hD_adj : ∀ p ∈ D, G.Adj p.1 p.2 := fun p hp =>
    (hD_sub p hp).elim (hP_adj p) (hQ_adj p)
  have hD_noloop : ∀ p ∈ D, p.1 ≠ p.2 := fun p hp => (hD_adj p hp).ne
  have hD_bal : ∀ x : V, (outdeg D x : ℤ) - (indeg D x : ℤ) =
      (if x = u then 2 else 0) - (if x = v then 2 else 0) := by
    intro x
    rw [hD_bal_sum x, hP_bal x, hQ_bal x]
    split_ifs <;> omega
  -- Step 4: Extract one simple directed u-v path P₁ inside D
  have hreachD : Relation.ReflTransGen (fun a b => (a, b) ∈ D) u v := by
    by_contra hnotD
    let T : Finset V := Finset.univ.filter fun w => Relation.ReflTransGen (fun a b => (a, b) ∈ D) u w
    have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    have hvT : v ∉ T := fun hv => hnotD (Finset.mem_filter.mp hv).2
    have hT_closed : ∀ p ∈ D, p.1 ∈ T → p.2 ∈ T := by
      intro p hpD hp1T
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, (Finset.mem_filter.mp hp1T).2.tail hpD⟩
    have hle0 := sum_deg_balance_le_zero_of_closed D T hT_closed
    have hsum2 : ∑ x ∈ T, ((outdeg D x : ℤ) - (indeg D x : ℤ)) = 2 := by
      have hterm : ∀ x ∈ T, ((outdeg D x : ℤ) - (indeg D x : ℤ)) = if x = u then 2 else 0 := by
        intro x hxT
        rw [hD_bal x]
        have hxv : x ≠ v := fun h => hvT (h ▸ hxT)
        simp [hxv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T u, if_pos huT]
    linarith
  obtain ⟨L₁, hL₁_walk, hL₁_nd⟩ := exists_simplePath_of_reflTransGen hreachD
  let P₁ : Finset (V × V) := (pathPairs L₁).toFinset
  have hP₁_sub_D : P₁ ⊆ D := fun p hp => hL₁_walk.2.2 p (List.mem_toFinset.mp hp)
  have hP₁_noloop : ∀ p ∈ P₁, p.1 ≠ p.2 := fun p hp => hD_noloop p (hP₁_sub_D hp)
  have hP₁_norev : ∀ p ∈ P₁, (p.2, p.1) ∉ P₁ := fun p hp hrev =>
    (pathPairs_no_loop_no_rev hL₁_nd p (List.mem_toFinset.mp hp)).2 (List.mem_toFinset.mp hrev)
  have hP₁_bal : ∀ x : V, (outdeg P₁ x : ℤ) - (indeg P₁ x : ℤ) =
      (if x = u then 1 else 0) - (if x = v then 1 else 0) :=
    pathPairs_deg_balance hL₁_nd hL₁_walk.1 hL₁_walk.2.1
  -- Step 5: Partition G.edgeFinset into E₁, E₂, E₃
  let ED : Finset (Sym2 V) := undir D
  let E₁ : Finset (Sym2 V) := undir P₁
  let E₂ : Finset (Sym2 V) := ED \ E₁
  let E₃ : Finset (Sym2 V) := G.edgeFinset \ ED
  have hED_sub : ED ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨p, hpD, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (hD_adj p hpD)
  have hE₁_sub_ED : E₁ ⊆ ED := Finset.image_subset_image hP₁_sub_D
  have hE₁_sub_G : E₁ ⊆ G.edgeFinset := hE₁_sub_ED.trans hED_sub
  have hE₂_sub_G : E₂ ⊆ G.edgeFinset := (Finset.sdiff_subset).trans hED_sub
  have hE₃_sub_G : E₃ ⊆ G.edgeFinset := Finset.sdiff_subset
  have hED_even : ∀ x : V, Even (ED.filter (x ∈ ·)).card := by
    intro x
    rw [undir_deg_eq hD_noloop hD_norev x]
    have hbal := hD_bal x
    have hpar : Even ((outdeg D x : ℤ) + (indeg D x : ℤ)) := by
      have hev : Even ((outdeg D x : ℤ) - (indeg D x : ℤ)) := by
        rw [hbal]
        split_ifs
        · exact ⟨0, by ring⟩
        · exact ⟨1, by ring⟩
        · exact ⟨-1, by ring⟩
        · exact ⟨0, by ring⟩
      obtain ⟨k, hk⟩ := hev
      exact ⟨k + (indeg D x : ℤ), by linarith⟩
    exact_mod_cast hpar
  have hE₁_odd_iff : ∀ x : V, Odd (E₁.filter (x ∈ ·)).card ↔ x = u ∨ x = v := by
    intro x
    rw [undir_deg_eq hP₁_noloop hP₁_norev x]
    have hbal := hP₁_bal x
    by_cases hxu : x = u
    · subst hxu
      have h1 : (outdeg P₁ x : ℤ) - (indeg P₁ x : ℤ) = 1 := by simp [huv] at hbal; exact hbal
      have : outdeg P₁ x + indeg P₁ x = 2 * indeg P₁ x + 1 := by omega
      exact ⟨fun _ => Or.inl rfl, fun _ => ⟨indeg P₁ x, this⟩⟩
    · by_cases hxv : x = v
      · subst hxv
        have h1 : (outdeg P₁ x : ℤ) - (indeg P₁ x : ℤ) = -1 := by simp [hxu] at hbal; exact hbal
        have : outdeg P₁ x + indeg P₁ x = 2 * outdeg P₁ x + 1 := by omega
        exact ⟨fun _ => Or.inr rfl, fun _ => ⟨outdeg P₁ x, this⟩⟩
      · have h0 : (outdeg P₁ x : ℤ) - (indeg P₁ x : ℤ) = 0 := by simp [hxu, hxv] at hbal; exact hbal
        have hev : Even (outdeg P₁ x + indeg P₁ x) := ⟨indeg P₁ x, by omega⟩
        exact ⟨fun h => absurd h (Nat.not_odd_iff_even.mpr hev), fun h => False.elim (h.elim hxu hxv)⟩
  -- Step 6: Prove all three unions F₁₂ = E₁ ∪ E₂, F₁₃ = E₁ ∪ E₃, F₂₃ = E₂ ∪ E₃ are even subgraphs
  have hF₁₂_eq : E₁ ∪ E₂ = ED := Finset.union_sdiff_of_subset hE₁_sub_ED
  have hF₁₂_even : ∀ x : V, Even ((E₁ ∪ E₂).filter (x ∈ ·)).card := by
    rw [hF₁₂_eq]; exact hED_even
  have hF₁₃_even : ∀ x : V, Even ((E₁ ∪ E₃).filter (x ∈ ·)).card := by
    intro x
    have hdisj13 : Disjoint E₁ E₃ :=
      Finset.disjoint_sdiff.mono_left hE₁_sub_ED
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj13.mono (Finset.filter_subset _ E₁) (Finset.filter_subset _ E₃))]
    have hE₃_card : (E₃.filter (x ∈ ·)).card + (ED.filter (x ∈ ·)).card = G.degree x := by
      have hsplit : E₃ ∪ ED = G.edgeFinset := Finset.sdiff_union_of_subset hED_sub
      have hdisj3D : Disjoint E₃ ED := Finset.sdiff_disjoint
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, ← hsplit,
        Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj3D.mono (Finset.filter_subset _ E₃) (Finset.filter_subset _ ED))]
    have hpar_E₃ : Odd (E₃.filter (x ∈ ·)).card ↔ Odd (G.degree x) := by
      obtain ⟨k, hk⟩ := hED_even x
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a + k, by omega⟩
      · rintro ⟨a, ha⟩; exact ⟨a - k, by omega⟩
    rw [Nat.even_add]
    by_cases hx : x = u ∨ x = v
    · have h1 : ¬ Even (E₁.filter (x ∈ ·)).card :=
        Nat.not_even_iff_odd.mpr ((hE₁_odd_iff x).mpr hx)
      have h3 : ¬ Even (E₃.filter (x ∈ ·)).card :=
        Nat.not_even_iff_odd.mpr (hpar_E₃.mpr ((hodd_iff x).mpr hx))
      tauto
    · have h1 : Even (E₁.filter (x ∈ ·)).card :=
        Nat.not_odd_iff_even.mp (fun h => hx ((hE₁_odd_iff x).mp h))
      have h3 : Even (E₃.filter (x ∈ ·)).card :=
        Nat.not_odd_iff_even.mp (fun h => hx ((hodd_iff x).mp (hpar_E₃.mp h)))
      tauto
  have hF₂₃_even : ∀ x : V, Even ((E₂ ∪ E₃).filter (x ∈ ·)).card := by
    intro x
    have hdisj123 : Disjoint E₁ (E₂ ∪ E₃) := by
      rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff.mono_left hE₁_sub_ED⟩
    have hunion123 : E₁ ∪ (E₂ ∪ E₃) = G.edgeFinset := by
      rw [← Finset.union_assoc, hF₁₂_eq, Finset.union_sdiff_of_subset hED_sub]
    have hcard : (E₁.filter (x ∈ ·)).card + ((E₂ ∪ E₃).filter (x ∈ ·)).card = G.degree x := by
      symm
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, ← hunion123,
        Finset.filter_union (x ∈ ·) E₁ (E₂ ∪ E₃), Finset.card_union_of_disjoint
          (hdisj123.mono (Finset.filter_subset _ E₁) (Finset.filter_subset _ (E₂ ∪ E₃)))]
    by_cases hx : x = u ∨ x = v
    · obtain ⟨a, ha⟩ := (hE₁_odd_iff x).mpr hx
      obtain ⟨b, hb⟩ := (hodd_iff x).mpr hx
      exact ⟨b - a, by omega⟩
    · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp (fun h => hx ((hE₁_odd_iff x).mp h))
      obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp (fun h => hx ((hodd_iff x).mp h))
      exact ⟨b - a, by omega⟩
  -- Step 7: Cardinality partition and combining the two smallest even subgraphs
  have hdisj12 : Disjoint E₁ E₂ := Finset.disjoint_sdiff
  have hdisj13 : Disjoint E₁ E₃ := Finset.disjoint_sdiff.mono_left hE₁_sub_ED
  have hdisj23 : Disjoint E₂ E₃ := Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
  have hsum_card : E₁.card + E₂.card + E₃.card = G.edgeFinset.card := by
    have h1 : E₁.card + E₂.card = ED.card := by
      rw [← Finset.card_union_of_disjoint hdisj12, hF₁₂_eq]
    have h2 : ED.card + E₃.card = G.edgeFinset.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hED_sub]
    omega
  have hcombine : ∀ (FA FB : Finset (Sym2 V)),
      FA ⊆ G.edgeFinset → FB ⊆ G.edgeFinset →
      FA ∪ FB = G.edgeFinset →
      (∀ x : V, Even (FA.filter (x ∈ ·)).card) →
      (∀ x : V, Even (FB.filter (x ∈ ·)).card) →
      3 * (FA.card + FB.card) ≤ 4 * G.edgeFinset.card →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
    intro FA FB hFA hFB hAB hFA_ev hFB_ev hlen_bound
    obtain ⟨CA, hCA_cov, hCA_len⟩ := exists_cover_of_even_edge_subset G FA hFA hFA_ev
    obtain ⟨CB, hCB_cov, hCB_len⟩ := exists_cover_of_even_edge_subset G FB hFB hFB_ev
    refine ⟨CA + CB, ?_, ?_⟩
    · intro e he
      rw [← hAB, Finset.mem_union] at he
      rcases he with heA | heB
      · obtain ⟨c, hc, hce⟩ := hCA_cov e heA
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
      · obtain ⟨c, hc, hce⟩ := hCB_cov e heB
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
    · rw [Arxiv.«2607.06396».totalLength_add]
      have hnat : 5 * (Arxiv.«2607.06396».totalLength CA + Arxiv.«2607.06396».totalLength CB) ≤
          7 * G.edgeFinset.card := by omega
      have hrat : ((5 : ℕ) : ℚ) *
          ((Arxiv.«2607.06396».totalLength CA + Arxiv.«2607.06396».totalLength CB : ℕ) : ℚ) ≤
          ((7 : ℕ) : ℚ) * (G.edgeFinset.card : ℚ) := by exact_mod_cast hnat
      push_cast at hrat ⊢
      linarith
  have h12_sub : E₁ ∪ E₂ ⊆ G.edgeFinset := Finset.union_subset hE₁_sub_G hE₂_sub_G
  have h13_sub : E₁ ∪ E₃ ⊆ G.edgeFinset := Finset.union_subset hE₁_sub_G hE₃_sub_G
  have h23_sub : E₂ ∪ E₃ ⊆ G.edgeFinset := Finset.union_subset hE₂_sub_G hE₃_sub_G
  have h12_card : (E₁ ∪ E₂).card = E₁.card + E₂.card := Finset.card_union_of_disjoint hdisj12
  have h13_card : (E₁ ∪ E₃).card = E₁.card + E₃.card := Finset.card_union_of_disjoint hdisj13
  have h23_card : (E₂ ∪ E₃).card = E₂.card + E₃.card := Finset.card_union_of_disjoint hdisj23
  have hall_union : E₁ ∪ E₂ ∪ E₃ = G.edgeFinset := by
    rw [hF₁₂_eq, Finset.union_sdiff_of_subset hED_sub]
  by_cases h1 : E₁.card ≤ E₂.card ∧ E₁.card ≤ E₃.card
  · refine hcombine (E₁ ∪ E₂) (E₁ ∪ E₃) h12_sub h13_sub
      ((union_pair_12_13 E₁ E₂ E₃).trans hall_union) hF₁₂_even hF₁₃_even ?_
    rw [h12_card, h13_card]; omega
  · by_cases h2 : E₂.card ≤ E₁.card ∧ E₂.card ≤ E₃.card
    · refine hcombine (E₁ ∪ E₂) (E₂ ∪ E₃) h12_sub h23_sub
        ((union_pair_12_23 E₁ E₂ E₃).trans hall_union) hF₁₂_even hF₂₃_even ?_
      rw [h12_card, h23_card]; omega
    · refine hcombine (E₁ ∪ E₃) (E₂ ∪ E₃) h13_sub h23_sub
        ((union_pair_13_23 E₁ E₂ E₃).trans hall_union) hF₁₃_even hF₂₃_even ?_
      rw [h13_card, h23_card]; omega

end OMA.Proof_Arxiv_2607_06396_H2

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.H2 :=
  OMA.Proof_Arxiv_2607_06396_H2.h2_proof

import FormalConjectures.WrittenOnTheWallII.GraphConjecture199

/-!
# WOWII 199: saturation by large degree sums

An edge xy with degree sum at least n−1 is safe for traceability. In a
maximal counterexample its insertion must therefore create an oversized
induced tree, and the tree has to use that edge. This gives a structural
alternative to reducing by the independence number.
-/

-- Credit: @erubboli
namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2
open SimpleGraph Finset
open scoped Classical

section Lists
variable {V : Type} {G : SimpleGraph V}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/32b7255c769d32f30f13f6ea52ac5ffb45a47057/reductions/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.lean#L19-L27 (via LTS Wiki)
private theorem chain_join {L R : List V} {x y : V}
    (hL : L.IsChain G.Adj) (hR : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y) (hxy : G.Adj x y) :
    (L ++ R).IsChain G.Adj := by
  apply hL.append hR
  intro a ha b hb
  have he : x = a := by simpa [hx] using ha
  have he' : y = b := by simpa [hy] using hb
  exact he ▸ he' ▸ hxy

lemma rev {L : List V} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

lemma bad_link {R : V → V → Prop} (L : List V) (h : ¬ L.IsChain R) :
    ∃ (P Q : List V) (x y : V), L = P ++ Q ∧ P.getLast? = some x ∧ Q.head? = some y ∧ ¬ R x y := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      by_cases e : R a b
      · obtain ⟨P,Q,x,y,eq,last,first,bad⟩ := ih (fun hc => h (.cons_cons e hc))
        have pn : P ≠ [] := by intro hh; simp [hh] at last
        exact ⟨a::P,Q,x,y, by rw [eq, List.cons_append],
          by rw [List.getLast?_cons_of_ne_nil pn]; exact last, first,bad⟩
      · exact ⟨[a],b::t,a,b,rfl,rfl,rfl,e⟩

lemma chain_of_no_link (L : List V) (R : V → V → Prop)
    (ok : ∀ (P Q : List V) (x y : V), L = P ++ Q → P.getLast? = some x →
      Q.head? = some y → R x y) : L.IsChain R := by
  by_contra h
  obtain ⟨P,Q,x,y,e,hx,hy,bad⟩ := bad_link L h
  exact bad (ok P Q x y e hx hy)

/-- Along a leg, an A mark cannot immediately precede a B mark.
The final vertex has no A mark, so the B marks after the head and all
A marks can be charged injectively to gaps. -/
lemma marks (A B : V → Bool) (a : V) (L : List V)
    (last : ∀ z ∈ (a::L).getLast?, A z ≠ true)
    (sep : (a::L).IsChain (fun x y => ¬ (A x = true ∧ B y = true))) :
    (a::L).countP A + L.countP B ≤ L.length := by
  induction L generalizing a with
  | nil => simp [last a (by simp)]
  | cons b t ih =>
    obtain ⟨no,tail⟩ := List.isChain_cons_cons.mp sep
    have bound := ih b (by simpa using last) tail
    rw [List.countP_cons, List.countP_cons (p := B), List.length_cons]
    split_ifs with ha hb
    · exact (no ⟨ha,hb⟩).elim
    all_goals omega

lemma from_chain [DecidableEq V] {L : List V} (ch : L.IsChain G.Adj)
    (nd : L.Nodup) (full : ∀ z : V, z ∈ L) (v : V) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have ne : L ≠ [] := fun h => by simpa [h] using full v
  let p := Walk.ofSupport L ne ch
  have eq : p.support = L := Walk.support_ofSupport ne ch
  have path : p.IsPath := Walk.IsPath.mk' (by rwa [eq])
  exact ⟨_,_,p,path.isHamiltonian_of_mem fun z => by rw [eq]; exact full z⟩

/-- Orient both disjoint paths outwards, starting at x and y. If y can
jump to a prefix end and x to the next vertex, reversing that prefix
joins the two paths. -/
lemma leg_bound [DecidableEq V] [DecidableRel G.Adj] (x y : V) (L Q : List V)
    (ch : (x::L).IsChain G.Adj) (cq : (y::Q).IsChain G.Adj)
    (nd : ((x::L) ++ (y::Q)).Nodup) (cover : ∀ z, z ∈ (x::L) ++ (y::Q))
    (bad : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    (x::L).countP (fun u => decide (G.Adj y u)) +
      (x::L).countP (fun u => decide (G.Adj x u)) ≤ L.length := by
  let A := fun u => decide (G.Adj y u)
  let B := fun u => decide (G.Adj x u)
  have impossible (M : List V) (hm : M.IsChain G.Adj) (pm : M.Perm ((x::L) ++ (y::Q))) : False :=
    bad (from_chain hm (pm.symm.nodup nd) (fun z => pm.mem_iff.mpr (cover z)) x)
  have last : ∀ z ∈ (x::L).getLast?, A z ≠ true := by
    intro z hz h
    have edge : G.Adj y z := of_decide_eq_true h
    exact impossible _ (chain_join ch cq hz rfl edge.symm) (List.Perm.refl _)
  have sep : (x::L).IsChain (fun a b => ¬ (A a = true ∧ B b = true)) := by
    apply chain_of_no_link
    rintro P T a b eq ha hb ⟨edge1,edge2⟩
    have ne : P ≠ [] := by intro hh; simp [hh] at ha
    have head : P.head? = some x := by
      rw [← List.head?_append_of_ne_nil P (l₂ := T) ne, ← eq]; rfl
    obtain ⟨cp,ct,_⟩ := List.isChain_append.mp (eq ▸ ch : (P ++ T).IsChain G.Adj)
    have joined := chain_join (rev cp) ct (by rw [List.getLast?_reverse]; exact head) hb
      (show G.Adj x b from of_decide_eq_true edge2)
    have hstart : (P.reverse ++ T).head? = some a := by
      rw [List.head?_append_of_ne_nil P.reverse (by simpa using ne), List.head?_reverse, ha]
    have route := chain_join (rev cq) joined (by simp) hstart
      (show G.Adj y a from of_decide_eq_true edge1)
    apply impossible _ route
    rw [eq]
    exact ((List.reverse_perm _).append ((List.reverse_perm P).append_right T)).trans
      List.perm_append_comm
  have count := marks A B x L last sep
  rw [List.countP_cons (p := fun u => decide (G.Adj x u))]
  simpa [A,B] using count

end Lists

section Closure
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma count_degree [DecidableRel G.Adj] (x : V) (L : List V) (nd : L.Nodup)
    (all : ∀ v, v ∈ L) : L.countP (fun u => decide (G.Adj x u)) = G.degree x := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _),
    List.toFinset_filter, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  congr 1
  ext v
  simp [all v]

lemma obstruction [DecidableRel G.Adj] (x y : V) (L R : List V)
    (ch : L.IsChain G.Adj) (cr : R.IsChain G.Adj)
    (last : L.getLast? = some x) (first : R.head? = some y)
    (nd : (L ++ R).Nodup) (cover : ∀ z, z ∈ L ++ R)
    (bad : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    G.degree x + G.degree y + 2 ≤ Fintype.card V := by
  have aux : ∀ (P Q : List V), P.IsChain G.Adj → Q.IsChain G.Adj →
      P.head? = some x → Q.head? = some y → (P ++ Q).Nodup → (∀ z, z ∈ P ++ Q) →
      G.degree x + G.degree y + 2 ≤ Fintype.card V := by
    rintro (_ | ⟨x',P⟩) (_ | ⟨y',Q⟩) hp hq hx hy hnd hc <;> simp only [List.head?_nil,
      List.head?_cons, Option.some.injEq, reduceCtorEq] at hx hy
    subst x'; subst y'
    have l := leg_bound x y P Q hp hq hnd hc bad
    have perm : ((y::Q) ++ (x::P)).Perm ((x::P) ++ (y::Q)) := List.perm_append_comm
    have r := leg_bound y x Q P hq hp (perm.symm.nodup hnd)
      (fun z => perm.mem_iff.mpr (hc z)) bad
    have eq : ((x::P) ++ (y::Q)).toFinset = Finset.univ := by ext z; simp only [List.mem_toFinset, hc z, mem_univ]
    have len := congrArg Finset.card eq
    rw [List.toFinset_card_of_nodup hnd, List.length_append, List.length_cons,
      List.length_cons, Finset.card_univ] at len
    rw [← count_degree G x _ hnd hc, ← count_degree G y _ hnd hc,
      List.countP_append, List.countP_append]
    omega
  have perm := (List.reverse_perm L).append_right R
  exact aux _ _ (rev ch) cr (by rwa [List.head?_reverse]) first (perm.symm.nodup nd)
    (fun z => perm.mem_iff.mpr (cover z))

lemma insert_safe [DecidableRel G.Adj] (x y : V)
    (large : Fintype.card V ≤ G.degree x + G.degree y + 1)
    (augmented : ∃ a b : V, ∃ p : (G ⊔ edge x y).Walk a b, p.IsHamiltonian) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨a,b,p,hp⟩ := augmented
  have nd := hp.isPath.support_nodup
  have full := hp.mem_support
  by_contra bad
  have miss : ¬ p.support.IsChain G.Adj := fun h => bad (from_chain h nd full x)
  obtain ⟨L,R,u,v,eq,lu,rv,absent⟩ := bad_link _ miss
  have aug := p.isChain_adj_support
  rw [eq] at aug nd full
  obtain ⟨cl,cr,bridge⟩ := List.isChain_append.mp aug
  have ne := ((sup_adj _ _ _ _).mp (bridge u lu v rv)).resolve_left absent
  have pair := ((edge_adj _ _ _ _).mp ne).1
  have um : u ∈ L := List.mem_of_mem_getLast? lu
  have vm : v ∈ R := List.mem_of_mem_head? rv
  have dis := (List.nodup_append'.mp nd).2.2
  have restore (M : List V) (hM : M.IsChain (G ⊔ edge x y).Adj) (skip : u ∉ M ∨ v ∉ M) :
      M.IsChain G.Adj := by
    apply chain_of_no_link
    intro P Q s t e hs ht
    have ha := (List.isChain_append.mp (e ▸ hM : (P ++ Q).IsChain (G ⊔ edge x y).Adj)).2.2 s hs t ht
    have sm : s ∈ M := e.symm ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hs)
    have tm : t ∈ M := e.symm ▸ List.mem_append_right _ (List.mem_of_mem_head? ht)
    rcases (sup_adj _ _ _ _).mp ha with h|h
    · exact h
    have := ((edge_adj _ _ _ _).mp h).1
    aesop
  have cap := obstruction G u v L R (restore L cl (.inr fun h => dis h vm))
    (restore R cr (.inl fun h => dis um h)) lu rv nd full bad
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

end Closure

/-- Graphs already closed for the degree-sum operation. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected → G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity →
    (∀ x y, x ≠ y → ¬ G.Adj x y → G.degree x + G.degree y + 1 < Fintype.card V) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- In the other regime every high missing edge must be critical for the
induced-tree condition. In particular the witnessing vertex set avoids
the entire common neighborhood of the two endpoints. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected → G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity →
    (∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧ Fintype.card V ≤ G.degree x + G.degree y + 1) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y + 1 →
      ∃ S : Finset V, x ∈ S ∧ y ∈ S ∧ (∀ z ∈ S, z ∉ G.commonNeighbors x y) ∧
        (G ⊔ edge x y).vertexConnectivity + 3 ≤ S.card ∧
        ((G ⊔ edge x y).induce (S : Set V)).IsTree) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

section Saturation
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

lemma conn_mono (G H : SimpleGraph V) (h : G ≤ H) : G.vertexConnectivity ≤ H.vertexConnectivity := by
  let cuts (K : SimpleGraph V) := {n | ∃ S : Finset V, S.card = n ∧
    (¬ (K.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}
  have ne : (cuts H).Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact ⟨_, univ.erase v, rfl, .inr (by rw [card_erase_of_mem (mem_univ v), card_univ])⟩
  unfold vertexConnectivity
  rw [if_neg (not_le.mpr Fintype.one_lt_card), if_neg (not_le.mpr Fintype.one_lt_card)]
  change sInf (cuts G) ≤ sInf (cuts H)
  apply Nat.sInf_le
  obtain ⟨S,hs,hc⟩ := Nat.sInf_mem ne
  refine ⟨S,hs,hc.imp_left ?_⟩
  intro fail ok
  exact fail (ok.mono (fun _ _ adj => h adj))

lemma tree_triangle {W : Type} (H : SimpleGraph W) (tree : H.IsTree) (a b c : W)
    (ab : H.Adj a b) (ac : H.Adj a c) (bc : H.Adj b c) : False := by
  apply tree.isAcyclic.cliqueFree (le_refl 3) {a,b,c}
  refine ⟨?_, by simp [ab.ne,ac.ne,bc.ne]⟩
  intro x hx y hy ne
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | assumption | exact ab.symm | exact ac.symm | exact bc.symm

lemma obstruction_tree (G : SimpleGraph V) (x y : V) (ne : x ≠ y)
    (small : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (fail : ¬ (G ⊔ edge x y).largestInducedTreeSize - 2 ≤ (G ⊔ edge x y).vertexConnectivity) :
    ∃ S : Finset V, x ∈ S ∧ y ∈ S ∧ (∀ z ∈ S, z ∉ G.commonNeighbors x y) ∧
      (G ⊔ edge x y).vertexConnectivity + 3 ≤ S.card ∧
      ((G ⊔ edge x y).induce (S : Set V)).IsTree := by
  let H := G ⊔ edge x y
  have growth : ∃ S : Finset V, H.vertexConnectivity + 3 ≤ S.card ∧
      (H.induce (S : Set V)).IsTree := by
    by_contra! bad
    have bound : H.largestInducedTreeSize ≤ H.vertexConnectivity + 2 := by
      apply csSup_le'
      rintro n ⟨S,rfl,tree⟩
      by_contra! hi
      exact bad S (by omega) tree
    change ¬ H.largestInducedTreeSize - 2 ≤ H.vertexConnectivity at fail
    omega
  obtain ⟨S,big,tree⟩ := growth
  have le : G ≤ H := le_sup_left
  have both : x ∈ S ∧ y ∈ S := by
    by_contra misses
    have eq : H.induce (S : Set V) = G.induce (S : Set V) := by
      ext a b
      simp only [induce_adj, H, sup_adj, edge_adj]
      refine or_iff_left ?_
      rintro ⟨(⟨h,k⟩ | ⟨h,k⟩), -⟩
      · exact misses ⟨h ▸ a.prop,k ▸ b.prop⟩
      · exact misses ⟨k ▸ b.prop,h ▸ a.prop⟩
    rw [eq] at tree
    have low := card_le_largestInducedTreeSize tree
    have high := conn_mono G H le
    omega
  refine ⟨S,both.1,both.2,?_,big,tree⟩
  intro z hz hcommon
  obtain ⟨xz,yz⟩ := G.mem_commonNeighbors.mp hcommon
  have xy : H.Adj x y := (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))
  exact tree_triangle _ tree ⟨x,both.1⟩ ⟨y,both.2⟩ ⟨z,hz⟩ xy (le xz) (le yz)

lemma saturate (closed : H1) (critical : H2) (G : SimpleGraph V) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_contra nontrace
  let bad := {H : SimpleGraph V | G ≤ H ∧ H.largestInducedTreeSize - 2 ≤ H.vertexConnectivity ∧
    ¬ ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian}
  obtain ⟨H, ⟨le,small,absent⟩, maximal⟩ := (Set.toFinite bad).exists_maximal ⟨G, le_rfl, ht, nontrace⟩
  apply absent
  by_cases done : ∀ x y, x ≠ y → ¬ H.Adj x y → H.degree x + H.degree y + 1 < Fintype.card V
  · exact closed H (hc.mono le) small done
  push Not at done
  apply critical H (hc.mono le) small done
  intro x y ne miss high
  apply obstruction_tree H x y ne small
  intro ok
  have big : H ⊔ edge x y ∈ bad :=
    ⟨le.trans le_sup_left, ok, fun path => absent (insert_safe H x y high path)⟩
  apply miss
  apply maximal big le_sup_left
  exact (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))

end Saturation

-- The final finite-universe transfer follows R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/32b7255c769d32f30f13f6ea52ac5ffb45a47057/reductions/WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.lean#L1155-L1251 (via LTS Wiki)
section

open SimpleGraph Finset

variable {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {K : SimpleGraph W}

private theorem tree_iso_le (e : G ≃g K) :
    largestInducedTreeSize K ≤ largestInducedTreeSize G := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro n ⟨t,rfl,ht⟩
  let s := t.map e.symm.toEquiv.toEmbedding
  have hbij : Set.BijOn e (s : Set V) (t : Set W) := by
    refine ⟨?_,e.injective.injOn,?_⟩
    · intro x hx
      rcases mem_map.mp hx with ⟨y,hy,rfl⟩
      simpa using hy
    · intro y hy
      refine ⟨e.symm y, ?_, by simp⟩
      exact mem_map.mpr ⟨y,hy,rfl⟩
  have hs := (Iso.induce e hbij).isTree_iff.mpr ht
  have hb := card_le_largestInducedTreeSize hs
  unfold largestInducedTreeSize at hb
  simpa [s] using hb

private theorem transfer_cut {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {P : SimpleGraph A} {Q : SimpleGraph B} (f : P ≃g Q) (n : ℕ)
    (hn : ∃ S : Finset A, S.card = n ∧
      (¬ (P.induce ((S : Set A)ᶜ)).Connected ∨ S.card = Fintype.card A - 1)) :
    ∃ T : Finset B, T.card = n ∧
      (¬ (Q.induce ((T : Set B)ᶜ)).Connected ∨ T.card = Fintype.card B - 1) := by
  obtain ⟨S,hS,hCut⟩ := hn
  let T := S.map f.toEquiv.toEmbedding
  have hT : T.card = S.card := card_map _
  refine ⟨T, hT.trans hS, ?_⟩
  rcases hCut with hdis | hconv
  · apply Or.inl
    have hbij : Set.BijOn f ((S : Set A)ᶜ) ((T : Set B)ᶜ) := by
      refine ⟨?_, f.injective.injOn, ?_⟩
      · intro x hx hfx
        obtain ⟨y,hy,hyx⟩ := mem_map.mp hfx
        exact hx (f.injective hyx ▸ hy)
      · intro y hy
        refine ⟨f.symm y, ?_, by simp⟩
        intro h
        apply hy
        exact mem_map.mpr ⟨f.symm y, h, by simp⟩
    exact fun ht => hdis ((Iso.induce f hbij).connected_iff.mpr ht)
  · exact Or.inr (hT.trans (hconv.trans (by rw [Fintype.card_congr f.toEquiv])))

private theorem vertexConnectivity_iso [Fintype W] [DecidableEq V] [DecidableEq W] (e : G ≃g K) :
    vertexConnectivity G = vertexConnectivity K := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  unfold vertexConnectivity
  rw [hcard]
  split_ifs
  · rfl
  · congr 1
    ext n
    constructor
    · intro hn
      have h : ∃ S : Finset V, S.card = n ∧
          (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1) := by
        simpa only [hcard, Set.mem_ofPred_eq] using hn
      exact transfer_cut e n h
    · intro hn
      simpa only [hcard, Set.mem_ofPred_eq] using transfer_cut e.symm n (by simpa only [Set.mem_ofPred_eq] using hn)

/-- Universe-zero instances of the two remaining steps suffice for all finite vertex types. -/
theorem conjecture199_reduction_small (h1 : H1) (h2 : H2)
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let e := Fintype.equivFin V
  let K : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let i : G ≃g K := SimpleGraph.Iso.map e G
  let _ : Nontrivial (Fin (Fintype.card V)) :=
    Fin.nontrivial_iff_two_le.mpr Fintype.one_lt_card
  have hc' := i.connected_iff.mp hc
  have ht' : largestInducedTreeSize K - 2 ≤ vertexConnectivity K := by
    rw [← vertexConnectivity_iso i]
    exact (Nat.sub_le_sub_right (tree_iso_le i) 2).trans ht
  obtain ⟨x,y,p,hp⟩ := saturate h1 h2 K hc' ht'
  exact ⟨_,_,p.map i.symm.toHom,hp.map i.symm.toHom i.symm.bijective⟩

end

theorem main : H1 → H2 → type_of% @WrittenOnTheWallII.GraphConjecture199.conjecture199 := by
  intro h1 h2 V _ _ _ G hc ht
  exact conjecture199_reduction_small h1 h2 G hc ht

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2

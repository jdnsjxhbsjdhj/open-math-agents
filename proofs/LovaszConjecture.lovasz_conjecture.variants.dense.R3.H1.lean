import OMAReductions.R_LovaszConjecture_lovasz_conjecture_variants_dense_R3

/-!
Two rotations on the same path. Cut at the s-th neighbour of the initial
vertex. If the last vertex has t neighbours at or after the cut, the two
rotations act independently. Otherwise take its early neighbours and the
late neighbours of the initial vertex, and use the two crossing chords.
-/

namespace PairedRotations
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {l : List V} {a b : V}

def Ends (G : SimpleGraph V) (l : List V) (x y : V) : Prop :=
  ∃ p : List V, p.Perm l ∧ p.IsChain G.Adj ∧ p.head? = some x ∧ p.getLast? = some y

lemma join {L M : List V} (h : L.IsChain G.Adj) (k : M.IsChain G.Adj)
    (hl : L.getLast? = some a) (hm : M.head? = some b) (e : G.Adj a b) :
    (L ++ M).IsChain G.Adj :=
  h.append k (by simp [hl, hm, e])

lemma rev {L : List V} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

/-- Cut before positions i and j. Reverse the outer blocks for separate
rotations, or move the middle block to the front for crossing chords. Both
paths end with the reversed last block. -/
lemma rotate (h : l.IsChain G.Adj) (ha : l.head? = some a)
    (hb : l.getLast? = some b) {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < l.length) :
    let f := fun t => l.getD t a
    (G.Adj a (f i) → G.Adj b (f (j-1)) → Ends G l (f (i-1)) (f j)) ∧
    (G.Adj b (f (i-1)) → G.Adj a (f (j-1)) → Ends G l (f i) (f j)) := by
  have lh : (l.take i).head? = some a := by grind [List.head?_take]
  have le : (l.take i).getLast? = some (l.getD (i-1) a) := by grind [List.getLast?_take]
  have mh : ((l.drop i).take (j-i)).head? = some (l.getD i a) := by
    simp (disch := omega) [List.head?_take, Nat.sub_ne_zero_of_lt hij]
  have me : ((l.drop i).take (j-i)).getLast? = some (l.getD (j-1) a) := by grind
  have key : ∀ X : List V, X.Perm (l.take i ++ (l.drop i).take (j-i)) → X.IsChain G.Adj →
      ∀ x z, X.head? = some x → X.getLast? = some z → G.Adj z b → Ends G l x (l.getD j a) :=
    fun X p c x z hx hz e => ⟨_, (p.append (List.reverse_perm _)).trans
      (by rw [← List.take_add, Nat.add_sub_of_le hij.le, List.take_append_drop]),
      join c (rev (h.drop j)) hz (by grind) e, by simp [hx], by simp [hj]⟩
  exact ⟨fun ea eb => key _ ((List.reverse_perm _).append_right _)
      (join (rev (h.take i)) ((h.drop i).take _) (by simp [lh]) mh ea) _ _
      (by simp [le]) (by simp [me]) eb.symm,
    fun eb ea => key _ List.perm_append_comm (join ((h.drop i).take _) (h.take i) me lh ea.symm)
      _ _ (by simp [mh]) (by simp [le]) eb.symm⟩

/-- The s-th position of `A` splits the line: either `t` positions of `B`
come at or after it, or `s` positions of `B` come strictly before the
remaining `t` positions of `A`. -/
lemma separate {A B : Finset ℕ} {s t d : ℕ} (hs : 0 < s) (ht : 0 < t) (e : s + t = d + 1)
    (ha : d ≤ #A) (hb : d ≤ #B) :
    ∃ I J : Finset ℕ, #I = s ∧ #J = t ∧
      ((I ⊆ A ∧ J ⊆ B ∧ ∀ i ∈ I, ∀ j ∈ J, i ≤ j) ∨
       (I ⊆ B ∧ J ⊆ A ∧ ∀ i ∈ I, ∀ j ∈ J, i < j)) := by
  have hex : ∃ k, s ≤ #{i ∈ A | i ≤ k} :=
    ⟨A.sup id, by rw [filter_true_of_mem fun i hi => show i ≤ A.sup id from le_sup (f := id) hi]; omega⟩
  let k := Nat.find hex
  have enough : s ≤ #{i ∈ A | i ≤ k} := Nat.find_spec hex
  have small : #{i ∈ A | i < k} < s := by
    by_cases hz : k = 0
    · simpa [hz] using hs
    have := Nat.find_min hex (show k - 1 < k by omega)
    rw [show {i ∈ A | i < k} = {i ∈ A | i ≤ k - 1} by apply filter_congr; intro i _; omega]
    omega
  have := card_filter_add_card_filter_not (s := A) fun i => i < k
  have := card_filter_add_card_filter_not (s := B) fun i => i < k
  by_cases h : t ≤ #{i ∈ B | ¬ i < k}
  · obtain ⟨I, hI, eI⟩ := exists_subset_card_eq enough
    obtain ⟨J, hJ, eJ⟩ := exists_subset_card_eq h
    exact ⟨I, J, eI, eJ, .inl ⟨hI.trans (filter_subset _ _), hJ.trans (filter_subset _ _),
      fun i hi j hj => (mem_filter.1 (hI hi)).2.trans (not_lt.1 (mem_filter.1 (hJ hj)).2)⟩⟩
  · obtain ⟨I, hI, eI⟩ := exists_subset_card_eq (show s ≤ #{i ∈ B | i < k} by omega)
    obtain ⟨J, hJ, eJ⟩ := exists_subset_card_eq (show t ≤ #{i ∈ A | ¬ i < k} by omega)
    exact ⟨I, J, eI, eJ, .inr ⟨hI.trans (filter_subset _ _), hJ.trans (filter_subset _ _),
      fun i hi j hj => (mem_filter.1 (hI hi)).2.trans_le (not_lt.1 (mem_filter.1 (hJ hj)).2)⟩⟩

def positions (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) (a x : V) :=
  {i ∈ range l.length | G.Adj x (l.getD i a)}

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma inject (nd : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (e : l.getD i a = l.getD j a) : i = j := by
  grind [nd.getElem_inj_iff]

/-- Index sets with the required order give vertex sets of the same sizes. -/
lemma liftSets (a : V) (nd : l.Nodup) (I J : Finset ℕ) (u : ℕ → ℕ)
    (hu : ∀ i ∈ I, ∀ k ∈ I, u i < l.length ∧ (u i = u k → i = k))
    (hw : ∀ j ∈ J, j + 1 < l.length)
    (he : ∀ i ∈ I, ∀ j ∈ J, u i < j + 1 ∧ Ends G l (l.getD (u i) a) (l.getD (j + 1) a)) :
    ∃ A B : Finset V, #A = #I ∧ #B = #J ∧ Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, Ends G l x y :=
  ⟨I.image fun i => l.getD (u i) a, J.image fun j => l.getD (j + 1) a,
    card_image_iff.2 fun i hi k hk e => (hu i hi k hk).2 (inject nd (hu i hi i hi).1 (hu k hk k hk).1 e),
    card_image_iff.2 fun i hi k hk e => Nat.add_right_cancel (inject nd (hw i hi) (hw k hk) e),
    disjoint_iff_ne.2 <| forall_mem_image.2 fun i hi => forall_mem_image.2 fun j hj e =>
      (he i hi j hj).1.ne (inject nd (hu i hi i hi).1 (hw j hj) e),
    forall_mem_image.2 fun i hi => forall_mem_image.2 fun j hj => (he i hi j hj).2⟩

/-- Neighbours of the ends sit strictly inside the path. -/
lemma interior {x : V} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (ea : ¬ G.Adj x a) (eb : ¬ G.Adj x b) :
    ∀ i ∈ positions G l a x, (0 < i ∧ i + 1 < l.length) ∧ G.Adj x (l.getD i a) := by
  intro i hi
  simp only [positions, mem_filter, mem_range] at hi
  grind [List.head?_eq_getElem?]

lemma many (a x : V) (h : ∀ v, G.Adj x v → v ∈ l) :
    G.minDegree ≤ #(positions G l a x) :=
  (G.minDegree_le_degree x).trans <| (card_le_card fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (h v (by simpa using hv))
    exact mem_image.2 ⟨i, by simpa [positions, hi] using hv, by simp [hi]⟩).trans
      (card_image_le (f := (l.getD · a)))

end PairedRotations

open PairedRotations in
theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R3.H1 := by
  intro V _ _ G _ l a b nd h ha hb e na nb s t hs ht eq
  have hA := interior ha hb G.irrefl e
  have hB := interior ha hb (e ·.symm) G.irrefl
  obtain ⟨I, J, rfl, rfl, ⟨u, w, d⟩ | ⟨u, w, d⟩⟩ := separate hs ht eq (many a a na) (many a b nb)
  · apply liftSets a nd I J (· - 1)
    · intro i hi k hk
      have := hA i (u hi)
      have := hA k (u hk)
      omega
    · exact fun j hj => (hB j (w hj)).1.2
    · intro i hi j hj
      have := d i hi j hj
      obtain ⟨⟨pos, -⟩, ea⟩ := hA i (u hi)
      obtain ⟨⟨-, lt⟩, eb⟩ := hB j (w hj)
      exact ⟨by omega, (rotate h ha hb pos (by omega) lt).1 ea eb⟩
  · apply liftSets a nd I J (· + 1)
    · intro i hi k hk
      have := hB i (u hi)
      omega
    · exact fun j hj => (hA j (w hj)).1.2
    · intro i hi j hj
      have := d i hi j hj
      obtain ⟨-, eb⟩ := hB i (u hi)
      obtain ⟨⟨-, lt⟩, ea⟩ := hA j (w hj)
      exact ⟨by omega, (rotate h ha hb i.succ_pos (by omega) lt).2 eb ea⟩

import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1

-- Credit: @lfzax
/-
# The six-label obstruction via the 22-vertex Ramsey census

H1 is a census upper bound. H2 asks for 191 pairwise nonisomorphic examples
and the finite five-set check on each. Neither assertion assumes the other.
Rows may repeat. No labelled graph list is embedded in the statements.

Remove B and add the six available labels as independent vertices. In the
absence of an independent seven-set, take T and the four neighbourhoods
of vertices of B as the five rows. An independent six-set disjoint from
two rows extends either by two vertices of B or by
one vertex of B while avoiding T.

References: B. D. McKay and Zhang Ke Min, The value of the Ramsey number
R(3,8), J. Graph Theory 16 (1992), 99–105, p. 103(a).
Census data: https://users.cecs.anu.edu.au/~bdm/data/ramsey.html
The previous desk note by @para1lel suggested separating the census bound
from the finite certificates.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ A : Fin 191 → SimpleGraph (Fin 16 ⊕ Fin 6),
    (∀ i, (A i).CliqueFree 3 ∧ (A i)ᶜ.CliqueFree 7) →
    (∀ i j, i ≠ j → ¬ Nonempty (A i ≃g A j)) →
    ∀ G : SimpleGraph (Fin 16 ⊕ Fin 6), G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
      ∃ i, Nonempty (A i ≃g G)

def H2 : Prop :=
  ∃ A : Fin 191 → SimpleGraph (Fin 16 ⊕ Fin 6),
    (∀ i, (A i).CliqueFree 3 ∧ (A i)ᶜ.CliqueFree 7) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (A i ≃g A j)) ∧
    ∀ k, ∀ R : Fin 5 → Finset (Fin 16 ⊕ Fin 6), (∀ i, (A k)ᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, (A k)ᶜ.IsNClique 6 s ∧ Disjoint s (R i) ∧ Disjoint s (R j)

section

-- Pull the five rows back and push the independent six-set forward.
private theorem transfer {V : Type} [Fintype V] {A G : SimpleGraph V} (e : A ≃g G)
    (good : ∀ R : Fin 5 → Finset V, (∀ i, Aᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, Aᶜ.IsNClique 6 s ∧ Disjoint s (R i) ∧ Disjoint s (R j)) :
    ∀ R : Fin 5 → Finset V, (∀ i, Gᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, Gᶜ.IsNClique 6 s ∧ Disjoint s (R i) ∧ Disjoint s (R j) := by
  intro R hR
  let f : V ↪ V := e.toEquiv.toEmbedding
  have adj {x y : V} : G.Adj (f x) (f y) ↔ A.Adj x y := e.map_adj_iff
  let P : Fin 5 → Finset V := fun i => univ.filter fun x => f x ∈ R i
  have memP (i : Fin 5) (x : V) : x ∈ P i ↔ f x ∈ R i := by simp [P]
  have hP (i : Fin 5) : Aᶜ.IsClique (P i) := by
    intro x hx y hy hxy
    have h := hR i ((memP i x).mp hx) ((memP i y).mp hy)
      (fun eq => hxy (f.injective eq))
    exact ⟨hxy, fun a => h.2 (adj.mpr a)⟩
  obtain ⟨i, j, hij, s, hs, hi, hj⟩ := good P hP
  have avoid (k : Fin 5) (hk : Disjoint s (P k)) : Disjoint (s.map f) (R k) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.disjoint_left.mp hk ha ((memP k a).mpr h)
  refine ⟨i, j, hij, s.map f, ⟨?_, (Finset.card_map f).trans hs.card_eq⟩,
    avoid i hi, avoid j hj⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  have h := hs.isClique ha hb (fun eq => hxy (congrArg f eq))
  exact ⟨hxy, fun g => h.2 (adj.mp g)⟩

private theorem chooseAvoid16 (B : Finset (Fin 20)) (hB : B.card = 4) (d : Fin 7) :
    ∃ (e : Fin 16 ↪ Fin 20) (f : Fin 6 ↪ Fin 7), (∀ i, e i ∉ B) ∧ (∀ j, f j ≠ d) := by
  have h : (Bᶜ).card = 16 := by simp [Finset.card_compl, hB]
  exact ⟨((Bᶜ).orderEmbOfFin h).toEmbedding, d.succAboveEmb,
    fun i => Finset.mem_compl.mp ((Bᶜ).orderEmbOfFin_mem h i), Fin.succAbove_ne d⟩

private theorem deficit16 (F : SimpleGraph (Fin 20)) (C : Fin 20 → Finset (Fin 7))
    (d : Fin 7) (B : Finset (Fin 20)) (hd : ∀ i, d ∉ C i)
    (e : Fin 16 ↪ Fin 20) (f : Fin 6 ↪ Fin 7)
    (he : ∀ i, e i ∉ B) (hf : ∀ j, f j ≠ d)
    (s : Finset (Fin 16 ⊕ Fin 6)) (hs : s.card = 7)
    (hleft : ∀ i j : Fin 16, Sum.inl i ∈ s → Sum.inl j ∈ s → i ≠ j →
      ¬ F.Adj (e i) (e j))
    (hcross : ∀ (i : Fin 16) (j : Fin 6), Sum.inl i ∈ s → Sum.inr j ∈ s →
      f j ∉ C (e i)) :
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧ Disjoint J B ∧
      (J.biUnion C).card < J.card := by
  refine ⟨s.toLeft.map e, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact (F.compl_adj _ _).mpr ⟨hxy, hleft i j (Finset.mem_toLeft.mp hi)
      (Finset.mem_toLeft.mp hj) (fun h => hxy (congrArg e h))⟩
  · apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact he i
  · let U := (s.toLeft.map e).biUnion C
    have hdis : Disjoint U (s.toRight.map f) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      exact hcross i j (Finset.mem_toLeft.mp hi) (Finset.mem_toRight.mp hj) hax
    have hmiss : d ∉ U ∪ s.toRight.map f := by
      intro h
      rcases Finset.mem_union.mp h with hu | hr
      · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hu
        exact hd x hx
      · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hr
        exact hf j hj
    have hcap := (insert d (U ∪ s.toRight.map f)).card_le_univ
    rw [Finset.card_insert_of_notMem hmiss, Finset.card_union_of_disjoint hdis,
      Finset.card_map, Fintype.card_fin] at hcap
    have hsum : s.toLeft.card + s.toRight.card = 7 :=
      Finset.card_toLeft_add_card_toRight.trans hs
    change U.card < (s.toLeft.map e).card
    rw [Finset.card_map]
    omega

-- Insert the one or two vertices corresponding to the missed neighbourhoods.
private theorem augment (F : SimpleGraph (Fin 20)) (C : Fin 20 → Finset (Fin 7))
    (d : Fin 7) (B T P X : Finset (Fin 20)) (L : Finset (Fin 7))
    (hd : ∀ i, d ∉ C i) (hdL : d ∉ L) (hBT : Disjoint B T)
    (hB : Fᶜ.IsClique B) (hP : Fᶜ.IsClique P) (hPB : Disjoint P B)
    (hPL : ∀ i ∈ P, Disjoint (C i) L) (hs : P.card + L.card = 6)
    (hXB : X ⊆ B) (hXP : ∀ b ∈ X, ∀ i ∈ P, ¬ F.Adj b i)
    (hXL : ∀ b ∈ X, Disjoint (C b) L)
    (hX : X.card = 2 ∨ (X.card = 1 ∧ Disjoint P T)) :
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧ (J.biUnion C).card < J.card ∧
      (Disjoint J B ∨ Disjoint J T ∨ (J.biUnion C).card + 1 < J.card) := by
  refine ⟨X ∪ P, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hB (hXB hx) (hXB hy) hxy
    · exact (F.compl_adj _ _).mpr ⟨hxy, hXP x hx y hy⟩
    · exact (F.compl_adj _ _).mpr ⟨hxy, fun h => hXP y hy x hx h.symm⟩
    · exact hP hx hy hxy
  · let U := (X ∪ P).biUnion C
    have hUL : Disjoint U L := by
      apply Finset.disjoint_left.mpr
      intro a ha
      obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.disjoint_left.mp (hXL i hi) hai
      · exact Finset.disjoint_left.mp (hPL i hi) hai
    have hmiss : d ∉ U ∪ L := by
      intro h
      rcases Finset.mem_union.mp h with hu | hl
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
        exact hd i hi
      · exact hdL hl
    have hcap := (insert d (U ∪ L)).card_le_univ
    rw [card_insert_of_notMem hmiss, card_union_of_disjoint hUL, Fintype.card_fin] at hcap
    have hsize := card_union_of_disjoint (Finset.disjoint_of_subset_left hXB hPB.symm)
    have hle : ((X ∪ P).biUnion C).card ≤ P.card := by
      change U.card ≤ P.card
      omega
    rcases hX with h2 | ⟨h1, hPT⟩
    · exact ⟨by omega, Or.inr (Or.inr (by omega))⟩
    · exact ⟨by omega, Or.inr (Or.inl (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left hXB hBT, hPT⟩))⟩


-- The extra index none denotes the row T.
private theorem selectRows (B T P : Finset (Fin 20)) (Q : Fin 20 → Prop)
    (a b : Option ↥B) (hne : a ≠ b)
    (ha : Option.elim a (Disjoint P T) (fun i => Q i.val))
    (hb : Option.elim b (Disjoint P T) (fun i => Q i.val)) :
    ∃ X : Finset (Fin 20), X ⊆ B ∧ (∀ x ∈ X, Q x) ∧
      (X.card = 2 ∨ (X.card = 1 ∧ Disjoint P T)) := by
  rcases a with _ | i <;> rcases b with _ | j
  · exact (hne rfl).elim
  · exact ⟨{j.val}, singleton_subset_iff.mpr j.property, by simpa using (show Q j.val from hb),
      Or.inr ⟨card_singleton _, ha⟩⟩
  · exact ⟨{i.val}, singleton_subset_iff.mpr i.property, by simpa using (show Q i.val from ha),
      Or.inr ⟨card_singleton _, hb⟩⟩
  · have hij : i.val ≠ j.val := fun h => hne (congrArg some (Subtype.ext h))
    refine ⟨{i.val, j.val}, ?_, ?_, Or.inl (by simp [hij])⟩
    · exact insert_subset i.property (singleton_subset_iff.mpr j.property)
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact ha
      · rw [mem_singleton.mp h]
        exact hb


end

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1.H2 := by
  intro cover census F C d B T hF hcard _ _ hB hT hBT hd hdis
  obtain ⟨e, f, he, hf⟩ := chooseAvoid16 B hcard d
  let G : SimpleGraph (Fin 16 ⊕ Fin 6) := {
    Adj := fun
      | .inl i, .inl j => F.Adj (e i) (e j)
      | .inl i, .inr b => f b ∈ C (e i)
      | .inr a, .inl j => f a ∈ C (e j)
      | .inr _, .inr _ => False
    symm := ⟨fun
      | .inl _, .inl _ => F.adj_symm
      | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => id⟩
    loopless := ⟨fun
      | .inl i => F.loopless.irrefl (e i)
      | .inr _ => id⟩ }
  have htri : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hS
    rcases x with i | a <;> rcases y with j | b <;> rcases z with k | c
    · exact hF {e i, e j, e k} (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
    · exact Finset.disjoint_left.mp (hdis (e i) (e j) xy) (show f c ∈ C (e i) from xz) yz
    · exact Finset.disjoint_left.mp (hdis (e i) (e k) xz) (show f b ∈ C (e i) from xy) yz
    · exact yz
    · exact Finset.disjoint_left.mp (hdis (e j) (e k) yz) (show f a ∈ C (e j) from xy) xz
    · exact xz
    · exact xy
    · exact xy
  have splitSet (s : Finset (Fin 16 ⊕ Fin 6)) (hs : Gᶜ.IsClique s) :
      (∀ i j : Fin 16, Sum.inl i ∈ s → Sum.inl j ∈ s → i ≠ j → ¬ F.Adj (e i) (e j)) ∧
      (∀ (i : Fin 16) (j : Fin 6), Sum.inl i ∈ s → Sum.inr j ∈ s → f j ∉ C (e i)) := by
    constructor
    · intro i j hi hj hij
      exact (hs hi hj (fun h => hij (Sum.inl.inj h))).2
    · intro i j hi hj hij
      exact (hs hi hj (by simp)).2 hij
  -- An independent seven-set already gives a witness off B.
  by_cases h7 : ∃ s, Gᶜ.IsNClique 7 s
  · obtain ⟨s, hs⟩ := h7
    obtain ⟨left, cross⟩ := splitSet s hs.isClique
    obtain ⟨J, hJ, hJB, hlt⟩ := deficit16 F C d B hd e f he hf s hs.card_eq left cross
    exact ⟨J, hJ, hlt, Or.inl hJB⟩
  have hfree : Gᶜ.CliqueFree 7 := fun s hs => h7 ⟨s, hs⟩
  -- The census and the finite checks enter only in this branch.
  obtain ⟨A, valid, distinct, good⟩ := census
  obtain ⟨k, ⟨iso⟩⟩ := cover A valid distinct G htri hfree
  have five := transfer iso (good k)
  let bRow (b : Fin 20) : Finset (Fin 16 ⊕ Fin 6) :=
    univ.filter (fun x => Sum.elim (fun i => F.Adj b (e i)) (fun j => f j ∈ C b) x)
  let tRow : Finset (Fin 16 ⊕ Fin 6) :=
    univ.filter (fun x => Sum.elim (fun i => e i ∈ T) (fun _ => False) x)
  have bInd (b : Fin 20) : Gᶜ.IsClique (bRow b) := by
    intro x hx y hy hxy
    refine ⟨hxy, ?_⟩
    intro edge
    simp only [Finset.mem_coe, bRow, mem_filter, mem_univ, true_and] at hx hy
    rcases x with i | a <;> rcases y with j | c
    · exact hF {b, e i, e j} (is3Clique_triple_iff.mpr ⟨hx, hy, edge⟩)
    · exact Finset.disjoint_left.mp (hdis b (e i) hx) (show f c ∈ C b from hy) edge
    · exact Finset.disjoint_left.mp (hdis b (e j) hy) (show f a ∈ C b from hx) edge
    · exact edge
  have tInd : Gᶜ.IsClique tRow := by
    intro x hx y hy hxy
    refine ⟨hxy, ?_⟩
    simp only [Finset.mem_coe, tRow, mem_filter, mem_univ, true_and] at hx hy
    rcases x with i | a
    · rcases y with j | c
      · exact (hT (show e i ∈ T from hx) (show e j ∈ T from hy)
          (fun he => hxy (congrArg Sum.inl (e.injective he)))).2
      · exact False.elim hy
    · exact False.elim hx
  let r (a : Option ↥B) := a.elim tRow (fun i => bRow i.val)
  let idx : Fin 5 ≃ Option ↥B := Fintype.equivOfCardEq (by simp [hcard])
  have hind (a : Option ↥B) : Gᶜ.IsClique (r a) := by
    cases a with
    | none => exact tInd
    | some b => exact bInd b.val
  obtain ⟨i, j, hij, s, hs, hi, hj⟩ := five (r ∘ idx) (fun k => hind (idx k))
  obtain ⟨left, cross⟩ := splitSet s hs.isClique
  let P := s.toLeft.map e
  let L := s.toRight.map f
  let Q (b : Fin 20) := (∀ x ∈ P, ¬ F.Adj b x) ∧ Disjoint (C b) L
  have miss (a : Option ↥B) (ha : Disjoint s (r a)) :
      Option.elim a (Disjoint P T) (fun b => Q b.val) := by
    cases a with
    | none =>
      apply Finset.disjoint_left.mpr
      intro x hx ht
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hx
      exact Finset.disjoint_left.mp ha (mem_toLeft.mp hk) (mem_filter.mpr ⟨mem_univ _, ht⟩)
    | some b =>
      change Q b.val
      constructor
      · intro x hx hed
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hx
        exact Finset.disjoint_left.mp ha (mem_toLeft.mp hk) (mem_filter.mpr ⟨mem_univ _, hed⟩)
      · apply Finset.disjoint_left.mpr
        intro x hx hl
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hl
        exact Finset.disjoint_left.mp ha (mem_toRight.mp hk) (mem_filter.mpr ⟨mem_univ _, hx⟩)
  obtain ⟨X, hXB, hQ, hX⟩ := selectRows B T P Q (idx i) (idx j)
    (idx.injective.ne hij) (miss _ hi) (miss _ hj)
  refine augment F C d B T P X L hd ?_ hBT hB ?_ ?_ ?_ ?_ hXB
    (fun b hb => (hQ b hb).1) (fun b hb => (hQ b hb).2) hX
  · intro h
    obtain ⟨k, _, hk⟩ := mem_map.mp h
    exact hf k hk
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact (F.compl_adj _ _).mpr ⟨hxy, left u v (mem_toLeft.mp hu) (mem_toLeft.mp hv)
      (fun h => hxy (congrArg e h))⟩
  · apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact he u
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    apply Finset.disjoint_left.mpr
    intro y hy hl
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hl
    exact cross u v (mem_toLeft.mp hu) (mem_toRight.mp hv) hy
  · unfold P L
    rw [card_map, card_map, card_toLeft_add_card_toRight, hs.card_eq]

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1

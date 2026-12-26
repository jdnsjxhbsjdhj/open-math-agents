import OMAStatements.S_mo_361723
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction R1 for mo-361723 (Ivashchenko contractibility of the suspension of an acyclic clique complex).

This reduction proves the combinatorial Dochtermann-Matsushita / Boulet-Fieux-Jouve theorem
directly: if the clique complex of a finite graph H is simplicially simple-homotopy equivalent
to a point (connected to a single 0-simplex by finite sequences of elementary simplicial
collapses, expansions, and face-poset isomorphisms), then H is IContractible.

The remaining four hypotheses are standard algebraic and combinatorial topology facts:
- H1: Suspension of a path-connected clique complex is simply connected.
- H2: Suspension of a path-connected acyclic clique complex has vanishing positive homology.
- H3: A simply connected acyclic finite clique realization is contractible (Hurewicz + Whitehead).
- H4: A contractible finite clique complex is simplicially simple-contractible (Whitehead Wh(1) = 0).
-/

open CategoryTheory Limits AlgebraicTopology OMA.S_mo_361723

namespace OMA.R_mo_361723_R1

/-- A finite abstract simplicial complex on vertex type V. -/
private structure FinSimpComplex (V : Type) where
  faces : Finset (Finset V)
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  down_closed : ∀ s ∈ faces, ∀ t : Finset V, t.Nonempty → t ⊆ s → t ∈ faces

/-- Elementary simplicial collapse: K' is obtained from K by removing a maximal face sigma
    and a free face tau subset sigma with sigma.card = tau.card + 1. -/
private def IsElemCollapse {V : Type} (K K' : FinSimpComplex V) : Prop :=
  ∃ (σ τ : Finset V),
    σ ∈ K.faces ∧ τ ∈ K.faces ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 ∧
    (∀ ρ ∈ K.faces, ¬ (σ ⊂ ρ)) ∧
    (∀ ρ ∈ K.faces, τ ⊂ ρ → ρ = σ) ∧
    ∀ ρ : Finset V, ρ ∈ K'.faces ↔ ρ ∈ K.faces ∧ ρ ≠ σ ∧ ρ ≠ τ

/-- The clique complex of a finite simple graph. -/
private noncomputable def cliqueComplex {V : Type} [Fintype V] (G : SimpleGraph V) :
    FinSimpComplex V := by
  classical
  exact
    { faces := Finset.univ.filter fun s : Finset V => s.Nonempty ∧ G.IsClique (s : Set V)
      nonempty_of_mem := fun s hs => (Finset.mem_filter.mp hs).2.1
      down_closed := fun s hs t ht hts => by
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ _, ht, hs.2.2.subset (Finset.coe_subset.mpr hts)⟩ }

private lemma mem_cliqueComplex {V : Type} [Fintype V] {G : SimpleGraph V} {s : Finset V} :
    s ∈ (cliqueComplex G).faces ↔ s.Nonempty ∧ G.IsClique (s : Set V) := by
  classical
  simp [cliqueComplex]

/-! Part 1: Basic Ivashchenko move helpers and cones -/

private lemma icontractible_iff_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IContractible G ↔ IContractible H :=
  ⟨IContractible.relabel e, IContractible.relabel e.symm⟩

private lemma icontractible_iff_induce_ne {V : Type} {G : SimpleGraph V} (v : V)
    (hN : IContractible (G.induce (G.neighborSet v))) :
    IContractible G ↔ IContractible (G.induce {w | w ≠ v}) :=
  ⟨IContractible.deleteVertex v hN, IContractible.addVertex v hN⟩

private lemma icontractible_iff_deleteEdge {V : Type} {G : SimpleGraph V} {v w : V}
    (h : G.Adj v w)
    (hN : IContractible (G.induce (G.neighborSet v ∩ G.neighborSet w))) :
    IContractible G ↔ IContractible (G.deleteEdges {s(v, w)}) :=
  ⟨IContractible.deleteEdge h hN, IContractible.addEdge h hN⟩

/-- Any finite cone graph (a graph with a universal apex vertex) is IContractible. -/
private lemma icontractible_of_cone_aux :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      ∀ a : V, (∀ v : V, v ≠ a → G.Adj a v) → IContractible G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard a ha
    classical
    by_cases huniq : ∀ w : V, w = a
    · exact IContractible.point G a huniq
    · push Not at huniq
      obtain ⟨x, hxa⟩ := huniq
      have hax : G.Adj a x := ha x hxa
      have hN : IContractible (G.induce (G.neighborSet x)) := by
        have hcardN : Fintype.card (G.neighborSet x) < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (G.loopless.irrefl x)
        refine ih (Fintype.card (G.neighborSet x)) hcardN
          (G.induce (G.neighborSet x)) rfl ⟨a, hax.symm⟩ ?_
        intro v hv
        have hva : v.1 ≠ a := fun h => hv (Subtype.ext h)
        exact ha v.1 hva
      have hR : IContractible (G.induce {w | w ≠ x}) := by
        have hcardR : Fintype.card {w : V | w ≠ x} < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := x) (by simp)
        refine ih (Fintype.card {w : V | w ≠ x}) hcardR
          (G.induce {w | w ≠ x}) rfl ⟨a, hxa.symm⟩ ?_
        intro v hv
        have hva : v.1 ≠ a := fun h => hv (Subtype.ext h)
        exact ha v.1 hva
      exact IContractible.addVertex x hN hR

private lemma icontractible_of_cone {V : Type} [Fintype V] (G : SimpleGraph V) (a : V)
    (ha : ∀ v : V, v ≠ a → G.Adj a v) : IContractible G :=
  icontractible_of_cone_aux (Fintype.card V) G rfl a ha

/-! Part 2: Comparability graph (barycentric subdivision) and elementary simplicial collapses -/

/-- Comparability graph on a finite set of Finsets. -/
private def compGraph {V : Type} (S : Finset (Finset V)) :
    SimpleGraph {ρ : Finset V // ρ ∈ S} where
  Adj a b := a.1 ⊂ b.1 ∨ b.1 ⊂ a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> exact ssubset_irrefl a.1 h⟩

/-- Horn lemma: the comparability graph of any subposet of proper nonempty faces of sigma
    excluding tau = sigma.erase v that contains all proper faces containing v is IContractible. -/
private lemma icontractible_horn {V : Type} [DecidableEq V] (σ : Finset V) (v : V) (hv : v ∈ σ)
    (hne_tau : (σ.erase v).Nonempty) :
    ∀ k : ℕ, ∀ S : Finset (Finset V),
      (S.filter (fun ρ => v ∉ ρ)).card = k →
      (∀ ρ ∈ S, ρ.Nonempty ∧ ρ ⊂ σ ∧ ρ ≠ σ.erase v) →
      (∀ ρ : Finset V, ρ.Nonempty → ρ ⊂ σ → v ∈ ρ → ρ ∈ S) →
      IContractible (compGraph S) := by
  intro k
  induction k with
  | zero =>
    intro S hk hS_sub hS_sup
    have hv_in_all : ∀ ρ ∈ S, v ∈ ρ := by
      intro ρ hρ
      by_contra hnv
      have hmem : ρ ∈ S.filter (fun ρ => v ∉ ρ) := Finset.mem_filter.mpr ⟨hρ, hnv⟩
      have hpos : 0 < (S.filter (fun ρ => v ∉ ρ)).card := Finset.card_pos.mpr ⟨ρ, hmem⟩
      omega
    have hsing_ssub : ({v} : Finset V) ⊂ σ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr hv, ?_⟩
      intro heq
      obtain ⟨u, hu⟩ := hne_tau
      have hu_mem : u ∈ σ := Finset.mem_of_mem_erase hu
      have huv : u ≠ v := Finset.ne_of_mem_erase hu
      rw [← heq] at hu_mem
      exact huv (Finset.mem_singleton.mp hu_mem)
    have hsing_mem : ({v} : Finset V) ∈ S :=
      hS_sup {v} (Finset.singleton_nonempty v) hsing_ssub (Finset.mem_singleton_self v)
    refine icontractible_of_cone (compGraph S) ⟨{v}, hsing_mem⟩ ?_
    intro ρ hρne
    left
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (hv_in_all ρ.1 ρ.2), ?_⟩
    intro heq
    exact hρne (Subtype.ext heq.symm)
  | succ k ih =>
    intro S hk hS_sub hS_sup
    classical
    have hfilt_ne : (S.filter (fun ρ => v ∉ ρ)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨ρ₀, hρ₀_filt, hρ₀_max⟩ :=
      Finset.exists_max_image (S.filter (fun ρ => v ∉ ρ)) Finset.card hfilt_ne
    have hρ₀_mem : ρ₀ ∈ S := (Finset.mem_filter.mp hρ₀_filt).1
    have hv_not_ρ₀ : v ∉ ρ₀ := (Finset.mem_filter.mp hρ₀_filt).2
    have hρ₀_props := hS_sub ρ₀ hρ₀_mem
    have hρ₀_ssub_tau : ρ₀ ⊂ σ.erase v := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, hρ₀_props.2.2⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxv => hv_not_ρ₀ (hxv ▸ hx), hρ₀_props.2.1.1 hx⟩
    have hins_ssub : insert v ρ₀ ⊂ σ := by
      obtain ⟨u, hu_tau, hu_not_ρ₀⟩ := Finset.exists_of_ssubset hρ₀_ssub_tau
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset hv hρ₀_props.2.1.1, ?_⟩
      intro heq
      have hu_in : u ∈ insert v ρ₀ := heq.symm ▸ Finset.mem_of_mem_erase hu_tau
      rcases Finset.mem_insert.mp hu_in with huv | huρ
      · exact (Finset.ne_of_mem_erase hu_tau) huv
      · exact hu_not_ρ₀ huρ
    have hins_mem : insert v ρ₀ ∈ S :=
      hS_sup (insert v ρ₀) (Finset.insert_nonempty v ρ₀) hins_ssub (Finset.mem_insert_self v ρ₀)
    have hρ₀_ssub_ins : ρ₀ ⊂ insert v ρ₀ := Finset.ssubset_insert hv_not_ρ₀
    have hN : IContractible ((compGraph S).induce ((compGraph S).neighborSet ⟨ρ₀, hρ₀_mem⟩)) := by
      refine icontractible_of_cone _ ⟨⟨insert v ρ₀, hins_mem⟩, Or.inl hρ₀_ssub_ins⟩ ?_
      intro η hηne
      have hη_adj : ρ₀ ⊂ η.1.1 ∨ η.1.1 ⊂ ρ₀ := η.2
      rcases hη_adj with hgt | hlt
      · have hv_in_η : v ∈ η.1.1 := by
          by_contra hvn
          have hη_filt : η.1.1 ∈ S.filter (fun ρ => v ∉ ρ) :=
            Finset.mem_filter.mpr ⟨η.1.2, hvn⟩
          have hle := hρ₀_max η.1.1 hη_filt
          have hltc := Finset.card_lt_card hgt
          omega
        left
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.insert_subset hv_in_η hgt.1, ?_⟩
        intro heq
        exact hηne (Subtype.ext (Subtype.ext heq.symm))
      · right
        exact hlt.trans hρ₀_ssub_ins
    have hR_erase : IContractible (compGraph (S.erase ρ₀)) := by
      refine ih (S.erase ρ₀) ?_ ?_ ?_
      · have hfilt_eq : (S.erase ρ₀).filter (fun ρ => v ∉ ρ) =
            (S.filter (fun ρ => v ∉ ρ)).erase ρ₀ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [hfilt_eq, Finset.card_erase_of_mem hρ₀_filt, hk]
        simp
      · intro ρ hρ
        exact hS_sub ρ (Finset.mem_of_mem_erase hρ)
      · intro ρ hne hsub hvρ
        exact Finset.mem_erase.mpr ⟨fun h => hv_not_ρ₀ (h ▸ hvρ), hS_sup ρ hne hsub hvρ⟩
    have hiso : compGraph (S.erase ρ₀) ≃g (compGraph S).induce {x | x ≠ ⟨ρ₀, hρ₀_mem⟩} :=
      { toFun := fun x => ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
          fun h => (Finset.ne_of_mem_erase x.2) (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    exact IContractible.addVertex ⟨ρ₀, hρ₀_mem⟩ hN ((icontractible_iff_of_iso hiso).mp hR_erase)

private lemma icontractible_compGraph_iff_of_collapse {V : Type} {K K' : FinSimpComplex V}
    (hcol : IsElemCollapse K K') :
    IContractible (compGraph K.faces) ↔ IContractible (compGraph K'.faces) := by
  classical
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hmax, hfree, hK'⟩ := hcol
  have hστ_ne : (⟨σ, hσ⟩ : {s // s ∈ K.faces}) ≠ ⟨τ, hτ⟩ :=
    fun h => (ne_of_lt hτσ) (congrArg Subtype.val h).symm
  -- Step 1: neighborSet of τ in compGraph K.faces is a cone with apex σ
  have hNτ : IContractible ((compGraph K.faces).induce ((compGraph K.faces).neighborSet ⟨τ, hτ⟩)) := by
    refine icontractible_of_cone _ ⟨⟨σ, hσ⟩, Or.inl hτσ⟩ ?_
    intro ρ hρne
    rcases ρ.2 with hgt | hlt
    · exfalso
      exact hρne (Subtype.ext (Subtype.ext (hfree ρ.1.1 ρ.1.2 hgt)))
    · right
      exact hlt.trans hτσ
  rw [icontractible_iff_induce_ne ⟨τ, hτ⟩ hNτ]
  -- Step 2: in G1 := (compGraph K.faces).induce {x | x ≠ τ}, neighborSet of σ is a horn
  let G₁ := (compGraph K.faces).induce {x : {s // s ∈ K.faces} | x ≠ ⟨τ, hτ⟩}
  let σ₁ : {x : {s // s ∈ K.faces} | x ≠ ⟨τ, hτ⟩} := ⟨⟨σ, hσ⟩, hστ_ne⟩
  obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_of_ssubset hτσ
  have hτ_eq : τ = σ.erase v := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxv => hvτ (hxv ▸ hx), hτσ.1 hx⟩
    · rw [Finset.card_erase_of_mem hvσ]
      omega
  have hne_tau : (σ.erase v).Nonempty := hτ_eq ▸ K.nonempty_of_mem τ hτ
  let S : Finset (Finset V) := K.faces.filter (fun ρ => ρ ⊂ σ ∧ ρ ≠ τ)
  have hhorn : IContractible (compGraph S) := by
    refine icontractible_horn σ v hvσ hne_tau (S.filter (fun ρ => v ∉ ρ)).card S rfl ?_ ?_
    · intro ρ hρ
      have h := Finset.mem_filter.mp hρ
      exact ⟨K.nonempty_of_mem ρ h.1, h.2.1, hτ_eq ▸ h.2.2⟩
    · intro ρ hne hsub hvρ
      refine Finset.mem_filter.mpr ⟨K.down_closed σ hσ ρ hne hsub.1, hsub, ?_⟩
      intro h
      exact hvτ (h ▸ hvρ)
  have hisoNσ : compGraph S ≃g G₁.induce (G₁.neighborSet σ₁) :=
    { toFun := fun ρ =>
        let h := Finset.mem_filter.mp ρ.2
        ⟨⟨⟨ρ.1, h.1⟩, fun heq => h.2.2 (congrArg Subtype.val heq)⟩, Or.inr h.2.1⟩
      invFun := fun ρ =>
        ⟨ρ.1.1.1, Finset.mem_filter.mpr ⟨ρ.1.1.2, by
          rcases ρ.2 with hgt | hlt
          · exact False.elim (hmax ρ.1.1.1 ρ.1.1.2 hgt)
          · exact hlt,
          fun heq => ρ.1.2 (Subtype.ext heq)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro _ _; rfl }
  have hNσ : IContractible (G₁.induce (G₁.neighborSet σ₁)) :=
    (icontractible_iff_of_iso hisoNσ).mp hhorn
  rw [icontractible_iff_induce_ne σ₁ hNσ]
  -- Step 3: remaining graph is isomorphic to compGraph K'.faces
  have hisoK' : G₁.induce {x | x ≠ σ₁} ≃g compGraph K'.faces :=
    { toFun := fun x => ⟨x.1.1.1, (hK' x.1.1.1).mpr ⟨x.1.1.2,
        fun h => x.2 (Subtype.ext (Subtype.ext h)),
        fun h => x.1.2 (Subtype.ext h)⟩⟩
      invFun := fun x =>
        let hx := (hK' x.1).mp x.2
        ⟨⟨⟨x.1, hx.1⟩, fun h => hx.2.2 (congrArg Subtype.val h)⟩,
         fun h => hx.2.1 (congrArg (fun y => y.1.1) h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro _ _; simp [compGraph, G₁] }
  exact icontractible_iff_of_iso hisoK'

/-! Part 3: K(H, S, G') lemma and G <-> compGraph (cliqueComplex G).faces -/

/-- Helper embedding a clique of H.induce (N(w1) ∩ N(w2)) into a clique of H containing w1, w2. -/
private def liftPair {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (σ : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) : Finset V :=
  insert w₁ (insert w₂ (σ.map ⟨Subtype.val, Subtype.val_injective⟩))

private lemma liftPair_isClique {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (hadjH : H.Adj w₁ w₂)
    {σ : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)}
    (hσ : (H.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)).IsClique (σ : Set _)) :
    H.IsClique (liftPair σ : Set V) := by
  intro a ha b hb hab
  simp only [liftPair, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
    Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
  rcases ha with ha | ha | ⟨a', ha', rfl⟩
  · subst ha
    rcases hb with hb | hb | ⟨b', hb', rfl⟩
    · exact False.elim (hab hb.symm)
    · subst hb; exact hadjH
    · exact b'.2.1
  · subst ha
    rcases hb with hb | hb | ⟨b', hb', rfl⟩
    · subst hb; exact hadjH.symm
    · exact False.elim (hab hb.symm)
    · exact b'.2.2
  · rcases hb with hb | hb | ⟨b', hb', rfl⟩
    · subst hb; exact a'.2.1.symm
    · subst hb; exact a'.2.2.symm
    · exact hσ ha' hb' (fun h => hab (congrArg Subtype.val h))

private lemma mem_liftPair_iff {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (σ : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂))
    (a : ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) :
    a.1 ∈ liftPair σ ↔ a ∈ σ := by
  simp only [liftPair, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (h1 | h2 | ⟨b, hb, hba⟩)
    · exfalso; have := a.2.1; rw [h1] at this; exact H.loopless.irrefl w₁ this
    · exfalso; have := a.2.2; rw [h2] at this; exact H.loopless.irrefl w₂ this
    · exact Subtype.ext hba ▸ hb
  · intro ha
    exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

private lemma liftPair_subset_iff {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (a b : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) :
    liftPair a ⊆ liftPair b ↔ a ⊆ b := by
  constructor
  · intro h x hx
    have hx' : x.1 ∈ liftPair b := h ((mem_liftPair_iff a x).mpr hx)
    exact (mem_liftPair_iff b x).mp hx'
  · intro h x hx
    simp only [liftPair, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hx ⊢
    rcases hx with hx | hx | ⟨y, hy, rfl⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨y, h hy, rfl⟩)

private lemma liftPair_ssubset_iff {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (a b : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) :
    liftPair a ⊂ liftPair b ↔ a ⊂ b := by
  rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne, liftPair_subset_iff]
  constructor
  · rintro ⟨hsub, hne⟩
    exact ⟨hsub, fun heq => hne (by rw [heq])⟩
  · rintro ⟨hsub, hne⟩
    refine ⟨hsub, fun heq => hne ?_⟩
    exact Finset.Subset.antisymm ((liftPair_subset_iff a b).mp heq.le)
      ((liftPair_subset_iff b a).mp heq.ge)

private lemma liftPair_card_ge_two {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (σ : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) :
    2 ≤ (liftPair σ).card := by
  calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ (liftPair σ).card := Finset.card_le_card (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact Finset.mem_insert_self w₁ _
      · rw [hz]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ _))

/-- Auxiliary graph K(H, S, G') on vertex set S ⊕ Cl(H) (including the empty clique). -/
private def KGraph {V : Type} (H : SimpleGraph V) (S : Finset V) (G' : SimpleGraph V) :
    SimpleGraph ({w : V // w ∈ S} ⊕ {τ : Finset V // H.IsClique (τ : Set V)}) where
  Adj
    | .inl w₁, .inl w₂ => G'.Adj w₁.1 w₂.1
    | .inr τ₁, .inr τ₂ => τ₁.1 ⊂ τ₂.1 ∨ τ₂.1 ⊂ τ₁.1
    | .inl w, .inr τ => w.1 ∈ τ.1
    | .inr τ, .inl w => w.1 ∈ τ.1
  symm := ⟨by
    rintro (w₁ | τ₁) (w₂ | τ₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (w | τ) h
    · exact G'.loopless.irrefl w.1 h
    · rcases h with h | h <;> exact ssubset_irrefl τ.1 h⟩

/-- Base case of KGraph when G' has no edges inside S. -/
private lemma icontractible_KGraph_no_edges {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (G' : SimpleGraph V) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, ¬ G'.Adj w₁ w₂) →
      IContractible (KGraph H S G') := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    classical
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hS
    refine icontractible_of_cone (KGraph H S G') (.inr ⟨∅, by simp⟩) ?_
    rintro (w | τ) hne
    · exfalso
      rw [hS_empty] at w
      exact Finset.notMem_empty w.1 w.2
    · left
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.empty_subset _, ?_⟩
      intro heq
      exact hne (congrArg Sum.inr (Subtype.ext heq.symm))
  | succ k ih =>
    intro S hS hno
    classical
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsing_cl : H.IsClique (({w} : Finset V) : Set V) := by simp
    have hN : IContractible ((KGraph H S G').induce ((KGraph H S G').neighborSet (.inl ⟨w, hw⟩))) := by
      refine icontractible_of_cone _ ⟨.inr ⟨{w}, hsing_cl⟩, Finset.mem_singleton_self w⟩ ?_
      rintro ⟨u | τ, hu⟩ hne
      · exfalso
        exact hno w hw u.1 u.2 hu
      · left
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.singleton_subset_iff.mpr hu, ?_⟩
        intro heq
        exact hne (Subtype.ext (congrArg Sum.inr (Subtype.ext heq.symm)))
    have hR : IContractible (KGraph H (S.erase w) G') := by
      refine ih (S.erase w) ?_ ?_
      · rw [Finset.card_erase_of_mem hw, hS]; simp
      · intro a ha b hb
        exact hno a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hiso : KGraph H (S.erase w) G' ≃g (KGraph H S G').induce {x | x ≠ .inl ⟨w, hw⟩} :=
      { toFun := fun x => match x with
          | .inl u => ⟨.inl ⟨u.1, Finset.mem_of_mem_erase u.2⟩,
              fun h => (Finset.ne_of_mem_erase u.2) (by
                injection h with h'
                exact congrArg Subtype.val h')⟩
          | .inr τ => ⟨.inr τ, fun h => by cases h⟩
        invFun := fun x => match x with
          | ⟨.inl u, hu⟩ => .inl ⟨u.1, Finset.mem_erase.mpr
              ⟨fun h => hu (congrArg Sum.inl (Subtype.ext h)), u.2⟩⟩
          | ⟨.inr τ, _⟩ => .inr τ
        left_inv := by rintro (u | τ) <;> rfl
        right_inv := by rintro ⟨u | τ, h⟩ <;> rfl
        map_rel_iff' := by rintro (u₁ | τ₁) (u₂ | τ₂) <;> rfl }
    exact IContractible.addVertex (.inl ⟨w, hw⟩) hN ((icontractible_iff_of_iso hiso).mp hR)

section
open Classical

/-- Full K(H, S, G') theorem: for every finite graph H, S ⊆ V, and G' ≤ H, KGraph H S G' is IContractible. -/
private lemma icontractible_KGraph_aux :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      Fintype.card V = n →
      ∀ m : ℕ, ∀ (S : Finset V) (G' : SimpleGraph V),
        G' ≤ H →
        (S.offDiag.filter (fun p => G'.Adj p.1 p.2)).card = m →
        IContractible (KGraph H S G') := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro V _ _ H hcard m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro S G' hle hm
      by_cases hno : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ¬ G'.Adj w₁ w₂
      · exact icontractible_KGraph_no_edges H G' S.card S rfl hno
      · push Not at hno
        obtain ⟨w₁, hw₁, w₂, hw₂, hadj⟩ := hno
        have hne12 : w₁ ≠ w₂ := G'.ne_of_adj hadj
        have hadjH : H.Adj w₁ w₂ := hle hadj
        let W₀ := ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)
        let H₀ : SimpleGraph W₀ := H.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)
        let G₀' : SimpleGraph W₀ := G'.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)
        have hle₀ : G₀' ≤ H₀ := fun _ _ h => hle h
        let S₀ : Finset W₀ :=
          Finset.univ.filter (fun u : W₀ => u.1 ∈ S ∧ G'.Adj w₁ u.1 ∧ G'.Adj w₂ u.1)
        have hcard₀ : Fintype.card W₀ < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (fun h => H.loopless.irrefl w₁ h.1)
        have hK₀ : IContractible (KGraph H₀ S₀ G₀') :=
          ih_n (Fintype.card W₀) hcard₀ H₀ rfl
            (S₀.offDiag.filter (fun p => G₀'.Adj p.1 p.2)).card S₀ G₀' hle₀ rfl
        have hisoN : KGraph H₀ S₀ G₀' ≃g
            (KGraph H S G').induce
              ((KGraph H S G').neighborSet (.inl ⟨w₁, hw₁⟩) ∩
               (KGraph H S G').neighborSet (.inl ⟨w₂, hw₂⟩)) :=
          { toFun := fun x => match x with
              | .inl u =>
                have hu := (Finset.mem_filter.mp u.2).2
                ⟨.inl ⟨u.1.1, hu.1⟩, ⟨hu.2.1, hu.2.2⟩⟩
              | .inr σ =>
                ⟨.inr ⟨liftPair σ.1, liftPair_isClique hadjH σ.2⟩,
                  ⟨Finset.mem_insert_self w₁ _,
                   Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ _)⟩⟩
            invFun := fun x => match x with
              | ⟨.inl u, hu⟩ =>
                let u₀ : W₀ := ⟨u.1, ⟨hle hu.1, hle hu.2⟩⟩
                .inl ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u.2, hu.1, hu.2⟩⟩⟩
              | ⟨.inr τ, _⟩ =>
                let σ : Finset W₀ := Finset.univ.filter (fun u : W₀ => u.1 ∈ τ.1)
                have hσ_cl : H₀.IsClique (σ : Set W₀) := by
                  intro a ha b hb hab
                  have ha' : a.1 ∈ τ.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                  have hb' : b.1 ∈ τ.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                  exact τ.2 ha' hb' (fun h => hab (Subtype.ext h))
                .inr ⟨σ, hσ_cl⟩
            left_inv := by
              rintro (u | σ)
              · rfl
              · apply congrArg Sum.inr
                apply Subtype.ext
                ext a
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact mem_liftPair_iff σ.1 a
            right_inv := by
              rintro ⟨u | τ, hu⟩
              · rfl
              · apply Subtype.ext
                apply congrArg Sum.inr
                apply Subtype.ext
                ext x
                simp only [liftPair, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
                constructor
                · rintro (rfl | rfl | ⟨b, hb, rfl⟩)
                  · exact hu.1
                  · exact hu.2
                  · exact hb
                · intro hx
                  by_cases hx1 : x = w₁
                  · exact Or.inl hx1
                  · by_cases hx2 : x = w₂
                    · exact Or.inr (Or.inl hx2)
                    · exact Or.inr (Or.inr ⟨⟨x, ⟨τ.2 hu.1 hx (Ne.symm hx1),
                        τ.2 hu.2 hx (Ne.symm hx2)⟩⟩, hx, rfl⟩)
            map_rel_iff' := by
              rintro (u₁ | σ₁) (u₂ | σ₂)
              · rfl
              · exact mem_liftPair_iff σ₂.1 u₁.1
              · exact mem_liftPair_iff σ₁.1 u₂.1
              · change (liftPair σ₁.1 ⊂ liftPair σ₂.1 ∨ liftPair σ₂.1 ⊂ liftPair σ₁.1) ↔
                  (σ₁.1 ⊂ σ₂.1 ∨ σ₂.1 ⊂ σ₁.1)
                rw [liftPair_ssubset_iff, liftPair_ssubset_iff] }
        have hN : IContractible ((KGraph H S G').induce
            ((KGraph H S G').neighborSet (.inl ⟨w₁, hw₁⟩) ∩
             (KGraph H S G').neighborSet (.inl ⟨w₂, hw₂⟩))) :=
          (icontractible_iff_of_iso hisoN).mp hK₀
        let G'' := G'.deleteEdges {s(w₁, w₂)}
        have hle'' : G'' ≤ H := le_trans (SimpleGraph.deleteEdges_le _) hle
        have hm'' : (S.offDiag.filter (fun p => G''.Adj p.1 p.2)).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(w₁, w₂), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hw₁, hw₂, hne12⟩, hadj⟩, ?_⟩
            simp [G'', SimpleGraph.deleteEdges_adj]
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨hp'.1, SimpleGraph.deleteEdges_le _ hp'.2⟩
        have hK'' : IContractible (KGraph H S G'') :=
          ih_m _ hm'' S G'' hle'' (congrArg Finset.card (by ext p; simp))
        have hisoDel : KGraph H S G'' ≃g
            (KGraph H S G').deleteEdges {s(.inl ⟨w₁, hw₁⟩, .inl ⟨w₂, hw₂⟩)} :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := by
              rintro (u₁ | τ₁) (u₂ | τ₂)
              · simp only [Equiv.refl_apply, SimpleGraph.deleteEdges_adj, KGraph, G'',
                  Set.mem_singleton_iff, Sym2.eq_iff]
                constructor
                · rintro ⟨h, hne⟩
                  refine ⟨h, ?_⟩
                  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact hne (Or.inl ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩)
                  · exact hne (Or.inr ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩)
                · rintro ⟨h, hne⟩
                  refine ⟨h, ?_⟩
                  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact hne (Or.inl ⟨by injection h1 with h1'; exact congrArg Subtype.val h1',
                      by injection h2 with h2'; exact congrArg Subtype.val h2'⟩)
                  · exact hne (Or.inr ⟨by injection h1 with h1'; exact congrArg Subtype.val h1',
                      by injection h2 with h2'; exact congrArg Subtype.val h2'⟩)
              · simp [SimpleGraph.deleteEdges_adj, KGraph]
              · simp [SimpleGraph.deleteEdges_adj, KGraph]
              · simp [SimpleGraph.deleteEdges_adj, KGraph] }
        exact IContractible.addEdge (v := .inl ⟨w₁, hw₁⟩) (w := .inl ⟨w₂, hw₂⟩) hadj hN
          ((icontractible_iff_of_iso hisoDel).mp hK'')

private lemma icontractible_KGraph {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) (G' : SimpleGraph V) (hle : G' ≤ H) :
    IContractible (KGraph H S G') :=
  icontractible_KGraph_aux (Fintype.card V) H rfl
    (S.offDiag.filter (fun p => G'.Adj p.1 p.2)).card S G' hle rfl

/-- Hybrid graph between compGraph (cliqueComplex H).faces (at G' = ⊥) and MidGraph H H. -/
private def MidGraph {V : Type} [Fintype V] (H G' : SimpleGraph V) :
    SimpleGraph {s : Finset V // s ∈ (cliqueComplex H).faces} where
  Adj s t := (s.1 ⊂ t.1 ∨ t.1 ⊂ s.1) ∨
    (∃ u v : V, s.1 = {u} ∧ t.1 = {v} ∧ G'.Adj u v)
  symm := ⟨by
    intro s t h
    rcases h with (h | h) | ⟨u, v, hs, ht, huv⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨v, u, ht, hs, huv.symm⟩⟩
  loopless := ⟨by
    intro s h
    rcases h with (h | h) | ⟨u, v, hs, ht, huv⟩
    · exact ssubset_irrefl s.1 h
    · exact ssubset_irrefl s.1 h
    · have : u = v := Finset.singleton_injective (hs.symm.trans ht)
      exact G'.loopless.irrefl u (this ▸ huv)⟩

private lemma icontractible_midGraph_iff_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) :
    ∀ m : ℕ, ∀ G' : SimpleGraph V, G' ≤ H →
      ((Finset.univ : Finset V).offDiag.filter (fun p => G'.Adj p.1 p.2)).card = m →
      (IContractible (MidGraph H G') ↔ IContractible (compGraph (cliqueComplex H).faces)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G' hle hm
    by_cases hno : ∀ u v : V, ¬ G'.Adj u v
    · have hiso : MidGraph H G' ≃g compGraph (cliqueComplex H).faces :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by
            intro s t
            simp only [Equiv.refl_apply, compGraph, MidGraph]
            constructor
            · exact Or.inl
            · rintro (h | ⟨u, v, _, _, huv⟩)
              · exact h
              · exact False.elim (hno u v huv) }
      exact icontractible_iff_of_iso hiso
    · push Not at hno
      obtain ⟨w₁, w₂, hadj⟩ := hno
      have hne12 : w₁ ≠ w₂ := G'.ne_of_adj hadj
      have hadjH : H.Adj w₁ w₂ := hle hadj
      have hw₁_mem : ({w₁} : Finset V) ∈ (cliqueComplex H).faces :=
        mem_cliqueComplex.mpr ⟨Finset.singleton_nonempty w₁, by simp⟩
      have hw₂_mem : ({w₂} : Finset V) ∈ (cliqueComplex H).faces :=
        mem_cliqueComplex.mpr ⟨Finset.singleton_nonempty w₂, by simp⟩
      let s₁ : {s : Finset V // s ∈ (cliqueComplex H).faces} := ⟨{w₁}, hw₁_mem⟩
      let s₂ : {s : Finset V // s ∈ (cliqueComplex H).faces} := ⟨{w₂}, hw₂_mem⟩
      have hadjMid : (MidGraph H G').Adj s₁ s₂ := Or.inr ⟨w₁, w₂, rfl, rfl, hadj⟩
      let W₀ := ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)
      let H₀ : SimpleGraph W₀ := H.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)
      let G₀' : SimpleGraph W₀ := G'.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)
      let S₀ : Finset W₀ :=
        Finset.univ.filter (fun u : W₀ => G'.Adj w₁ u.1 ∧ G'.Adj w₂ u.1)
      have hK₀ : IContractible (KGraph H₀ S₀ G₀') :=
        icontractible_KGraph H₀ S₀ G₀' (fun _ _ h => hle h)
      have hisoN : KGraph H₀ S₀ G₀' ≃g
          (MidGraph H G').induce ((MidGraph H G').neighborSet s₁ ∩ (MidGraph H G').neighborSet s₂) :=
        { toFun := fun x => match x with
            | .inl u =>
              have hu := (Finset.mem_filter.mp u.2).2
              ⟨⟨{u.1.1}, mem_cliqueComplex.mpr ⟨Finset.singleton_nonempty _, by simp⟩⟩,
               ⟨Or.inr ⟨w₁, u.1.1, rfl, rfl, hu.1⟩, Or.inr ⟨w₂, u.1.1, rfl, rfl, hu.2⟩⟩⟩
            | .inr σ =>
              have hτ_mem : liftPair σ.1 ∈ (cliqueComplex H).faces :=
                mem_cliqueComplex.mpr ⟨Finset.insert_nonempty _ _, liftPair_isClique hadjH σ.2⟩
              have h1_ssub : ({w₁} : Finset V) ⊂ liftPair σ.1 := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self w₁ _), ?_⟩
                intro heq
                have := liftPair_card_ge_two hne12 σ.1
                rw [← heq, Finset.card_singleton] at this
                omega
              have h2_ssub : ({w₂} : Finset V) ⊂ liftPair σ.1 := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.singleton_subset_iff.mpr
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ _)), ?_⟩
                intro heq
                have := liftPair_card_ge_two hne12 σ.1
                rw [← heq, Finset.card_singleton] at this
                omega
              ⟨⟨liftPair σ.1, hτ_mem⟩, ⟨Or.inl (Or.inl h1_ssub), Or.inl (Or.inl h2_ssub)⟩⟩
          invFun := fun x =>
            if hcard1 : x.1.1.card = 1 then
              let u := (Finset.card_eq_one.mp hcard1).choose
              have hu_eq : x.1.1 = {u} := (Finset.card_eq_one.mp hcard1).choose_spec
              have hu1 : G'.Adj w₁ u := by
                rcases x.2.1 with (h1 | h1) | ⟨a, b, ha, hb, hab⟩
                · exfalso; have := Finset.card_lt_card h1; rw [hu_eq] at this; simp [s₁] at this
                · exfalso; have := Finset.card_lt_card h1; rw [hu_eq] at this; simp [s₁] at this
                · exact (Finset.singleton_injective ha) ▸
                    (Finset.singleton_injective (hu_eq.symm.trans hb)) ▸ hab
              have hu2 : G'.Adj w₂ u := by
                rcases x.2.2 with (h2 | h2) | ⟨a, b, ha, hb, hab⟩
                · exfalso; have := Finset.card_lt_card h2; rw [hu_eq] at this; simp [s₂] at this
                · exfalso; have := Finset.card_lt_card h2; rw [hu_eq] at this; simp [s₂] at this
                · exact (Finset.singleton_injective ha) ▸
                    (Finset.singleton_injective (hu_eq.symm.trans hb)) ▸ hab
              .inl ⟨⟨u, ⟨hle hu1, hle hu2⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu1, hu2⟩⟩⟩
            else
              let σ : Finset W₀ := Finset.univ.filter (fun u : W₀ => u.1 ∈ x.1.1)
              have hσ_cl : H₀.IsClique (σ : Set W₀) := by
                intro a ha b hb hab
                have ha' : a.1 ∈ x.1.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                have hb' : b.1 ∈ x.1.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                exact (mem_cliqueComplex.mp x.1.2).2 ha' hb' (fun h => hab (Subtype.ext h))
              .inr ⟨σ, hσ_cl⟩
          left_inv := by
            rintro (u | σ)
            · simp only [Finset.card_singleton, ↓reduceDIte]
              apply congrArg Sum.inl
              apply Subtype.ext
              apply Subtype.ext
              have h := (Finset.card_eq_one.mp (Finset.card_singleton u.1.1)).choose_spec
              exact (Finset.singleton_injective h).symm
            · have hcard_gt : (liftPair σ.1).card ≠ 1 := by
                have := liftPair_card_ge_two hne12 σ.1; omega
              simp only [hcard_gt, ↓reduceDIte]
              apply congrArg Sum.inr
              apply Subtype.ext
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact mem_liftPair_iff σ.1 a
          right_inv := by
            intro x
            by_cases hcard1 : x.1.1.card = 1
            · simp only [hcard1, ↓reduceDIte]
              apply Subtype.ext
              apply Subtype.ext
              exact ((Finset.card_eq_one.mp hcard1).choose_spec).symm
            · simp only [hcard1, ↓reduceDIte]
              have hw1_in : w₁ ∈ x.1.1 := by
                rcases x.2.1 with (h1 | h1) | ⟨_, _, _, hb, _⟩
                · exact Finset.singleton_subset_iff.mp h1.1
                · exfalso
                  have hlt := Finset.card_lt_card h1
                  have hpos := Finset.card_pos.mpr (mem_cliqueComplex.mp x.1.2).1
                  simp only [s₁, Finset.card_singleton] at hlt
                  omega
                · exfalso; exact hcard1 (by rw [hb, Finset.card_singleton])
              have hw2_in : w₂ ∈ x.1.1 := by
                rcases x.2.2 with (h2 | h2) | ⟨_, _, _, hb, _⟩
                · exact Finset.singleton_subset_iff.mp h2.1
                · exfalso
                  have hlt := Finset.card_lt_card h2
                  have hpos := Finset.card_pos.mpr (mem_cliqueComplex.mp x.1.2).1
                  simp only [s₂, Finset.card_singleton] at hlt
                  omega
                · exfalso; exact hcard1 (by rw [hb, Finset.card_singleton])
              apply Subtype.ext
              apply Subtype.ext
              ext z
              simp only [liftPair, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
              constructor
              · rintro (rfl | rfl | ⟨b, hb, rfl⟩)
                · exact hw1_in
                · exact hw2_in
                · exact hb
              · intro hz
                by_cases hz1 : z = w₁
                · exact Or.inl hz1
                · by_cases hz2 : z = w₂
                  · exact Or.inr (Or.inl hz2)
                  · have hcl := (mem_cliqueComplex.mp x.1.2).2
                    exact Or.inr (Or.inr ⟨⟨z, ⟨hcl hw1_in hz (Ne.symm hz1),
                      hcl hw2_in hz (Ne.symm hz2)⟩⟩, hz, rfl⟩)
          map_rel_iff' := by
            rintro (u₁ | σ₁) (u₂ | σ₂)
            · change ((({u₁.1.1} : Finset V) ⊂ {u₂.1.1} ∨ ({u₂.1.1} : Finset V) ⊂ {u₁.1.1}) ∨
                ∃ a b, ({u₁.1.1} : Finset V) = {a} ∧ ({u₂.1.1} : Finset V) = {b} ∧ G'.Adj a b) ↔
                G'.Adj u₁.1.1 u₂.1.1
              constructor
              · rintro ((h | h) | ⟨a, b, ha, hb, hab⟩)
                · exfalso; have hlt := Finset.card_lt_card h; simp at hlt
                · exfalso; have hlt := Finset.card_lt_card h; simp at hlt
                · rw [Finset.singleton_injective ha, Finset.singleton_injective hb]; exact hab
              · intro h; exact Or.inr ⟨u₁.1.1, u₂.1.1, rfl, rfl, h⟩
            · have hgt := liftPair_card_ge_two hne12 σ₂.1
              change ((({u₁.1.1} : Finset V) ⊂ liftPair σ₂.1 ∨ liftPair σ₂.1 ⊂ {u₁.1.1}) ∨
                ∃ a b, ({u₁.1.1} : Finset V) = {a} ∧ liftPair σ₂.1 = {b} ∧ G'.Adj a b) ↔
                u₁.1 ∈ σ₂.1
              constructor
              · rintro ((h | h) | ⟨_, _, _, hb, _⟩)
                · exact (mem_liftPair_iff σ₂.1 u₁.1).mp (Finset.singleton_subset_iff.mp h.1)
                · exfalso; have hlt := Finset.card_lt_card h; rw [Finset.card_singleton] at hlt; omega
                · exfalso; rw [hb, Finset.card_singleton] at hgt; omega
              · intro hu
                left; left
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.singleton_subset_iff.mpr ((mem_liftPair_iff σ₂.1 u₁.1).mpr hu), ?_⟩
                intro heq; rw [← heq, Finset.card_singleton] at hgt; omega
            · have hgt := liftPair_card_ge_two hne12 σ₁.1
              change ((liftPair σ₁.1 ⊂ {u₂.1.1} ∨ ({u₂.1.1} : Finset V) ⊂ liftPair σ₁.1) ∨
                ∃ a b, liftPair σ₁.1 = {a} ∧ ({u₂.1.1} : Finset V) = {b} ∧ G'.Adj a b) ↔
                u₂.1 ∈ σ₁.1
              constructor
              · rintro ((h | h) | ⟨_, _, ha, _, _⟩)
                · exfalso; have hlt := Finset.card_lt_card h; rw [Finset.card_singleton] at hlt; omega
                · exact (mem_liftPair_iff σ₁.1 u₂.1).mp (Finset.singleton_subset_iff.mp h.1)
                · exfalso; rw [ha, Finset.card_singleton] at hgt; omega
              · intro hu
                left; right
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.singleton_subset_iff.mpr ((mem_liftPair_iff σ₁.1 u₂.1).mpr hu), ?_⟩
                intro heq; rw [← heq, Finset.card_singleton] at hgt; omega
            · have hgt1 := liftPair_card_ge_two hne12 σ₁.1
              change ((liftPair σ₁.1 ⊂ liftPair σ₂.1 ∨ liftPair σ₂.1 ⊂ liftPair σ₁.1) ∨
                ∃ a b, liftPair σ₁.1 = {a} ∧ liftPair σ₂.1 = {b} ∧ G'.Adj a b) ↔
                (σ₁.1 ⊂ σ₂.1 ∨ σ₂.1 ⊂ σ₁.1)
              constructor
              · rintro ((h | h) | ⟨_, _, ha, _, _⟩)
                · exact Or.inl ((liftPair_ssubset_iff σ₁.1 σ₂.1).mp h)
                · exact Or.inr ((liftPair_ssubset_iff σ₂.1 σ₁.1).mp h)
                · exfalso; rw [ha, Finset.card_singleton] at hgt1; omega
              · rintro (h | h)
                · exact Or.inl (Or.inl ((liftPair_ssubset_iff σ₁.1 σ₂.1).mpr h))
                · exact Or.inl (Or.inr ((liftPair_ssubset_iff σ₂.1 σ₁.1).mpr h)) }
      have hN : IContractible ((MidGraph H G').induce
          ((MidGraph H G').neighborSet s₁ ∩ (MidGraph H G').neighborSet s₂)) :=
        (icontractible_iff_of_iso hisoN).mp hK₀
      rw [icontractible_iff_deleteEdge hadjMid hN]
      let G'' := G'.deleteEdges {s(w₁, w₂)}
      have hisoDel : (MidGraph H G').deleteEdges {s(s₁, s₂)} ≃g MidGraph H G'' :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by
            intro a b
            simp only [Equiv.refl_apply, SimpleGraph.deleteEdges_adj, MidGraph, G'',
              Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro ((h | h) | ⟨u, v, ha, hb, huv, hne⟩)
              · refine ⟨Or.inl (Or.inl h), ?_⟩
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                · have := Finset.card_lt_card h; simp [s₁, s₂] at this
              · refine ⟨Or.inl (Or.inr h), ?_⟩
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                · have := Finset.card_lt_card h; simp [s₁, s₂] at this
              · refine ⟨Or.inr ⟨u, v, ha, hb, huv⟩, ?_⟩
                rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact hne (Or.inl ⟨Finset.singleton_injective (ha.symm.trans (congrArg Subtype.val h1)),
                    Finset.singleton_injective (hb.symm.trans (congrArg Subtype.val h2))⟩)
                · exact hne (Or.inr ⟨Finset.singleton_injective (ha.symm.trans (congrArg Subtype.val h1)),
                    Finset.singleton_injective (hb.symm.trans (congrArg Subtype.val h2))⟩)
            · rintro ⟨(h | h) | ⟨u, v, ha, hb, huv⟩, hne⟩
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · refine Or.inr ⟨u, v, ha, hb, huv, ?_⟩
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hne (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
                · exact hne (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩) }
      rw [icontractible_iff_of_iso hisoDel]
      have hm'' : ((Finset.univ : Finset V).offDiag.filter (fun p => G''.Adj p.1 p.2)).card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(w₁, w₂), Finset.mem_filter.mpr
            ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne12⟩, hadj⟩, ?_⟩
          simp [G'', SimpleGraph.deleteEdges_adj]
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hp'.1, SimpleGraph.deleteEdges_le _ hp'.2⟩
      exact ih _ hm'' G'' (le_trans (SimpleGraph.deleteEdges_le _) hle)
        (congrArg Finset.card (by ext p; simp))

/-- Delete all cliques of size >= 2 from MidGraph H H in increasing order of cardinality to reach H. -/
private lemma icontractible_of_midGraph_full_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) :
    ∀ k : ℕ, ∀ F : Finset {s : Finset V // s ∈ (cliqueComplex H).faces},
      (F.filter (fun s => 2 ≤ s.1.card)).card = k →
      (∀ v : V, ∃ s ∈ F, s.1 = {v}) →
      (∀ s ∈ F, 2 ≤ s.1.card → ∀ t : {s : Finset V // s ∈ (cliqueComplex H).faces},
        s.1 ⊂ t.1 → t ∈ F) →
      IContractible ((MidGraph H H).induce (F : Set _)) →
      IContractible H := by
  intro k
  induction k with
  | zero =>
    intro F hk hsing _ hI
    have hall1 : ∀ s ∈ F, s.1.card = 1 := by
      intro s hs
      have hne := (mem_cliqueComplex.mp s.2).1
      have hpos : 1 ≤ s.1.card := Finset.card_pos.mpr hne
      by_contra hne1
      have hge2 : 2 ≤ s.1.card := by omega
      have hmem : s ∈ F.filter (fun s => 2 ≤ s.1.card) := Finset.mem_filter.mpr ⟨hs, hge2⟩
      have := Finset.card_pos.mpr ⟨s, hmem⟩
      omega
    have hiso : (MidGraph H H).induce (F : Set _) ≃g H :=
      { toFun := fun s => (Finset.card_eq_one.mp (hall1 s.1 s.2)).choose
        invFun := fun v => ⟨(hsing v).choose, (hsing v).choose_spec.1⟩
        left_inv := fun s => by
          apply Subtype.ext
          apply Subtype.ext
          have h1 := (Finset.card_eq_one.mp (hall1 s.1 s.2)).choose_spec
          have h2 := (hsing ((Finset.card_eq_one.mp (hall1 s.1 s.2)).choose)).choose_spec.2
          exact h2.trans h1.symm
        right_inv := fun v => by
          have h1 := (Finset.card_eq_one.mp (hall1 (hsing v).choose (hsing v).choose_spec.1)).choose_spec
          have h2 := (hsing v).choose_spec.2
          exact Finset.singleton_injective (h1.symm.trans h2)
        map_rel_iff' := by
          intro a b
          have ha := (Finset.card_eq_one.mp (hall1 a.1 a.2)).choose_spec
          have hb := (Finset.card_eq_one.mp (hall1 b.1 b.2)).choose_spec
          simp only [SimpleGraph.induce_adj, MidGraph, Equiv.coe_fn_mk]
          constructor
          · intro hab
            exact Or.inr ⟨_, _, ha, hb, hab⟩
          · rintro ((h | h) | ⟨u, v, hau, hbv, huv⟩)
            · exfalso; have := Finset.card_lt_card h; rw [ha, hb] at this; simp at this
            · exfalso; have := Finset.card_lt_card h; rw [ha, hb] at this; simp at this
            · have hu := Finset.singleton_injective (ha.symm.trans hau)
              have hv := Finset.singleton_injective (hb.symm.trans hbv)
              rw [hu, hv]; exact huv }
    exact (icontractible_iff_of_iso hiso).mp hI
  | succ k ih =>
    intro F hk hsing hup hI
    classical
    have hfilt_ne : (F.filter (fun s => 2 ≤ s.1.card)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨σ, hσ_filt, hσ_min⟩ :=
      Finset.exists_min_image (F.filter (fun s => 2 ≤ s.1.card)) (fun s => s.1.card) hfilt_ne
    have hσ_mem : σ ∈ F := (Finset.mem_filter.mp hσ_filt).1
    have hσ_ge2 : 2 ≤ σ.1.card := (Finset.mem_filter.mp hσ_filt).2
    obtain ⟨v₀, hv₀⟩ := (mem_cliqueComplex.mp σ.2).1
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hsing v₀
    have hs₀_ssub : s₀.1 ⊂ σ.1 := by
      rw [hs₀_eq, Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr hv₀, ?_⟩
      intro heq
      rw [← heq, Finset.card_singleton] at hσ_ge2
      omega
    have hN : IContractible (((MidGraph H H).induce (F : Set _)).induce
        (((MidGraph H H).induce (F : Set _)).neighborSet ⟨σ, hσ_mem⟩)) := by
      refine icontractible_of_cone _ ⟨⟨s₀, hs₀_mem⟩, Or.inl (Or.inr hs₀_ssub)⟩ ?_
      intro τ hτne
      rcases τ.2 with (hgt | hlt) | ⟨_, _, ha, _, _⟩
      · left; left
        exact hs₀_ssub.trans hgt
      · have hτ_card1 : τ.1.1.1.card = 1 := by
          have hpos : 1 ≤ τ.1.1.1.card := Finset.card_pos.mpr (mem_cliqueComplex.mp τ.1.1.2).1
          by_contra hne1
          have hge2 : 2 ≤ τ.1.1.1.card := by omega
          have hτ_filt : τ.1.1 ∈ F.filter (fun s => 2 ≤ s.1.card) :=
            Finset.mem_filter.mpr ⟨τ.1.2, hge2⟩
          have hle := hσ_min τ.1.1 hτ_filt
          have hltc := Finset.card_lt_card hlt
          dsimp only [Function.Embedding.subtype_apply] at hltc
          omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hτ_card1
        have huσ : u ∈ σ.1 := Finset.singleton_subset_iff.mp (hu ▸ hlt.1)
        have huv₀ : v₀ ≠ u := by
          intro h
          apply hτne
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          rw [hu, hs₀_eq, h]
        right
        exact ⟨v₀, u, hs₀_eq, hu, (mem_cliqueComplex.mp σ.2).2 hv₀ huσ huv₀⟩
      · exfalso
        dsimp only [Function.Embedding.subtype_apply] at ha
        rw [ha, Finset.card_singleton] at hσ_ge2
        omega
    have hI_del := IContractible.deleteVertex ⟨σ, hσ_mem⟩ hN hI
    have hiso : ((MidGraph H H).induce (F : Set _)).induce {x | x ≠ ⟨σ, hσ_mem⟩} ≃g
        (MidGraph H H).induce ((F.erase σ : Finset _) : Set _) :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩)⟩
        invFun := fun x =>
          have hx := Finset.mem_erase.mp (Finset.mem_coe.mp x.2)
          ⟨⟨x.1, hx.2⟩, fun h => hx.1 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    refine ih (F.erase σ) ?_ ?_ ?_ ((icontractible_iff_of_iso hiso).mp hI_del)
    · have hfeq : (F.erase σ).filter (fun s => 2 ≤ s.1.card) =
          (F.filter (fun s => 2 ≤ s.1.card)).erase σ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hfeq, Finset.card_erase_of_mem hσ_filt, hk]
      simp
    · intro v
      obtain ⟨s, hsF, hseq⟩ := hsing v
      refine ⟨s, Finset.mem_erase.mpr ⟨?_, hsF⟩, hseq⟩
      intro h
      rw [← h, hseq, Finset.card_singleton] at hσ_ge2
      omega
    · intro s hsF hsge2 t hst
      have hsF' := Finset.mem_of_mem_erase hsF
      have htF := hup s hsF' hsge2 t hst
      refine Finset.mem_erase.mpr ⟨?_, htF⟩
      intro htσ
      rw [htσ] at hst
      have hle := hσ_min s (Finset.mem_filter.mpr ⟨hsF', hsge2⟩)
      have hltc := Finset.card_lt_card hst
      omega

/-- Dochtermann-Matsushita / Boulet-Fieux-Jouve bridge:
    If the barycentric subdivision graph of the clique complex of H is IContractible, then H is IContractible. -/
private theorem icontractible_of_compGraph {W : Type} [Fintype W] (H : SimpleGraph W)
    (hsd : IContractible (compGraph (cliqueComplex H).faces)) : IContractible H := by
  classical
  have hmid : IContractible (MidGraph H H) :=
    (icontractible_midGraph_iff_aux H _ H le_rfl rfl).mpr hsd
  let U : Finset {s : Finset W // s ∈ (cliqueComplex H).faces} := Finset.univ
  have hisoUniv : MidGraph H H ≃g (MidGraph H H).induce (U : Set _) :=
    { toFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro _ _; rfl }
  refine icontractible_of_midGraph_full_aux H _ U rfl ?_ ?_
    ((icontractible_iff_of_iso hisoUniv).mp hmid)
  · intro v
    exact ⟨⟨{v}, mem_cliqueComplex.mpr ⟨Finset.singleton_nonempty v, by simp⟩⟩,
      Finset.mem_univ _, rfl⟩
  · intro _ _ _ t _
    exact Finset.mem_univ t

end

/-! Hypotheses of the reduction -/

/-- H1: The suspension of a connected clique complex is simply connected. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Nonempty (graphHomology G 0 ≅ ModuleCat.of ℤ ℤ) →
    SimplyConnectedSpace ↥(cliqueRealization (suspension G))

/-- H2: The suspension of a connected acyclic clique complex has vanishing positive homology. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Nonempty (graphHomology G 0 ≅ ModuleCat.of ℤ ℤ) →
    (∀ n : ℕ, 0 < n → IsZero (graphHomology G n)) →
    ∀ n : ℕ, 0 < n → IsZero (graphHomology (suspension G) n)

/-- H3: A simply connected acyclic finite clique realization is contractible (Hurewicz + Whitehead). -/
def H3 : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
    SimplyConnectedSpace ↥(cliqueRealization H) →
    (∀ n : ℕ, 0 < n → IsZero (graphHomology H n)) →
    ContractibleSpace ↥(cliqueRealization H)

/-- H4: A contractible finite clique complex is simplicially simple-contractible (Whitehead Wh(1) = 0),
    expressed as membership in every class of finite abstract simplicial complexes containing a single
    0-simplex and closed under face-poset isomorphisms and elementary simplicial collapses/expansions. -/
def H4 : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
    ContractibleSpace ↥(cliqueRealization H) →
    ∃ F : Finset (Finset W),
      (∀ s : Finset W, s ∈ F ↔ s.Nonempty ∧ H.IsClique (s : Set W)) ∧
      ∀ (P : ∀ {V : Type}, Finset (Finset V) → Prop),
        (∀ {V : Type} (v : V), P ({{v}} : Finset (Finset V))) →
        (∀ {V U : Type} {A : Finset (Finset V)} {B : Finset (Finset U)}
          (e : {s : Finset V // s ∈ A} ≃ {t : Finset U // t ∈ B}),
          (∀ s₁ s₂, s₁.1 ⊆ s₂.1 ↔ (e s₁).1 ⊆ (e s₂).1) → P A → P B) →
        (∀ {V : Type} {A B : Finset (Finset V)} (σ τ : Finset V),
          (∀ s ∈ A, s.Nonempty) →
          (∀ s ∈ A, ∀ t : Finset V, t.Nonempty → t ⊆ s → t ∈ A) →
          σ ∈ A → τ ∈ A → τ ⊂ σ → σ.card = τ.card + 1 →
          (∀ ρ ∈ A, ¬ (σ ⊂ ρ)) →
          (∀ ρ ∈ A, τ ⊂ ρ → ρ = σ) →
          (∀ ρ : Finset V, ρ ∈ B ↔ ρ ∈ A ∧ ρ ≠ σ ∧ ρ ≠ τ) →
          (P A ↔ P B)) →
        P F

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_361723.main := by
  intro h1 h2 h3 h4 V _ G h0 hpos
  have hsc : SimplyConnectedSpace ↥(cliqueRealization (suspension G)) := h1 G h0
  have hacyc : ∀ n : ℕ, 0 < n → IsZero (graphHomology (suspension G) n) := h2 G h0 hpos
  have hcontr : ContractibleSpace ↥(cliqueRealization (suspension G)) := h3 (suspension G) hsc hacyc
  obtain ⟨F, hF_mem, hF_simp⟩ := h4 (suspension G) hcontr
  have hF_eq : F = (cliqueComplex (suspension G)).faces := by
    ext s
    rw [hF_mem, mem_cliqueComplex]
  subst hF_eq
  let P : ∀ {U : Type}, Finset (Finset U) → Prop := fun {U} A =>
    IContractible (compGraph A)
  have hP : P (cliqueComplex (suspension G)).faces := by
    refine hF_simp P ?_ ?_ ?_
    · intro U v
      have hmem : ({v} : Finset U) ∈ ({{v}} : Finset (Finset U)) := Finset.mem_singleton_self _
      refine IContractible.point (compGraph ({{v}} : Finset (Finset U))) ⟨{v}, hmem⟩ ?_
      intro w
      exact Subtype.ext (Finset.mem_singleton.mp w.2)
    · intro U U' A B e he hPA
      have hiso : compGraph A ≃g compGraph B :=
        { toEquiv := e
          map_rel_iff' := by
            intro s₁ s₂
            have hss : ∀ a b, a.1 ⊂ b.1 ↔ (e a).1 ⊂ (e b).1 := by
              intro a b
              rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne]
              constructor
              · rintro ⟨hsub, hne⟩
                refine ⟨(he a b).mp hsub, ?_⟩
                intro heq
                exact hne (congrArg Subtype.val (e.injective (Subtype.ext heq)))
              · rintro ⟨hsub, hne⟩
                refine ⟨(he a b).mpr hsub, ?_⟩
                intro heq
                exact hne (congrArg (fun x => (e x).1) (Subtype.ext heq))
            dsimp only [compGraph]
            exact or_congr (hss s₁ s₂).symm (hss s₂ s₁).symm }
      exact IContractible.relabel hiso hPA
    · intro U A B σ τ hneA hdcA hσ hτ hτσ hcard hmax hfree hB
      have hneB : ∀ s ∈ B, s.Nonempty := fun s hs => hneA s ((hB s).mp hs).1
      have hdcB : ∀ s ∈ B, ∀ t : Finset U, t.Nonempty → t ⊆ s → t ∈ B := by
        intro s hs t ht hts
        have hs' := (hB s).mp hs
        refine (hB t).mpr ⟨hdcA s hs'.1 t ht hts, ?_, ?_⟩
        · intro h
          subst h
          rcases eq_or_ssubset_of_subset hts with rfl | hss
          · exact hs'.2.1 rfl
          · exact hmax s hs'.1 hss
        · intro h
          subst h
          rcases eq_or_ssubset_of_subset hts with rfl | hss
          · exact hs'.2.2 rfl
          · exact hs'.2.1 (hfree s hs'.1 hss)
      have hcol : IsElemCollapse ⟨A, hneA, hdcA⟩ ⟨B, hneB, hdcB⟩ :=
        ⟨σ, τ, hσ, hτ, hτσ, hcard, hmax, hfree, hB⟩
      exact icontractible_compGraph_iff_of_collapse hcol
  exact icontractible_of_compGraph (suspension G) hP

end OMA.R_mo_361723_R1

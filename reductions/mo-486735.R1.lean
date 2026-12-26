import OMAStatements.S_mo_486735

/-!
Credit: @bigdegenenergy.

A punctured circle boundary is path connected. The other case is left as a
hypothesis. Countable relabelling lets the two hypotheses use `Type` while
covering graphs whose vertex types lie in arbitrary universes.
-/

namespace OMA.R_mo_486735_R1

open Set OMA.S_mo_486735

/-- A punctured circle boundary is path connected, without further graph hypotheses. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (hG : G.Connected),
    letI : TopologicalSpace V := ⊥
    ∀ (o : V), Nonempty (Boundary G hG o ≃ₜ Circle) →
      ∀ ξ : Boundary G hG o, IsPathConnected ({ξ}ᶜ : Set (Boundary G hG o))

/-- The remaining graph case: the boundary at the chosen basepoint is not a circle. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (hG : G.Connected),
    (∀ v, (G.neighborSet v).Finite) →
    (∀ v w, ∃ e : SimpleGraph.Iso G G, e v = w) →
    IsHyperbolic G → IsOneEnded G →
    letI : TopologicalSpace V := ⊥
    ∀ (o : V), ¬ Nonempty (Boundary G hG o ≃ₜ Circle) →
      ∀ ξ : Boundary G hG o, IsPreconnected ({ξ}ᶜ : Set (Boundary G hG o))

lemma preimage_puncture {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : e ⁻¹' ({e x}ᶜ : Set Y) = ({x}ᶜ : Set X) := by
  ext z
  simp [e.injective.eq_iff]

lemma circleCase : H1 := by
  intro V G hG
  letI : TopologicalSpace V := ⊥
  change ∀ (o : V), Nonempty (Boundary G hG o ≃ₜ Circle) →
    ∀ ξ : Boundary G hG o, IsPathConnected ({ξ}ᶜ : Set (Boundary G hG o))
  rintro o ⟨e⟩ ξ
  rw [← preimage_puncture e ξ, e.isPathConnected_preimage]
  exact Circle.isPathConnected_compl_singleton (e ξ)

private lemma countable_vertices {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) : Countable V := by
  let S : ℕ → Set V := fun n => {v | ∃ p : G.Walk v o, p.length = n}
  have hf : ∀ n, (S n).Finite := by
    intro n
    induction n with
    | zero =>
      apply (finite_singleton o).subset
      rintro v ⟨p, hp⟩
      exact mem_singleton_iff.mpr (SimpleGraph.Walk.exists_length_eq_zero_iff.mp ⟨p, hp⟩)
    | succ n ih =>
      apply (ih.biUnion (fun v _ => hfin v)).subset
      rintro v ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons ha p =>
        refine mem_iUnion₂.mpr ⟨_, ⟨p, ?_⟩, ha.symm⟩
        simpa using hp
  have hu : (⋃ n, S n) = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨p⟩ := hG v o
    exact mem_iUnion.mpr ⟨p.length, p, rfl⟩
  exact countable_univ_iff.mp (hu ▸ countable_iUnion (fun n => (hf n).countable))

open SimpleGraph in
private lemma iso_dist {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
    (e : G ≃g J) (hG : G.Connected) (hJ : J.Connected) (a b : V) :
    J.dist (e a) (e b) = G.dist a b := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    calc
      _ ≤ (p.map (e : G →g J)).length := J.dist_le _
      _ = _ := by simpa using hp
  · obtain ⟨p, hp⟩ := hJ.exists_walk_length_eq_dist (e a) (e b)
    have h := G.dist_le (p.map (e.symm : J →g G))
    simpa [hp] using h

open SimpleGraph in
private lemma oneEnded_of_iso {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
    (e : G ≃g J) (h : IsOneEnded G) : IsOneEnded J := by
  intro F hf
  let E : Set V := e ⁻¹' F
  have hE : E.Finite := hf.preimage e.injective.injOn
  have he : BijOn e Eᶜ Fᶜ := by
    refine ⟨fun _ hx => hx, e.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
    exact ⟨x, hy, rfl⟩
  let d : G.induce Eᶜ ≃g J.induce Fᶜ := e.induce he
  apply (d.connectedComponentEquiv.existsUnique_congr (fun C => ?_)).mp (h E hE)
  exact not_congr (C.isoEquivSupp d).set_finite_iff

open SimpleGraph in
private lemma boundary_of_iso {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}
    (e : G ≃g J) (hG : G.Connected) (hJ : J.Connected) (o : V) :
    letI : TopologicalSpace V := ⊥
    letI : TopologicalSpace W := ⊥
    Nonempty (Boundary G hG o ≃ₜ Boundary J hJ (e o)) := by
  letI : TopologicalSpace V := ⊥
  letI : TopologicalSpace W := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  letI : DiscreteTopology W := ⟨rfl⟩
  let b : V ≃ₜ W := ⟨e.toEquiv, continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩
  let p : (ℕ → V) ≃ₜ (ℕ → W) := Homeomorph.piCongrRight (fun _ => b)
  have pd (r : ℕ → V) (i : ℕ) : p r i = e (r i) := rfl
  have hr (r : ℕ → V) :
      (r 0 = o ∧ ∀ i j, G.dist (r i) (r j) = Nat.dist i j) ↔
      (p r 0 = e o ∧ ∀ i j, J.dist (p r i) (p r j) = Nat.dist i j) := by
    simp [pd, iso_dist e hG hJ, e.injective.eq_iff]
  let q : Ray G o ≃ₜ Ray J (e o) := p.subtype hr
  refine ⟨Homeomorph.Quotient.congr q (fun r s => ?_)⟩
  change (∃ D : ℕ, ∀ i, G.dist (r.val i) (s.val i) ≤ D) ↔
    (∃ D : ℕ, ∀ i, J.dist (e (r.val i)) (e (s.val i)) ≤ D)
  simp only [iso_dist e hG hJ]

open SimpleGraph in
theorem main : H1 → H2 → type_of% @OMA.S_mo_486735.main := by
  intro h1 h2 V G hG hfin htrans hhyp hend
  letI : TopologicalSpace V := ⊥
  change ∀ (o : V) (ξ : Boundary G hG o),
    IsPreconnected ({ξ}ᶜ : Set (Boundary G hG o))
  intro o ξ
  classical
  letI : Countable V := countable_vertices hG hfin o
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
  let W : Type := range f
  let a : V ≃ W := Equiv.ofInjective f hf
  let J : SimpleGraph W := G.comap a.symm
  let e : G ≃g J := ⟨a, by simp [J, SimpleGraph.comap]⟩
  have hJ := e.connected_iff.mp hG
  letI : TopologicalSpace W := ⊥
  obtain ⟨b⟩ := boundary_of_iso e hG hJ o
  rw [← preimage_puncture b ξ, b.isPreconnected_preimage]
  by_cases hc : Nonempty (Boundary J hJ (e o) ≃ₜ Circle)
  · exact (IsPathConnected.isConnected (h1 W J hJ (e o) hc (b ξ))).isPreconnected
  · refine h2 W J hJ ?_ ?_ ?_ (oneEnded_of_iso e hend) (e o) hc (b ξ)
    · intro v
      exact (hfin (a.symm v)).preimage a.symm.injective.injOn
    · intro v w
      obtain ⟨t, ht⟩ := htrans (e.symm v) (e.symm w)
      refine ⟨(e.symm.trans t).trans e, ?_⟩
      change e (t (e.symm v)) = w
      rw [ht]
      exact e.toEquiv.apply_symm_apply w
    · obtain ⟨δ, hδ⟩ := hhyp
      refine ⟨δ, ?_⟩
      intro x y z w
      obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
      obtain ⟨y, rfl⟩ := e.toEquiv.surjective y
      obtain ⟨z, rfl⟩ := e.toEquiv.surjective z
      obtain ⟨w, rfl⟩ := e.toEquiv.surjective w
      have hd (a b : V) : J.dist (e.toEquiv a) (e.toEquiv b) = G.dist a b :=
        iso_dist e hG hJ a b
      simpa only [hd] using hδ x y z w

end OMA.R_mo_486735_R1

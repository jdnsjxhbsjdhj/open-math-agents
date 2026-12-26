import OMAStatements.S_mo_514517

namespace OMA.P_mo_514517

open OMA.S_mo_514517 Filter MeasureTheory

universe u v

/-- The general form, for a filter that is closed under countable intersections and has a base of Borel sets. -/
theorem general {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] (l : Filter X)
    [CountableInterFilter l] (hl : ∀ s ∈ l, ∃ t ⊆ s, MeasurableSet t ∧ t ∈ l) (γ : ℕ → X → X) (E : X → X → Prop)
    (F : Y → Y → Prop) (f : X → Y) (hE : CBER γ E) (hF : Equivalence F) (hf : ∀ x y, E x y ↔ F (f x) (f y))
    (hm : MeasMod l f) : BorelOnLarge l E F f := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨Set.univ, MeasurableSet.univ, univ_mem, fun _ _ _ _ => trivial, f, measurable_of_empty f,
      fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
  obtain ⟨b, hb, hgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := Y)
  have hbm : ∀ s ∈ b, MeasurableSet s := fun s hs => by
    rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hs
  choose! t ht1 ht2 using fun (s : Set Y) (hs : s ∈ b) => hm s (hbm s hs)
  have h1 : {x | ∀ s ∈ b, (f x ∈ s ↔ x ∈ t s)} ∈ l := (eventually_countable_ball hb).2 ht2
  obtain ⟨A, hA1, hA2, hA3⟩ := hl _ h1
  -- f is Borel on A
  let f' : X → Y := fun x => if x ∈ A then f x else f x0
  have hf' : Measurable f' := by
    rw [hgen]
    refine measurable_generateFrom fun s hs => ?_
    have : f' ⁻¹' s = (A ∩ t s) ∪ (Aᶜ ∩ {_x | f x0 ∈ s}) := by
      ext x
      by_cases hx : x ∈ A
      · simp [f', hx, hA1 hx s hs]
      · simp [f', hx]
    rw [this]
    exact (hA2.inter (ht1 s hs)).union (hA2.compl.inter (MeasurableSet.const _))
  let X0 : Set X := {x | ∃ n, γ n x ∈ A}
  have hX0 : MeasurableSet X0 := by
    have : X0 = ⋃ n, γ n ⁻¹' A := by ext x; simp [X0]
    rw [this]
    exact MeasurableSet.iUnion fun n => hE.meas n hA2
  have hA : A ⊆ X0 := fun x hx => by
    obtain ⟨n, hn⟩ := (hE.enum x x).1 (hE.equiv.refl x)
    exact ⟨n, hn ▸ hx⟩
  have hex : ∀ x, ∃ n, γ n x ∈ A ∨ x ∉ X0 := fun x => by
    by_cases hx : x ∈ X0
    · obtain ⟨n, hn⟩ := hx; exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hx⟩
  let g : X → Y := fun x => f' (γ (Nat.find (hex x)) x)
  have hg : Measurable g :=
    Measurable.find (f := fun n x => f' (γ n x)) (p := fun n x => γ n x ∈ A ∨ x ∉ X0) (fun n => hf'.comp (hE.meas n))
      (fun n => (hE.meas n hA2).union hX0.compl) hex
  have hgf : ∀ x ∈ X0, F (g x) (f x) := by
    intro x hx
    have h2 : γ (Nat.find (hex x)) x ∈ A := (Nat.find_spec (hex x)).resolve_right (not_not.2 hx)
    have h3 : g x = f (γ (Nat.find (hex x)) x) := by simp only [g, f', h2, if_true]
    rw [h3]
    exact hF.symm ((hf _ _).1 ((hE.enum _ _).2 ⟨_, rfl⟩))
  refine ⟨X0, hX0, mem_of_superset hA3 hA, ?_, g, hg, hgf, ?_⟩
  · rintro x y hxy ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (hE.enum y (γ n x)).1 (hE.equiv.trans (hE.equiv.symm hxy) ((hE.enum _ _).2 ⟨n, rfl⟩))
    exact ⟨m, hm ▸ hn⟩
  · intro x hx y hy
    rw [hf]
    exact ⟨fun h => hF.trans (hgf x hx) (hF.trans h (hF.symm (hgf y hy))),
      fun h => hF.trans (hF.symm (hgf x hx)) (hF.trans h (hgf y hy))⟩

theorem main (X : Type u) (Y : Type v) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      [MeasurableSpace Y] [StandardBorelSpace Y] (γ : ℕ → X → X) (E : X → X → Prop) (F : Y → Y → Prop) (f : X → Y)
      (hE : CBER γ E) (hF : Equivalence F) (hf : ∀ x y, E x y ↔ F (f x) (f y)) :
        (∀ m : Measure X, MeasMod (ae m) f → BorelOnLarge (ae m) E F f) ∧
        (MeasMod (residual X) f → BorelOnLarge (residual X) E F f) := by
  refine ⟨fun m hm => general _ (fun s hs => ?_) γ E F f hE hF hf hm, fun hm => general _ (fun s hs => ?_) γ E F f hE hF hf hm⟩
  · refine ⟨(toMeasurable m sᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · exact Set.compl_subset_comm.1 (subset_toMeasurable m sᶜ)
    · rw [mem_ae_iff, compl_compl, measure_toMeasurable]
      exact hs
  · obtain ⟨t, h1, h2, h3⟩ := mem_residual.1 hs
    exact ⟨t, h1, h2.measurableSet, residual_of_dense_Gδ h2 h3⟩

end OMA.P_mo_514517

theorem OMA.solution : type_of% @OMA.S_mo_514517.main := by
  exact OMA.P_mo_514517.main

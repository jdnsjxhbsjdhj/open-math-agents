import OMAStatements.S_mo_490104
import Mathlib

namespace OMA_Helpers
open Topology ContinuousMap Metric OMA.S_mo_490104

lemma homot_eq {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] [TotallyDisconnectedSpace X]
    {f g : C(Y, X)} (h : f.Homotopic g) (y : Y) : f y = g y := by
  obtain ⟨H⟩ := h
  have := TotallyDisconnectedSpace.eq_of_continuous
    (fun t : unitInterval => H (t, y)) (by fun_prop) 0 1
  simpa using this

lemma joined_eq {X : Type} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    {x y : X} (h : Joined x y) : x = y := by
  obtain ⟨p⟩ := h
  have := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
  simpa using this

lemma cw_closed {K X : Type} [TopologicalSpace K] [T2Space K] (c : CWComplex (Set.univ : Set K))
    [TopologicalSpace X] [TotallyDisconnectedSpace X] (g : C(K, X)) (S : Set X) :
    IsClosed (g ⁻¹' S) := by
  refine RelCWComplex.closed' (C := (Set.univ : Set K)) (D := ∅) _ (Set.subset_univ _)
    ⟨fun n j => ?_, by simp⟩
  have hc := RelCWComplex.continuousOn (C := (Set.univ : Set K)) (D := ∅) n j
  generalize (RelCWComplex.map (C := (Set.univ : Set K)) (D := ∅) n j) = m at hc ⊢
  have hcl : IsClosed (m '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed
  have hpre : IsPreconnected (m '' closedBall 0 1) :=
    ((convex_closedBall _ _).isPreconnected).image _ hc
  have hss := (hpre.image g g.continuous.continuousOn).subsingleton
  rcases Set.eq_empty_or_nonempty (g ⁻¹' S ∩ m '' closedBall 0 1) with h | ⟨a, ha, ha'⟩
  · rw [h]; exact isClosed_empty
  · have : g ⁻¹' S ∩ m '' closedBall 0 1 = m '' closedBall 0 1 := by
      refine Set.inter_eq_right.2 fun b hb => ?_
      have e : g b = g a := hss ⟨b, hb, rfl⟩ ⟨a, ha', rfl⟩
      change g b ∈ S
      rw [e]; exact ha
    rw [this]; exact hcl

lemma part1 (D X : Type) [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace X]
    [TotallyDisconnectedSpace X] (f : C(D, X)) (hf : Function.Bijective f)
    (hX : ¬ DiscreteTopology X) :
    Function.Bijective (pi0Map f) ∧ (∀ (n : ℕ) (d : D), Function.Bijective (piMap f n d)) ∧
        (¬ ∃ e : D ≃ₕ X, e.toFun = f) ∧ ¬ HasCWType X := by
  refine ⟨⟨?_, ?_⟩, fun n d => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun a b h => ?_
    have h' : Joined (f a) (f b) := Quotient.exact h
    rw [hf.1 (joined_eq h')]
  · intro a
    refine Quotient.inductionOn a fun a => ?_
    obtain ⟨d, rfl⟩ := hf.2 a
    exact ⟨Quotient.mk _ d, rfl⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun a b h => ?_
    have h' : (f.comp a.1).HomotopicRel (f.comp b.1) (Cube.boundary (Fin n)) := Quotient.exact h
    have : a = b := by
      apply Subtype.ext
      ext y
      exact hf.1 (homot_eq h'.homotopic y)
    rw [this]
  · intro a
    refine Quotient.inductionOn a fun a => ?_
    obtain ⟨x, hx⟩ := hf.2 (a.1 0)
    have hc : ∀ t, a.1 t = a.1 0 := fun t =>
      TotallyDisconnectedSpace.eq_of_continuous a.1 a.1.continuous t 0
    refine ⟨Quotient.mk _ ⟨ContinuousMap.const _ x, fun t ht => hf.1 ?_⟩, ?_⟩
    · change f x = f d
      rw [hx, ← hc t]; exact a.2 t ht
    · refine congrArg (Quotient.mk _) (Subtype.ext ?_)
      ext t
      change f x = a.1 t
      rw [hx, hc t]
  · rintro ⟨e, he⟩
    apply hX
    have h := fun x => homot_eq e.right_inv x
    have hi : Function.Injective e.invFun := fun x y hxy => by
      have h1 := h x
      have h2 := h y
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at h1 h2
      rw [← h1, ← h2, hxy]
    exact DiscreteTopology.of_continuous_injective e.invFun.continuous hi
  · rintro ⟨K, _, _, c, ⟨e⟩⟩
    apply hX
    have h := fun x => homot_eq e.left_inv x
    refine discreteTopology_iff_forall_isClosed.2 fun S => ?_
    have h1 := (cw_closed c e.invFun S).preimage e.toFun.continuous
    convert h1 using 1
    ext x
    have := h x
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at this
    change x ∈ S ↔ e.invFun (e.toFun x) ∈ S
    rw [this]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_490104.main := by
  refine ⟨fun D X _ _ _ _ f hf hX => OMA_Helpers.part1 D X f hf hX,
    ⟨inferInstance, inferInstance, inferInstance, fun h => ?_⟩, ?_, ?_, ?_⟩
  · have : Finite (ℕ → Bool) := finite_of_compact_of_discrete
    exact not_finite (ℕ → Bool)
  · refine ⟨Option Bool, Option Bool, Bool, inferInstance, inferInstance, inferInstance,
      Option.isSome, Option.isSome, fun x => x.map fun _ => true, none, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx; cases x <;> simp_all
      · intro x hx y hy _; cases x <;> cases y <;> simp_all
      · intro x hx; exact ⟨none, by simp, by cases x <;> simp_all⟩
    · decide
    · decide
  · intro E E' B B' p p' h b hp hc hb H
    constructor
    · intro x y hxy
      have : p x = p y := hb.1 (by rw [← hc, ← hc, hxy])
      exact (H y).2.1 this rfl hxy
    · intro y
      obtain ⟨c, hc'⟩ := hb.2 (p' y)
      obtain ⟨e, rfl⟩ := hp c
      obtain ⟨x, _, hx⟩ := (H e).2.2 (show p' y = p' (h e) by rw [hc, hc'])
      exact ⟨x, hx⟩
  · intro E E' B B' _ _ _ _ p p' h b hp hc hb H
    constructor
    · refine (injective_iff_map_eq_one h).2 fun x hx => ?_
      have h1 : p x = 1 := hb.1 (by rw [← hc, hx, map_one, map_one])
      exact H.2.1 h1 (map_one p) (by rw [hx, map_one])
    · intro y
      obtain ⟨c, hc'⟩ := hb.2 (p' y)
      obtain ⟨e, rfl⟩ := hp c
      obtain ⟨x, _, hx⟩ := H.2.2 (show p' ((h e)⁻¹ * y) = 1 by
        rw [map_mul, map_inv, hc, hc', inv_mul_cancel])
      exact ⟨e * x, by rw [map_mul, hx, mul_inv_cancel_left]⟩

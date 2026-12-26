import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1

-- Reduction ReconstructionConjecture.reconstruction_conjecture.R2.H2.R1.H2.R1 of step ReconstructionConjecture.reconstruction_conjecture.R2.H2.R1.H2
-- Credit: @connoranderson

/-! # Two-vertex deletions with endpoint degrees and adjacency

Recover pair counts by reversing the order of deletion.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H2_R1

open SimpleGraph ReconstructionConjecture Finset Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2

lemma flip_counts (T U A B : ℕ → ℕ → ℕ)
    (h : ∀ d e, T d e = U d e)
    (h₁ : ∀ d e, A d e ≤ T d e) (h₂ : ∀ d e, B d e ≤ U d e)
    (hu : ∀ d e, T d e - A d e = T e d - A e d)
    (hv : ∀ d e, U d e - B d e = U e d - B e d)
    (hz : ∀ e, A 0 e = 0) (hw : ∀ e, B 0 e = 0)
    (ha : ∀ d e, A (d+1) e = A (e+1) d)
    (hb : ∀ d e, B (d+1) e = B (e+1) d) :
    ∀ d e, A d e = B d e := by
  intro d
  induction d with
  | zero => intro e; rw [hz,hw]
  | succ d ih =>
    intro e
    rw [ha,hb]
    have ht := h (e+1) d
    have ht' := h d (e+1)
    have ht₁ := h₁ (e+1) d
    have ht₂ := h₂ (e+1) d
    have hu' := hu (e+1) d
    have hv' := hv (e+1) d
    have hi := ih (e+1)
    omega

lemma count_rules {X : Type} [Fintype X] (D E : X → ℕ) (P C : X → Prop)
    (r : X ≃ X) (hr : ∀ x, D (r x) = E x + if P x then 1 else 0)
    (hs : ∀ x, E (r x) + (if P x then 1 else 0) = D x)
    (hp : ∀ x, P (r x) ↔ P x) (hc : ∀ x, C (r x) ↔ C x) :
    let T (d e : ℕ) := #{x : X | D x = d ∧ E x = e ∧ C x}
    let A (d e : ℕ) := #{x : X | D x = d ∧ E x = e ∧ C x ∧ P x}
    (∀ d e, A d e ≤ T d e) ∧ (∀ d e, T d e - A d e = T e d - A e d) ∧
    (∀ e, A 0 e = 0) ∧ (∀ d e, A (d+1) e = A (e+1) d) := by
  intro T A
  let B (d e : ℕ) := #{x : X | D x = d ∧ E x = e ∧ C x ∧ ¬ P x}
  have partition (d e : ℕ) : A d e + B d e = T d e := by
    let S := univ.filter (fun x : X => D x = d ∧ E x = e ∧ C x)
    have ht := card_filter_add_card_filter_not (s := S) P
    simpa only [S,filter_filter,and_assoc] using ht
  refine ⟨fun d e => by have := partition d e; omega,?_,?_,?_⟩
  · intro d e
    have hb : B d e = B e d := by
      apply card_equiv r
      intro x
      simp only [mem_filter, mem_univ, true_and, hp, hc]
      by_cases h : P x
      · simp [h]
      · have h₁ := hr x
        have h₂ := hs x
        simp only [if_neg h,add_zero] at h₁ h₂
        rw [h₁,h₂]
        tauto
    have := partition d e
    have := partition e d
    omega
  · intro e
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx₁,_,_,hx₂⟩ := (mem_filter.mp hx).2
    have h := hs x
    rw [if_pos hx₂] at h
    omega
  · intro d e
    apply card_equiv r
    intro x
    simp only [mem_filter,mem_univ,true_and,hp,hc]
    by_cases h : P x
    · have h₁ := hr x
      have h₂ := hs x
      rw [if_pos h] at h₁ h₂
      simp only [h,and_true]
      constructor <;> rintro ⟨h₃,h₄,h₅⟩ <;> exact ⟨by omega,by omega,h₅⟩
    · simp [h]

/-- The graph obtained by deleting two vertices does not depend,
up to isomorphism, on the order in which they were removed. -/
lemma switch_iso {V : Type} (G : SimpleGraph V) (v : V) (u : ({v}ᶜ : Set V)) :
    Nonempty (((G.induce {v}ᶜ).induce {u}ᶜ) ≃g
      ((G.induce {u.val}ᶜ).induce {⟨v,Ne.symm (show u.val ≠ v from u.property)⟩}ᶜ)) := by
  let v' : ({u.val}ᶜ : Set V) := ⟨v,Ne.symm (show u.val ≠ v from u.property)⟩
  let f : ({u}ᶜ : Set ({v}ᶜ : Set V)) ≃ ({v'}ᶜ : Set ({u.val}ᶜ : Set V)) :=
    { toFun := fun x => ⟨⟨x.val.val,fun e => x.property (Subtype.ext e)⟩,
        fun e => x.val.property (congrArg Subtype.val e)⟩
      invFun := fun x => ⟨⟨x.val.val,fun e => x.property (Subtype.ext e)⟩,
        fun e => x.val.property (congrArg Subtype.val e)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨⟨f,by intro x y; rfl⟩⟩

lemma puncture {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (x : V) :
    Nonempty (G.induce {x}ᶜ ≃g H.induce {f x}ᶜ) := by
  let e : ({x}ᶜ : Set V) ≃ ({f x}ᶜ : Set W) :=
    Equiv.subtypeEquiv f.toEquiv (fun _ => not_congr f.injective.eq_iff.symm)
  exact ⟨⟨e,by intro u v; exact f.map_rel_iff⟩⟩

lemma double_rules {V Z : Type} [Fintype V] (G : SimpleGraph V) (K : SimpleGraph Z) :
    let D (x : Σ v : V, ({v}ᶜ : Set V)) := G.degree x.1
    let E (x : Σ v : V, ({v}ᶜ : Set V)) := (G.induce {x.1}ᶜ).degree x.2
    let C (x : Σ v : V, ({v}ᶜ : Set V)) :=
      Nonempty (((G.induce {x.1}ᶜ).induce {x.2}ᶜ) ≃g K)
    let T (d e : ℕ) := #{x : (Σ v : V, ({v}ᶜ : Set V)) | D x = d ∧ E x = e ∧ C x}
    let A (d e : ℕ) := #{x : (Σ v : V, ({v}ᶜ : Set V)) | D x = d ∧ E x = e ∧ C x ∧ G.Adj x.2.val x.1}
    (∀ d e, A d e ≤ T d e) ∧ (∀ d e, T d e - A d e = T e d - A e d) ∧
    (∀ e, A 0 e = 0) ∧ (∀ d e, A (d+1) e = A (e+1) d) := by
  intro D E C T A
  let rev (x : Σ v : V, ({v}ᶜ : Set V)) : Σ v : V, ({v}ᶜ : Set V) :=
    ⟨x.2.val,⟨x.1,Ne.symm (show x.2.val ≠ x.1 from x.2.property)⟩⟩
  let r : Equiv.Perm (Σ v : V, ({v}ᶜ : Set V)) :=
    ⟨rev,rev,fun _ => rfl,fun _ => rfl⟩
  refine count_rules D E (fun x => G.Adj x.2.val x.1) C r ?_ ?_ ?_ ?_
  · intro x
    exact (induce_degree G x.1 x.2).symm
  · intro x
    rw [G.adj_comm]
    exact induce_degree G (r x).1 (r x).2
  · intro x
    exact G.adj_comm _ _
  · intro x
    obtain ⟨f⟩ := switch_iso G x.1 x.2
    exact ⟨fun ⟨e⟩ => ⟨f.trans e⟩, fun ⟨e⟩ => ⟨f.symm.trans e⟩⟩

/-- Endpoint degree and adjacency counts for every isomorphism
type of the graph left after removing an ordered pair. The second
degree e is measured after deleting the first endpoint, so its
original degree in the adjacent count is e+1. -/
theorem colored_pair_counts {V W Z : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Hypomorphic G H) (K : SimpleGraph Z) (d e : ℕ) :
    #{x : (Σ v : V, ({v}ᶜ : Set V)) | G.degree x.1 = d ∧
      (G.induce {x.1}ᶜ).degree x.2 = e ∧
      Nonempty (((G.induce {x.1}ᶜ).induce {x.2}ᶜ) ≃g K) ∧ G.Adj x.2.val x.1} =
    #{x : (Σ v : W, ({v}ᶜ : Set W)) | H.degree x.1 = d ∧
      (H.induce {x.1}ᶜ).degree x.2 = e ∧
      Nonempty (((H.induce {x.1}ᶜ).induce {x.2}ᶜ) ≃g K) ∧ H.Adj x.2.val x.1} := by
  obtain ⟨σ,hs⟩ := h
  have hd := deg_hyp hV G H σ hs
  let f := fun v => (hs v).some
  let F : (Σ v : V, ({v}ᶜ : Set V)) ≃ (Σ v : W, ({v}ᶜ : Set W)) :=
    Equiv.sigmaCongr σ (fun v => (f v).toEquiv)
  obtain ⟨h₁,hu,hz,ha⟩ := double_rules G K
  obtain ⟨h₂,hv,hw,hb⟩ := double_rules H K
  refine flip_counts _ _ _ _ ?_ h₁ h₂ hu hv hz hw ha hb d e
  intro i j
  apply card_equiv F
  rintro ⟨v,u⟩
  simp only [mem_filter,mem_univ,true_and]
  change (G.degree v = i ∧ (G.induce {v}ᶜ).degree u = j ∧
    Nonempty (((G.induce {v}ᶜ).induce {u}ᶜ) ≃g K)) ↔
    (H.degree (σ v) = i ∧ (H.induce {σ v}ᶜ).degree (f v u) = j ∧
    Nonempty (((H.induce {σ v}ᶜ).induce {f v u}ᶜ) ≃g K))
  erw [hd,iso_degree (f v) u]
  obtain ⟨g⟩ := puncture (f v) u
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun ⟨k⟩ => ⟨g.symm.trans k⟩,fun ⟨k⟩ => ⟨g.trans k⟩⟩)

lemma opposite {X : Type} [Fintype X] (C P Q : X → Prop)
    [DecidablePred C] [DecidablePred P] [DecidablePred Q]
    (he : #{x : X | C x ∧ P x} = #{x : X | C x ∧ Q x}) (a : X)
    (ha : C a) (hp : P a) (hq : ¬ Q a) :
    ∃ b, C b ∧ Q b ∧ ¬ P b := by
  by_contra! h
  have hs : ({x | C x ∧ Q x} : Finset X) ⊆ ({x | C x ∧ P x} : Finset X) := by
    intro b hb
    obtain ⟨hc,hq'⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _,hc,h b hc hq'⟩
  have hh := eq_of_subset_of_card_le hs he.le
  have h' : a ∈ ({x | C x ∧ P x} : Finset X) := mem_filter.mpr ⟨mem_univ _,ha,hp⟩
  rw [← hh] at h'
  exact hq (mem_filter.mp h').2.2

lemma pull_counts {V W Z : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V ≃ W) (f : ∀ v : V, G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)
    (K : SimpleGraph Z) (d e : ℕ) :
    let C (x : Σ v : V, ({v}ᶜ : Set V)) :=
      G.degree x.1 = d ∧ (G.induce {x.1}ᶜ).degree x.2 = e ∧
      Nonempty (((G.induce {x.1}ᶜ).induce {x.2}ᶜ) ≃g K);
    #{x : (Σ v : V, ({v}ᶜ : Set V)) | C x ∧ G.Adj x.2.val x.1} =
    #{x : (Σ v : V, ({v}ᶜ : Set V)) | C x ∧ H.Adj (f x.1 x.2).val (σ x.1)} := by
  intro C
  have hd := deg_hyp hV G H σ (fun v => ⟨f v⟩)
  let F : (Σ v : V, ({v}ᶜ : Set V)) ≃ (Σ v : W, ({v}ᶜ : Set W)) :=
    Equiv.sigmaCongr σ (fun v => (f v).toEquiv)
  refine Eq.trans ?_ ((colored_pair_counts hV G H ⟨σ,fun v => ⟨f v⟩⟩ K d e).trans ?_)
  · simp only [C,and_assoc]
  symm
  apply card_equiv F
  rintro ⟨v,u⟩
  simp only [mem_filter,mem_univ,true_and,C,and_assoc]
  change (_ ∧ _ ∧ _ ∧ H.Adj (f v u).val (σ v)) ↔
    (H.degree (σ v) = d ∧ (H.induce {σ v}ᶜ).degree (f v u) = e ∧
    Nonempty (((H.induce {σ v}ᶜ).induce {f v u}ᶜ) ≃g K) ∧ H.Adj (f v u).val (σ v))
  erw [hd,iso_degree (f v) u]
  obtain ⟨g⟩ := puncture (f v) u
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    ⟨fun ⟨k⟩ => ⟨g.symm.trans k⟩,fun ⟨k⟩ => ⟨g.trans k⟩⟩ Iff.rfl))

/-
The row count and extension below adapt the argument of @pRizz.
Source: https://github.com/lefttosolve2/open-math-agents/blob/3ecd294f8ab5217646bfd35b3d0e5f8a847c9cd8/reductions/ReconstructionConjecture.reconstruction_conjecture.R2.H2.R1.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
lemma row_counts {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V ≃ W) (hc : ∀ u, Nonempty (G.induce {u}ᶜ ≃g H.induce {σ u}ᶜ))
    (v : V) (φ : G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ) (e : ℕ) :
    #{x : ({v}ᶜ : Set V) | (G.induce {v}ᶜ).degree x = e ∧ G.Adj x v} =
    #{x : ({v}ᶜ : Set V) | (G.induce {v}ᶜ).degree x = e ∧ H.Adj (φ x) (σ v)} := by
  let C := ({v}ᶜ : Set V)
  let D := ({σ v}ᶜ : Set W)
  let restrictσ : C ≃ D := Equiv.subtypeEquiv σ (by intro x; simp [C, D])
  let compare : C ≃ C := restrictσ.trans φ.toEquiv.symm
  let d (u : C) := (G.induce {v}ᶜ).degree u
  let p (u : C) := G.Adj u v
  let q (u : C) := H.Adj (φ u) (σ v)
  have hG (u : C) : d u + (if p u then 1 else 0) = G.degree u :=
    induce_degree G v u
  have hH (u : C) : d u + (if q u then 1 else 0) = H.degree (φ u) := by
    have hdeg := induce_degree H (σ v) (φ u)
    have hφ := iso_degree φ u
    change (H.induce {σ v}ᶜ).degree (φ u) = d u at hφ
    change (H.induce {σ v}ᶜ).degree (φ u) + (if q u then 1 else 0) = H.degree (φ u) at hdeg
    omega
  have hcounts (t : ℕ) :
      (univ.filter fun u : C => t < d u + (if p u then 1 else 0)).card =
      (univ.filter fun u : C => t < d u + (if q u then 1 else 0)).card := by
    apply card_equiv compare
    intro u
    simp only [mem_filter,mem_univ,true_and]
    have hcomp : φ (compare u) = restrictσ u := φ.toEquiv.apply_symm_apply _
    rw [hG, hH, hcomp]
    change t < G.degree u ↔ t < H.degree (σ u)
    rw [deg_hyp hV G H σ hc u]
  have hh := hcounts e
  rw [CardReattachment.threshold_count d p e, CardReattachment.threshold_count d q e] at hh
  exact Nat.add_left_cancel hh

lemma extend_card {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (v : V) (φ : G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)
    (key : ∀ x : ({v}ᶜ : Set V), G.Adj x v ↔ H.Adj (φ x) (σ v)) : Nonempty (G ≃g H) := by
  let cardEquiv : {u // u ≠ v} ≃ {u // u ≠ σ v} := φ.toEquiv
  let f : V ≃ W := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr cardEquiv).trans (Equiv.optionSubtypeNe (σ v)))
  have fv : f v = σ v := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_self]
    rfl
  have fu (u : V) (hu : u ≠ v) : f u = (φ ⟨u, hu⟩ : W) := by
    unfold f
    rw [Equiv.trans_apply, Equiv.optionSubtypeNe_symm_of_ne hu]
    rfl
  refine ⟨⟨f, ?_⟩⟩
  intro a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · rw [ha, hb, fv]
    exact iff_of_false H.irrefl G.irrefl
  · rw [ha, fv, fu b hb, H.adj_comm, G.adj_comm]
    exact (key ⟨b, hb⟩).symm
  · rw [hb, fv, fu a ha]
    exact (key ⟨a, ha⟩).symm
  · rw [fu a ha, fu b hb]
    exact φ.map_rel_iff

/-- Choose a card match with as few lost incidences as possible.
A lost and a gained vertex cannot be interchanged by a transposition
of this card. -/
lemma minimal_match {X Y : Type} [Fintype X] [DecidableEq X] (K : SimpleGraph X) (L : SimpleGraph Y)
    (P : X → Prop) (Q : Y → Prop) (h : Nonempty (K ≃g L)) :
    ∃ f : K ≃g L, ∀ u w : X, P u → ¬ Q (f u) → ¬ P w → Q (f w) →
      ¬ ∀ i j : X, K.Adj (Equiv.swap u w i) (Equiv.swap u w j) ↔ K.Adj i j := by
  let S (f : K ≃g L) := univ.filter (fun u => P u ∧ ¬ Q (f u))
  have hex : ∃ n : ℕ, ∃ f : K ≃g L, (S f).card = n := ⟨_,h.some,rfl⟩
  obtain ⟨f,hf⟩ := Nat.find_spec hex
  refine ⟨f,?_⟩
  intro u w hu hu' hw hw' hs
  let τ : K ≃g K := ⟨Equiv.swap u w,fun {i j} => hs i j⟩
  let g := τ.trans f
  have he (x : X) : g x = f (Equiv.swap u w x) := rfl
  have hn : u ∉ S g := by simp [S,he,hw']
  have hsub : S g ⊂ S f := by
    constructor
    · intro x hx
      have hxu : x ≠ u := by rintro rfl; contradiction
      obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hx).2
      have hxw : x ≠ w := fun e => hw (e ▸ hx₁)
      rw [he,Equiv.swap_apply_of_ne_of_ne hxu hxw] at hx₂
      exact mem_filter.mpr ⟨mem_univ _,hx₁,hx₂⟩
    · intro hh
      exact hn (hh (mem_filter.mpr ⟨mem_univ _,hu,hu'⟩))
  have hlt := card_lt_card hsub
  rw [hf] at hlt
  exact Nat.find_min hex hlt ⟨g,rfl⟩

lemma trade {X : Type} [Fintype X] (P Q : X → Prop) (D : X → ℕ)
    (h : ∀ x, #{i : X | D i = D x ∧ P i} = #{i : X | D i = D x ∧ Q i})
    (hn : ¬ ∀ x, P x ↔ Q x) :
    ∃ u w, D u = D w ∧ P u ∧ ¬ Q u ∧ ¬ P w ∧ Q w := by
  obtain ⟨u,hu,hu'⟩ : ∃ x : X, P x ∧ ¬ Q x := by
    by_contra! hsub
    apply hn
    intro x
    refine ⟨hsub x,fun hx => ?_⟩
    by_contra hx'
    obtain ⟨y,_,hy,hy'⟩ :=
      opposite (fun i => D i = D x) Q P (h x).symm x rfl hx hx'
    exact hy' (hsub y hy)
  obtain ⟨w,he,hw,hw'⟩ :=
    opposite (fun i => D i = D u) P Q (h u) u rfl hu hu'
  exact ⟨u,w,he.symm,hu,hu',hw',hw⟩

set_option maxHeartbeats 900000 in
lemma missing_pair {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : V ≃ W) (hc : ∀ u, Nonempty (G.induce {u}ᶜ ≃g H.induce {σ u}ᶜ))
    (v : V) (φ : G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ) (hn : ¬ Nonempty (G ≃g H)) :
    ∃ u w : ({v}ᶜ : Set V), (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
      G.Adj u v ∧ ¬ H.Adj (φ u) (σ v) ∧ ¬ G.Adj w v ∧ H.Adj (φ w) (σ v) := by
  let X := ({v}ᶜ : Set V)
  let P (x : X) := G.Adj x v
  let Q (x : X) := H.Adj (φ x) (σ v)
  let D (x : X) := (G.induce {v}ᶜ).degree x
  refine trade P Q D (fun x => row_counts hV G H σ hc v φ (D x)) ?_
  exact fun k => hn (extend_card G H σ v φ k)

set_option maxHeartbeats 1600000 in
/-- Every nonisomorphic match would give a second marking of the
ordered pairs of G. It has a loss and a gain in every row, preserves
all row counts at each card degree and preserves all double-deletion
counts with degree data. No loss and gain can be swapped within their
row by a card automorphism fixing every other vertex. -/
theorem balanced_marking {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Hypomorphic G H) (hn : ¬ Nonempty (G ≃g H)) :
      (∃ Q : ∀ v : V, ({v}ᶜ : Set V) → Prop,
        (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
          (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ Q v u ∧ ¬ G.Adj w v ∧ Q v w) ∧
        (∀ (v : V) (u w : ({v}ᶜ : Set V)),
          G.Adj u v → ¬ Q v u → ¬ G.Adj w v → Q v w →
          ¬ ∀ i j, (G.induce {v}ᶜ).Adj (Equiv.swap u w i) (Equiv.swap u w j) ↔
            (G.induce {v}ᶜ).Adj i j) ∧
        (∀ (v : V) (e : ℕ),
          #{x : ({v}ᶜ : Set V) | (G.induce {v}ᶜ).degree x = e ∧ G.Adj x v} =
          #{x : ({v}ᶜ : Set V) | (G.induce {v}ᶜ).degree x = e ∧ Q v x}) ∧
        (∀ (Z : Type) (K : SimpleGraph Z) (d e : ℕ),
          let C (x : Σ v : V, ({v}ᶜ : Set V)) :=
            G.degree x.1 = d ∧ (G.induce {x.1}ᶜ).degree x.2 = e ∧
            Nonempty (((G.induce {x.1}ᶜ).induce {x.2}ᶜ) ≃g K);
          #{x : (Σ v : V, ({v}ᶜ : Set V)) | C x ∧ G.Adj x.2.val x.1} =
          #{x : (Σ v : V, ({v}ᶜ : Set V)) | C x ∧ Q x.1 x.2})) := by
  obtain ⟨σ,hc⟩ := h
  have hmin (v : V) :=
    minimal_match (G.induce {v}ᶜ) (H.induce {σ v}ᶜ)
      (fun u => G.Adj u.val v) (fun y => H.Adj y.val (σ v)) (hc v)
  choose f hf using hmin
  let Q (v : V) (u : ({v}ᶜ : Set V)) := H.Adj (f v u).val (σ v)
  refine ⟨Q,fun v => missing_pair hV G H σ hc v (f v) hn,hf,?_,?_⟩
  · exact fun v e => row_counts hV G H σ hc v (f v) e
  · exact fun _ K d e => pull_counts hV G H σ f K d e

set_option maxHeartbeats 1400000 in
/-- A missing adjacency in one card is compensated in the same
degree class by a nonedge with the same two-vertex deletion graph.
If it is compensated in that card, this exchange is not a symmetry. -/
theorem partners {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Hypomorphic G H) (hn : ¬ Nonempty (G ≃g H)) :
      (∀ v : V, ∃ (u : ({v}ᶜ : Set V)) (b : V) (w : ({b}ᶜ : Set V)),
        G.Adj u v ∧ ¬ G.Adj w b ∧ G.degree b = G.degree v ∧
        (G.induce {b}ᶜ).degree w = (G.induce {v}ᶜ).degree u ∧
        Nonempty (((G.induce {b}ᶜ).induce {w}ᶜ) ≃g ((G.induce {v}ᶜ).induce {u}ᶜ)) ∧
        (b ≠ v ∨ ∃ z : ({v}ᶜ : Set V), ¬ G.Adj z v ∧
          (G.induce {v}ᶜ).degree z = (G.induce {v}ᶜ).degree u ∧
          Nonempty (((G.induce {v}ᶜ).induce {z}ᶜ) ≃g ((G.induce {v}ᶜ).induce {u}ᶜ)) ∧
          ¬ ∀ i j, (G.induce {v}ᶜ).Adj (Equiv.swap u z i) (Equiv.swap u z j) ↔
            (G.induce {v}ᶜ).Adj i j)) := by
  obtain ⟨Q,hrow,hs,_,hp⟩ := balanced_marking hV G H h hn
  intro v
  obtain ⟨u,_,_,hu,hq,_⟩ := hrow v
  let X := Σ a : V, ({a}ᶜ : Set V)
  let K := (G.induce {v}ᶜ).induce {u}ᶜ
  let C (x : X) := G.degree x.1 = G.degree v ∧
    (G.induce {x.1}ᶜ).degree x.2 = (G.induce {v}ᶜ).degree u ∧
    Nonempty (((G.induce {x.1}ᶜ).induce {x.2}ᶜ) ≃g K)
  have he := hp _ K (G.degree v) ((G.induce {v}ᶜ).degree u)
  obtain ⟨⟨b,w⟩,⟨hb,hw,hiso⟩,h₁,h₂⟩ :=
    opposite C (fun x => G.Adj x.2.val x.1) (fun x => Q x.1 x.2)
      he ⟨v,u⟩ ⟨rfl,rfl,⟨SimpleGraph.Iso.refl⟩⟩ hu hq
  refine ⟨u,b,w,hu,h₂,hb,hw,hiso,?_⟩
  by_cases e : b = v
  · subst b
    exact Or.inr ⟨w,h₂,hw,hiso,hs v u w hu hq h₂ h₁⟩
  · exact Or.inl e

/-- A unique vertex degree suffices if in its card all potentially
ambiguous pairs with isomorphic deletions can be exchanged while
fixing the rest of the card. -/
theorem reconstruct_unique {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Hypomorphic G H) (v : V)
    (hd : ∀ b : V, G.degree b = G.degree v → b = v)
    (ht : ∀ u z : ({v}ᶜ : Set V), G.Adj u v → ¬ G.Adj z v →
      (G.induce {v}ᶜ).degree z = (G.induce {v}ᶜ).degree u →
      Nonempty (((G.induce {v}ᶜ).induce {z}ᶜ) ≃g ((G.induce {v}ᶜ).induce {u}ᶜ)) →
      ∀ i j, (G.induce {v}ᶜ).Adj (Equiv.swap u z i) (Equiv.swap u z j) ↔
        (G.induce {v}ᶜ).Adj i j) : Nonempty (G ≃g H) := by
  by_contra hn
  obtain ⟨u,b,_,hu,_,hb,_,_,he⟩ := partners hV G H h hn v
  obtain ⟨z,hz,hd',hk,hs⟩ := he.resolve_left (not_not.mpr (hd b hb))
  exact hs (ht u z hu hz hd' hk)

/-- Internal ambiguities at every vertex. Even after excluding
transpositions, the two possible second deletions give isomorphic graphs. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      3 ≤ (Finset.univ.image (fun v : V => G.degree v)).card →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        let K := G.induce {v}ᶜ
        K.degree u = K.degree w ∧ G.Adj u v ∧ ¬ G.Adj w v ∧
        Nonempty (K.induce {u}ᶜ ≃g K.induce {w}ᶜ) ∧
        ¬ ∀ i j, K.Adj (Equiv.swap u w i) (Equiv.swap u w j) ↔ K.Adj i j) → Nonempty (G ≃g H)

/-- Some card has no such internal ambiguity. Two distinct first
vertices with the same degree must then give a common two-deletion
graph with opposite incidences. In addition G must admit a simultaneous
change of markings preserving both families of counts. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
      G.Connected → Gᶜ.Connected → Hypomorphic G H →
      3 ≤ (Finset.univ.image (fun v : V => G.degree v)).card →
      ¬ (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        let K := G.induce {v}ᶜ
        K.degree u = K.degree w ∧ G.Adj u v ∧ ¬ G.Adj w v ∧
        Nonempty (K.induce {u}ᶜ ≃g K.induce {w}ᶜ) ∧
        ¬ ∀ i j, K.Adj (Equiv.swap u w i) (Equiv.swap u w j) ↔ K.Adj i j) →
      (∃ (v b : V) (u : ({v}ᶜ : Set V)) (w : ({b}ᶜ : Set V)), b ≠ v ∧
        G.Adj u v ∧ ¬ G.Adj w b ∧ G.degree b = G.degree v ∧
        (G.induce {b}ᶜ).degree w = (G.induce {v}ᶜ).degree u ∧
        Nonempty (((G.induce {b}ᶜ).induce {w}ᶜ) ≃g ((G.induce {v}ᶜ).induce {u}ᶜ))) →
      (∃ Q : ∀ v : V, ({v}ᶜ : Set V) → Prop,
        (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
          (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ Q v u ∧ ¬ G.Adj w v ∧ Q v w) ∧
        (∀ (v : V) (u w : ({v}ᶜ : Set V)),
          G.Adj u v → ¬ Q v u → ¬ G.Adj w v → Q v w →
          ¬ ∀ i j, (G.induce {v}ᶜ).Adj (Equiv.swap u w i) (Equiv.swap u w j) ↔
            (G.induce {v}ᶜ).Adj i j) ∧
        (∀ (v : V) (e : ℕ),
          #{x : ({v}ᶜ : Set V) | (G.induce {v}ᶜ).degree x = e ∧ G.Adj x v} =
          #{x : ({v}ᶜ : Set V) | (G.induce {v}ᶜ).degree x = e ∧ Q v x}) ∧
        (∀ (Z : Type) (K : SimpleGraph Z) (d e : ℕ),
          let C (x : Σ v : V, ({v}ᶜ : Set V)) :=
            G.degree x.1 = d ∧ (G.induce {x.1}ᶜ).degree x.2 = e ∧
            Nonempty (((G.induce {x.1}ᶜ).induce {x.2}ᶜ) ≃g K);
          #{x : (Σ v : V, ({v}ᶜ : Set V)) | C x ∧ G.Adj x.2.val x.1} =
          #{x : (Σ v : V, ({v}ᶜ : Set V)) | C x ∧ Q x.1 x.2})) → Nonempty (G ≃g H)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1.H2 := by
  intro h₁ h₂ V W _ _ hV G H hirr hg hgc h _ hdeg
  by_contra hn
  have hlocal : ¬
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        let K := G.induce {v}ᶜ
        K.degree u = K.degree w ∧ G.Adj u v ∧ ¬ G.Adj w v ∧
        Nonempty (K.induce {u}ᶜ ≃g K.induce {w}ᶜ) ∧
        ¬ ∀ i j, K.Adj (Equiv.swap u w i) (Equiv.swap u w j) ↔ K.Adj i j) := fun hs => hn (h₁ hV G H hirr hg hgc h hdeg hs)
  refine hn (h₂ hV G H hirr hg hgc h hdeg hlocal ?_ (balanced_marking hV G H h hn))
  by_contra hnone
  apply hlocal
  intro v
  obtain ⟨u,b,w,hu,hw,hb,hd,hiso,hcases⟩ := partners hV G H h hn v
  rcases hcases with hne | ⟨z,hz,he,⟨f⟩,hs⟩
  · exact (hnone ⟨v,b,u,w,hne,hu,hw,hb,hd,hiso⟩).elim
  · exact ⟨u,z,he.symm,hu,hz,⟨f.symm⟩,hs⟩

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H2_R1

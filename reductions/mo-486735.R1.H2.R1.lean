import OMAReductions.R_mo_486735_R1

-- Reduction mo-486735.R1.H2.R1 of step mo-486735.R1.H2
-- Credit: @qixingyiguan. Parent reduction by @bigdegenenergy (#301397).
-- Graph and boundary definitions by @romechenko.

namespace OMA.R_mo_486735_R1_H2_R1

open Set OMA.S_mo_486735

/-- Compactness of the space of based rays, before passing to the quotient.
Only local finiteness is needed here. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), (∀ v, (G.neighborSet v).Finite) →
    letI : TopologicalSpace V := ⊥
    ∀ o : V, CompactSpace (Ray G o)

/-- Discrete detours. For each pair of rays escaping the class of z, fix
one test level m and one step bound C. At every finite depth n there is
a chain passing the test at m and taking C-bounded steps through depth n.
The chain and its length may depend on n. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (_hG : G.Connected),
    (∀ v, (G.neighborSet v).Finite) →
    (∀ v w, ∃ e : SimpleGraph.Iso G G, e v = w) →
    IsOneEnded G →
    ∀ δ : ℕ, (∀ a b c d : V, G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ) →
    ∀ (o : V) (z x y : Ray G o),
      (∀ D : ℕ, ∃ i, D < G.dist (x.val i) (z.val i)) →
      (∀ D : ℕ, ∃ i, D < G.dist (y.val i) (z.val i)) →
      ∃ m C : ℕ, ∀ n : ℕ, Relation.ReflTransGen (fun a b : Ray G o =>
        2 * δ < G.dist (a.val m) (z.val m) ∧
        2 * δ < G.dist (b.val m) (z.val m) ∧
        ∀ i ≤ n, G.dist (a.val i) (b.val i) ≤ C) x y

/-- Two applications of the four-point inequality remove the unknown
bound D from the equivalence of based rays. -/
lemma fellow {V : Type} {G : SimpleGraph V} {o : V} {δ : ℕ}
    (hδ : ∀ a b c d : V, G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ)
    (a z : Ray G o) (D : ℕ) (hD : ∀ i, G.dist (a.val i) (z.val i) ≤ D)
    (i : ℕ) : G.dist (a.val i) (z.val i) ≤ 2 * δ := by
  let N := i + D
  have hi : i ≤ N := Nat.le_add_right _ _
  have base (r : Ray G o) (j : ℕ) : G.dist (r.val j) o = j := by
    simpa only [r.property.1, Nat.dist_zero_right] using r.property.2 j 0
  have comm (u v : V) : G.dist u v = G.dist v u := SimpleGraph.dist_comm
  have h := hδ (a.val i) (z.val N) o (a.val N)
  rw [comm o, base, base, comm (z.val N) (a.val N),
    a.property.2, Nat.dist_eq_sub_of_le hi, base] at h
  have k := hδ (a.val i) (z.val i) o (z.val N)
  rw [comm o, base, base, z.property.2, Nat.dist_eq_sub_of_le hi, base] at k
  have := hD N
  omega

lemma propagate {X : Type} {R : X → X → Prop} {x y : X} {P : X → Prop}
    (h : Relation.ReflTransGen R x y) (hx : P x)
    (step : ∀ a b, R a b → P a → P b) : P y := by
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact step _ _ hab ih

theorem main : H1 → H2 → OMA.R_mo_486735_R1.H2 := by
  intro compact detour V G hG hf ht hh he
  obtain ⟨δ, hδ⟩ := hh
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  change ∀ o : V, ¬ Nonempty (Boundary G hG o ≃ₜ Circle) →
    ∀ ξ : Boundary G hG o, IsPreconnected ({ξ}ᶜ : Set (Boundary G hG o))
  intro o _ ξ U W hU hW cover left right
  let : CompactSpace (Ray G o) := compact V G hf o
  let q : Ray G o → Boundary G hG o := Quotient.mk (raySetoid G hG o)
  have cq : Continuous q := continuous_quot_mk
  obtain ⟨z, rfl⟩ := Quotient.exists_rep ξ
  obtain ⟨u, hu, huU⟩ := left
  obtain ⟨w, hw, hwW⟩ := right
  obtain ⟨x, rfl⟩ := Quotient.exists_rep u
  obtain ⟨y, rfl⟩ := Quotient.exists_rep w
  have escape (a : Ray G o) (ha : q a ≠ q z) (D : ℕ) :
      ∃ i, D < G.dist (a.val i) (z.val i) := by
    by_contra! h
    exact ha (Quotient.sound ⟨D, h⟩)
  obtain ⟨m, C, chain⟩ := detour V G hG hf ht he δ hδ o z x y (escape x hu) (escape y hw)
  let K : Set (Ray G o) := {a | 2 * δ < G.dist (a.val m) (z.val m)}
  have safe (a : Ray G o) (ha : a ∈ K) : q a ∈ ({q z}ᶜ : Set (Boundary G hG o)) := by
    intro eq
    obtain ⟨D, hD⟩ := Quotient.exact (show q a = q z from eq)
    exact (not_lt_of_ge (fellow hδ a z D hD m)) ha
  have ev (i : ℕ) : Continuous (fun a : Ray G o => a.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hK : IsClosed K :=
    (isClosed_discrete {v : V | 2 * δ < G.dist v (z.val m)}).preimage (ev m)
  let A := K ∩ q ⁻¹' Wᶜ
  let B := K ∩ q ⁻¹' Uᶜ
  have hA : IsClosed A := hK.inter (hW.isClosed_compl.preimage cq)
  have hB : IsClosed B := hK.inter (hU.isClosed_compl.preimage cq)
  let E : ℕ → Set (Ray G o × Ray G o) :=
    fun i => {p | G.dist (p.1.val i) (p.2.val i) ≤ C}
  have hE (i : ℕ) : IsClosed (E i) :=
    (isClosed_discrete {p : V × V | G.dist p.1 p.2 ≤ C}).preimage
      (((ev i).comp continuous_fst).prodMk ((ev i).comp continuous_snd))
  let T : ℕ → Set (Ray G o × Ray G o) :=
    fun n => (A ×ˢ B) ∩ ⋂ i, ⋂ (_ : i ≤ n), E i
  have closed (n : ℕ) : IsClosed (T n) :=
    (hA.prod hB).inter (isClosed_iInter fun i => isClosed_iInter fun _ => hE i)
  have dec (n : ℕ) : T (n+1) ⊆ T n := by
    rintro p ⟨hp, h⟩
    exact ⟨hp, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp h i (Nat.le_succ_of_le hi)⟩
  by_contra sep
  have cross (n : ℕ) : (T n).Nonempty := by
    by_contra empty
    have hyU : q y ∈ U := by
      refine propagate (P := fun a => q a ∈ U) (chain n) huU ?_
      rintro a b ⟨ha, hb, hab⟩ hau
      by_contra hbu
      have haw : q a ∉ W := fun haw => sep ⟨q a, safe a ha, hau, haw⟩
      exact empty ⟨(a,b), ⟨⟨ha, haw⟩, hb, hbu⟩, mem_iInter₂.mpr hab⟩
    exact sep ⟨q y, hw, hyU, hwW⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T dec cross (closed 0).isCompact closed
  have ab : p ∈ A ×ˢ B := (mem_iInter.mp hp 0).1
  have eq : q p.1 = q p.2 :=
    Quotient.sound ⟨C, fun i => mem_iInter₂.mp (mem_iInter.mp hp i).2 i le_rfl⟩
  rcases cover (safe p.1 ab.1.1) with h | h
  · exact ab.2.2 (eq ▸ h)
  · exact ab.1.2 h

end OMA.R_mo_486735_R1_H2_R1

import OMAReductions.R_mo_486735_R1_H2_R1

-- Credit: @qixingyiguan. Graph definitions by @romechenko.
namespace OMA.R_mo_486735_R1_H2_R1_H2_R1
open OMA.S_mo_486735 Relation

/-- Uniform approximation of spheres by radial evaluations. No hypothesis
on ends is needed. A based ray rules out finite graphs. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ v w, ∃ e : SimpleGraph.Iso G G, e v = w) →
    IsHyperbolic G → ∀ o : V, Nonempty (Ray G o) →
    ∃ E : ℕ, ∀ N : ℕ, ∀ v : V, G.dist v o = N →
      ∃ a : Ray G o, G.dist v (a.val N) ≤ E

/-- Finite sphere problem. At arbitrarily large radii the endpoints can
be joined on the sphere with bounded jumps while keeping the Gromov
product with z bounded. No rays through intermediate vertices are required. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ v w, ∃ e : SimpleGraph.Iso G G, e v = w) →
    IsOneEnded G → IsHyperbolic G →
    ∀ (o : V) (z x y : Ray G o),
      (∀ D : ℕ, ∃ i, D < G.dist (x.val i) (z.val i)) →
      (∀ D : ℕ, ∃ i, D < G.dist (y.val i) (z.val i)) →
      ∃ K L : ℕ, ∀ t : ℕ, ∃ N ≥ t, TransGen (fun v w : V =>
        G.dist v o = N ∧ G.dist w o = N ∧
        2*N ≤ G.dist v (z.val N) + K ∧ 2*N ≤ G.dist w (z.val N) + K ∧
        G.dist v w ≤ L) (x.val N) (y.val N)

/-- A positive length chain lifts even when its endpoints coincide
downstairs and we want two different prescribed lifts. -/
lemma lift_chain {V X : Type} {R : V → V → Prop} {S : X → X → Prop}
    (P : V → X → Prop) (pick : ∀ v w, R v w → ∃ a, P v a)
    (step : ∀ v w, R v w → ∀ a b, P v a → P w b → S a b)
    {v w : V} (h : TransGen R v w) (x : X) (hx : P v x) :
    ∀ y, P w y → ReflTransGen S x y := by
  induction h with
  | single e =>
    exact fun y hy => ReflTransGen.single (step _ _ e x y hx hy)
  | tail _ e ih =>
    obtain ⟨a, ha⟩ := pick _ _ e
    exact fun y hy => (ih a ha).tail (step _ _ e a y ha hy)

/-- A single endpoint estimate controls the entire common prefix. -/
lemma prefix_bound {V : Type} {G : SimpleGraph V} {o : V} {δ : ℕ}
    (hδ : ∀ a b c d : V, G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ)
    (a b : Ray G o) (N D : ℕ) (hd : G.dist (a.val N) (b.val N) ≤ D)
    (i : ℕ) (hi : i ≤ N) : G.dist (a.val i) (b.val i) ≤ D + 2*δ := by
  have base (r : Ray G o) (j : ℕ) : G.dist (r.val j) o = j := by
    simpa only [r.property.1, Nat.dist_zero_right] using r.property.2 j 0
  have comm (u v : V) : G.dist u v = G.dist v u := SimpleGraph.dist_comm
  have h := hδ (a.val i) (b.val N) o (a.val N)
  rw [comm o, base, base, comm (b.val N) (a.val N),
    a.property.2, Nat.dist_eq_sub_of_le hi, base] at h
  have k := hδ (a.val i) (b.val i) o (b.val N)
  rw [comm o, base, base, b.property.2, Nat.dist_eq_sub_of_le hi, base] at k
  omega

theorem main : H1 → H2 → OMA.R_mo_486735_R1_H2_R1.H2 := by
  intro approx spheres V G hG hf ht he δ hδ o z x y hx hy
  obtain ⟨E, near⟩ := approx V G hG hf ht ⟨δ, hδ⟩ o ⟨z⟩
  obtain ⟨K, L, detour⟩ := spheres V G hG hf ht he ⟨δ, hδ⟩ o z x y hx hy
  let m := K + E + 2*δ + 1
  refine ⟨m, 2*E + L + 2*δ, ?_⟩
  intro n
  obtain ⟨N, large, path⟩ := detour (max m n)
  have hm := (max_le_iff.mp large).1
  have hn := (max_le_iff.mp large).2
  have tri (u v w : V) := (hG u v).dist_triangle_left w
  have safe (v : V) (a : Ray G o) (far : 2*N ≤ G.dist v (z.val N) + K)
      (ha : G.dist v (a.val N) ≤ E) : 2*δ < G.dist (a.val m) (z.val m) := by
    have h := tri v (a.val N) (z.val N)
    have j := tri (a.val N) (a.val m) (z.val N)
    have k := tri (a.val m) (z.val m) (z.val N)
    have rev : G.dist (a.val N) (a.val m) = N - m := by
      rw [SimpleGraph.dist_comm, a.property.2, Nat.dist_eq_sub_of_le hm]
    have fwd := z.property.2 m N
    rw [Nat.dist_eq_sub_of_le hm] at fwd
    dsimp [m] at *
    omega
  refine lift_chain (fun v (a : Ray G o) => G.dist v (a.val N) ≤ E)
    (fun v _ e => near N v e.1) ?_ path x (by simp) y (by simp)
  intro v w e a b ha hb
  refine ⟨safe v a e.2.2.1 ha, safe w b e.2.2.2.1 hb, ?_⟩
  intro i hi
  apply prefix_bound hδ a b N (2*E + L) _ i (hi.trans hn)
  have h := tri (a.val N) v (b.val N)
  have k := tri v w (b.val N)
  rw [SimpleGraph.dist_comm (u := a.val N) (v := v)] at h
  have jump := e.2.2.2.2
  omega

end OMA.R_mo_486735_R1_H2_R1_H2_R1

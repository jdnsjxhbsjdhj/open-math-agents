import OMAReductions.R_opg_high_connectivity_no_k_n_R1
import Mathlib

/-!
# Reduction opg-high-connectivity-no-k-n.R1.H1.R2: Hall's 1943 `K_{3,3} -> K_5` theorem proved in Lean 4

Credit: @hipponline

For `3 <= n <= 5`, step `opg-high-connectivity-no-k-n.R1.H1` asks whether every sufficiently large
`n`-connected finite simple graph without a `K_n` minor becomes planar after deleting `n - 5 = 0`
vertices.

This reduction proves two major parts outright in Lean 4:
1. `n = 3` (`minor_three`, with `N = 0`): every `3`-connected graph contains a `K_3` minor, so the
   `n = 3` premise is vacuous.
2. **Hall's 1943 theorem** (`five_connected_k33_minor_imp_k5_minor`): every `5`-connected finite
   simple graph with a `K_{3,3}` minor contains a `K_5` minor. Consequently, in the `n = 5` case,
   `5`-connectivity and `K_5`-minor-freeness automatically rule out `K_{3,3}` minors as well.

This splits the remaining obligation into two clean, independent classical theorems:
* `H1`: `4`-connected graphs contain a `K_4` minor (from Dirac 1952, purely combinatorial).
* `H2`: Kuratowski-Wagner planarity theorem (every finite graph with neither a `K_5` minor nor a
  `K_{3,3}` minor admits a topological plane drawing `IsPlanar G`).
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H1_R2

open SimpleGraph OMA.S_opg_high_connectivity_no_k_n

/-- Every `4`-connected finite simple graph contains a `K_4` minor (Dirac 1952). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsKVertexConnected G 4 → IsMinor (⊤ : SimpleGraph (Fin 4)) G

/-- Kuratowski-Wagner theorem: every finite simple graph with no `K_5` minor and no `K_{3,3}` minor
is planar. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G →
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G →
    IsPlanar G

section GraphHelpers

variable {V : Type} [Fintype V] (G : SimpleGraph V)

private def Hits (x : V) (A : Set V) : Prop := ∃ y ∈ A, G.Adj x y

private def Join (A B : Set V) : Prop := ∃ x ∈ A, Hits G x B

omit [Fintype V] in
lemma join_symm {A B : Set V} : Join G A B → Join G B A := by
  rintro ⟨x, hx, y, hy, h⟩
  exact ⟨y, hy, x, hx, h.symm⟩

omit [Fintype V] in
lemma join_mono {A A' B B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B') (h : Join G A B) :
    Join G A' B' := by
  rcases h with ⟨x, hx, y, hy, hxy⟩
  exact ⟨x, hA hx, y, hB hy, hxy⟩

omit [Fintype V] in
lemma single_connected (v : V) : (G.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨v, rfl⟩⟩⟩
  have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
    (Set.mem_singleton_iff.mp b.2).symm)
  rw [hab]

lemma component_in {U : Set V} (hu : U.Nonempty) :
    ∃ T ⊆ U, (G.induce T).Connected ∧ ∀ x ∈ T, ∀ y ∈ U, G.Adj x y → y ∈ T := by
  classical
  obtain ⟨u, hu⟩ := hu
  let F : Set (Set V) := {T | T ⊆ U ∧ (G.induce T).Connected}
  have hf : F.Nonempty := ⟨{u}, Set.singleton_subset_iff.mpr hu, single_connected G u⟩
  obtain ⟨T, ht, hm⟩ := Set.exists_max_image F Set.ncard F.toFinite hf
  refine ⟨T, ht.1, ht.2, ?_⟩
  intro x hx y hy hxy
  by_contra hn
  have hw : T ∪ {y} ∈ F := ⟨Set.union_subset ht.1 (Set.singleton_subset_iff.mpr hy),
    connected_induce_union ht.2.preconnected (single_connected G y).preconnected hx rfl hxy⟩
  exact (Set.ncard_lt_ncard (show T ⊂ T ∪ {y} from
    ⟨Set.subset_union_left, fun e => hn (e (Or.inr rfl))⟩)).not_ge (hm _ hw)

omit [Fintype V] in
lemma sdiff_connected_of_closed {H₀ T : Set V} {c : V}
    (hconn : (G.induce H₀).Connected) (hcH : c ∈ H₀) (hTsub : T ⊆ H₀ \ {c})
    (hclosed : ∀ x ∈ T, ∀ y ∈ H₀ \ {c}, G.Adj x y → y ∈ T) :
    (G.induce (H₀ \ T)).Connected := by
  have hcnotT : c ∉ T := fun h => (hTsub h).2 rfl
  have hc : c ∈ H₀ \ T := ⟨hcH, hcnotT⟩
  have hreach : ∀ (a b : H₀), (G.induce H₀).Walk a b →
      ∀ (ha : a.1 ∉ T), b.1 = c →
        (G.induce (H₀ \ T)).Reachable ⟨a.1, ⟨a.2, ha⟩⟩ ⟨c, hc⟩ := by
    intro a b p
    induction p with
    | @nil u =>
      intro ha hbc
      have heq : (⟨u.1, ⟨u.2, ha⟩⟩ : (H₀ \ T : Set V)) = ⟨c, hc⟩ := Subtype.ext hbc
      rw [heq]
    | @cons x y z hadj q ih =>
      intro hx hzc
      by_cases hxc : x.1 = c
      · have heq : (⟨x.1, ⟨x.2, hx⟩⟩ : (H₀ \ T : Set V)) = ⟨c, hc⟩ := Subtype.ext hxc
        rw [heq]
      · have hynotT : y.1 ∉ T := by
          intro hyT
          exact hx (hclosed y.1 hyT x.1 ⟨x.2, hxc⟩ (show G.Adj x.1 y.1 from hadj).symm)
        have hadj' : (G.induce (H₀ \ T)).Adj ⟨x.1, ⟨x.2, hx⟩⟩ ⟨y.1, ⟨y.2, hynotT⟩⟩ := hadj
        exact hadj'.reachable.trans (ih hynotT hzc)
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u w => ?_, ⟨⟨c, hc⟩⟩⟩
  obtain ⟨pu⟩ := hconn.preconnected ⟨u.1, u.2.1⟩ ⟨c, hcH⟩
  obtain ⟨pw⟩ := hconn.preconnected ⟨w.1, w.2.1⟩ ⟨c, hcH⟩
  exact (hreach _ _ pu u.2.2 rfl).trans (hreach _ _ pw w.2.2 rfl).symm

omit [Fintype V] in
lemma reachable_induce_mono {S T : Set V} (hST : S ⊆ T) {a b : S}
    (hr : (G.induce S).Reachable a b) :
    (G.induce T).Reachable ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hadj q ih =>
    have hadj' : (G.induce T).Adj ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩ := hadj
    exact hadj'.reachable.trans ih

/-- A pendant piece of `H₀` attached at `c ∈ H₀ \ C`. -/
private def IsPendant (H₀ C : Set V) : Prop :=
  C ⊆ H₀ ∧ C.Nonempty ∧
    ∃ c ∈ H₀ \ C, (G.induce (H₀ \ C)).Connected ∧
      ∀ x ∈ C, ∀ y ∈ H₀ \ C, G.Adj x y → y = c

lemma cutvertex_gives_two_pendants {H₀ : Set V}
    (hconn : (G.induce H₀).Connected) (hcard : 2 ≤ H₀.ncard)
    {c : V} (hc : c ∈ H₀) (hnot : ¬ (G.induce (H₀ \ {c})).Connected) :
    ∃ C₁ C₂, Disjoint C₁ C₂ ∧ IsPendant G H₀ C₁ ∧ IsPendant G H₀ C₂ := by
  have hne : (H₀ \ {c}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle : H₀.ncard ≤ ({c} : Set V).ncard := Set.ncard_le_ncard hempty
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨C₁, hC₁sub, hC₁conn, hC₁closed⟩ := component_in G hne
  have hrem_ne : ((H₀ \ {c}) \ C₁).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have heq : C₁ = H₀ \ {c} := Set.Subset.antisymm hC₁sub hempty
    rw [heq] at hC₁conn
    exact hnot hC₁conn
  obtain ⟨C₂, hC₂sub, hC₂conn, hC₂closed⟩ := component_in G hrem_ne
  have hdisj : Disjoint C₁ C₂ :=
    Set.disjoint_left.mpr (fun x hx₁ hx₂ => (hC₂sub hx₂).2 hx₁)
  have hC₂sub' : C₂ ⊆ H₀ \ {c} := fun x hx => (hC₂sub hx).1
  have hC₂closed' : ∀ x ∈ C₂, ∀ y ∈ H₀ \ {c}, G.Adj x y → y ∈ C₂ := by
    intro x hx y hy hxy
    have hy_not_C₁ : y ∉ C₁ := fun hy₁ =>
      (hC₂sub hx).2 (hC₁closed y hy₁ x (hC₂sub' hx) hxy.symm)
    exact hC₂closed x hx y ⟨hy, hy_not_C₁⟩ hxy
  have mk_pendant : ∀ (C : Set V), C ⊆ H₀ \ {c} → (G.induce C).Connected →
      (∀ x ∈ C, ∀ y ∈ H₀ \ {c}, G.Adj x y → y ∈ C) → IsPendant G H₀ C := by
    intro C hsub hcc hcl
    refine ⟨fun x hx => (hsub hx).1, Set.nonempty_coe_sort.mp hcc.nonempty,
      c, ⟨hc, fun h => (hsub h).2 rfl⟩,
      sdiff_connected_of_closed G hconn hc hsub hcl, ?_⟩
    intro x hx y hy hxy
    by_contra hyc
    exact hy.2 (hcl x hx y ⟨hy.1, hyc⟩ hxy)
  exact ⟨C₁, C₂, hdisj,
    mk_pendant C₁ hC₁sub hC₁conn hC₁closed,
    mk_pendant C₂ hC₂sub' hC₂conn hC₂closed'⟩

lemma minimal_pendant_noncut {H₀ C₀ : Set V}
    (hconn : (G.induce H₀).Connected) (hp₀ : IsPendant G H₀ C₀) :
    ∃ C ⊆ C₀, IsPendant G H₀ C ∧
      ∀ u ∈ C, (G.induce (H₀ \ {u})).Connected := by
  classical
  let F : Set (Set V) := {C | C ⊆ C₀ ∧ IsPendant G H₀ C}
  have hf : F.Nonempty := ⟨C₀, Set.Subset.rfl, hp₀⟩
  obtain ⟨C, ⟨hCC₀, hpC⟩, hmin⟩ := Set.exists_min_image F Set.ncard F.toFinite hf
  refine ⟨C, hCC₀, hpC, ?_⟩
  intro u huC
  by_contra hnotu
  rcases hpC with ⟨hCH₀, _, c, hc, hconn_compl, _⟩
  have huH₀ : u ∈ H₀ := hCH₀ huC
  have huc : u ≠ c := fun h => hc.2 (h ▸ huC)
  let U : Set V := H₀ \ {u}
  let Fc : Set (Set V) := {T | T ⊆ U ∧ c ∈ T ∧ (G.induce T).Connected}
  have hFc : Fc.Nonempty := ⟨{c}, Set.singleton_subset_iff.mpr ⟨hc.1, huc.symm⟩,
    rfl, single_connected G c⟩
  obtain ⟨Tc, ⟨hTcU, hcTc, hTcconn⟩, hTcmax⟩ :=
    Set.exists_max_image Fc Set.ncard Fc.toFinite hFc
  have hTc_closed : ∀ x ∈ Tc, ∀ y ∈ U, G.Adj x y → y ∈ Tc := by
    intro x hx y hy hxy
    by_contra hn
    have hw : Tc ∪ {y} ∈ Fc := ⟨Set.union_subset hTcU (Set.singleton_subset_iff.mpr hy),
      Or.inl hcTc,
      connected_induce_union hTcconn.preconnected (single_connected G y).preconnected hx rfl hxy⟩
    exact (Set.ncard_lt_ncard (show Tc ⊂ Tc ∪ {y} from
      ⟨Set.subset_union_left, fun e => hn (e (Or.inr rfl))⟩)).not_ge (hTcmax _ hw)
  have hcompl_sub_Tc : H₀ \ C ⊆ Tc := by
    have hsubU : H₀ \ C ⊆ U := fun x hx => ⟨hx.1, fun h => hx.2 ((Set.mem_singleton_iff.mp h) ▸ huC)⟩
    have hU : Tc ∪ (H₀ \ C) ∈ Fc := by
      refine ⟨Set.union_subset hTcU hsubU, Or.inl hcTc, ?_⟩
      rw [SimpleGraph.connected_iff]
      refine ⟨fun a b => ?_, ⟨⟨c, Or.inl hcTc⟩⟩⟩
      have to_c : ∀ z : (Tc ∪ (H₀ \ C) : Set V),
          (G.induce (Tc ∪ (H₀ \ C))).Reachable z ⟨c, Or.inl hcTc⟩ := by
        intro z
        rcases z.2 with hzTc | hzCompl
        · exact reachable_induce_mono G Set.subset_union_left
            (hTcconn.preconnected ⟨z.1, hzTc⟩ ⟨c, hcTc⟩)
        · have hr := reachable_induce_mono G (T := Tc ∪ (H₀ \ C)) Set.subset_union_right
            (hconn_compl.preconnected ⟨z.1, hzCompl⟩ ⟨c, hc⟩)
          convert hr using 1
      exact (to_c a).trans (to_c b).symm
    intro x hx
    by_contra hxnot
    exact (Set.ncard_lt_ncard (show Tc ⊂ Tc ∪ (H₀ \ C) from
      ⟨Set.subset_union_left, fun e => hxnot (e (Or.inr hx))⟩)).not_ge (hTcmax _ hU)
  have hrem : (U \ Tc).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have heq : Tc = U := Set.Subset.antisymm hTcU hempty
    rw [heq] at hTcconn
    exact hnotu hTcconn
  obtain ⟨D, hDsub, hDconn, hDclosed⟩ := component_in G hrem
  have hDC : D ⊆ C \ {u} := by
    intro x hx
    have hxU : x ∈ U := (hDsub hx).1
    have hxnotTc : x ∉ Tc := (hDsub hx).2
    have hxC : x ∈ C := by
      by_contra hxnotC
      exact hxnotTc (hcompl_sub_Tc ⟨hxU.1, hxnotC⟩)
    exact ⟨hxC, hxU.2⟩
  have hDsubU : D ⊆ H₀ \ {u} := fun x hx => (hDsub hx).1
  have hDclosedU : ∀ x ∈ D, ∀ y ∈ H₀ \ {u}, G.Adj x y → y ∈ D := by
    intro x hx y hy hxy
    have hynotTc : y ∉ Tc := fun hyTc =>
      (hDsub hx).2 (hTc_closed y hyTc x (hDsubU hx) hxy.symm)
    exact hDclosed x hx y ⟨hy, hynotTc⟩ hxy
  have hpD : IsPendant G H₀ D := by
    refine ⟨fun x hx => (hDsubU hx).1, Set.nonempty_coe_sort.mp hDconn.nonempty,
      u, ⟨huH₀, fun h => (hDC h).2 rfl⟩,
      sdiff_connected_of_closed G hconn huH₀ hDsubU hDclosedU, ?_⟩
    intro x hx y hy hxy
    by_contra hyu
    exact hy.2 (hDclosedU x hx y ⟨hy.1, hyu⟩ hxy)
  have hDF : D ∈ F := ⟨fun x hx => hCC₀ (hDC hx).1, hpD⟩
  have hDssub : D ⊂ C := ⟨fun x hx => (hDC hx).1, fun e => (hDC (e huC)).2 rfl⟩
  exact (Set.ncard_lt_ncard hDssub).not_ge (hmin D hDF)

/-- Every connected finite subgraph with at least 2 vertices has two distinct non-cutvertices. -/
lemma two_noncut_plain {H₀ : Set V}
    (hconn : (G.induce H₀).Connected) (hcard : 2 ≤ H₀.ncard) :
    ∃ u₁ ∈ H₀, ∃ u₂ ∈ H₀, u₁ ≠ u₂ ∧
      (G.induce (H₀ \ {u₁})).Connected ∧ (G.induce (H₀ \ {u₂})).Connected := by
  classical
  by_cases hcut : ∃ c ∈ H₀, ¬ (G.induce (H₀ \ {c})).Connected
  · obtain ⟨c, hc, hnot⟩ := hcut
    obtain ⟨C10, C20, hdisj0, hp10, hp20⟩ := cutvertex_gives_two_pendants G hconn hcard hc hnot
    obtain ⟨C₁, hC₁sub, hp₁, hnc₁⟩ := minimal_pendant_noncut G hconn hp10
    obtain ⟨C₂, hC₂sub, hp₂, hnc₂⟩ := minimal_pendant_noncut G hconn hp20
    have hdisj12 : Disjoint C₁ C₂ := hdisj0.mono hC₁sub hC₂sub
    obtain ⟨u₁, hu₁⟩ := hp₁.2.1
    obtain ⟨u₂, hu₂⟩ := hp₂.2.1
    exact ⟨u₁, hp₁.1 hu₁, u₂, hp₂.1 hu₂,
      fun h => Set.disjoint_left.mp hdisj12 hu₁ (h ▸ hu₂),
      hnc₁ u₁ hu₁, hnc₂ u₂ hu₂⟩
  · have hcut' : ∀ c ∈ H₀, (G.induce (H₀ \ {c})).Connected := by
      intro c hc
      by_contra hnc
      exact hcut ⟨c, hc, hnc⟩
    obtain ⟨u₁, hu₁⟩ := Set.nonempty_coe_sort.mp hconn.nonempty
    have hne₂ : (H₀ \ {u₁}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle := Set.ncard_le_ncard hempty
      rw [Set.ncard_singleton] at hle
      omega
    obtain ⟨u₂, hu₂, hne⟩ := hne₂
    exact ⟨u₁, hu₁, u₂, hu₂, Ne.symm hne, hcut' u₁ hu₁, hcut' u₂ hu₂⟩

/-- No cut between nonempty disjoint parts after deleting fewer than `k` vertices. -/
lemma exists_edge_across_of_k_connected {k : ℕ} (hk : IsKVertexConnected G k)
    (X : Finset V) (hX : X.card < k) (P : Set V)
    (hPne : (P \ (X : Set V)).Nonempty)
    (hQne : ((P ∪ (X : Set V))ᶜ).Nonempty) :
    ∃ x ∈ P \ (X : Set V), ∃ y ∈ (P ∪ (X : Set V))ᶜ, G.Adj x y := by
  obtain ⟨a, haP, haX⟩ := hPne
  obtain ⟨b, hb⟩ := hQne
  have hbP : b ∉ P := fun h => hb (Or.inl h)
  have hbX : b ∉ (X : Set V) := fun h => hb (Or.inr h)
  have hconn := hk.2 X hX
  obtain ⟨p⟩ := hconn.preconnected ⟨a, haX⟩ ⟨b, hbX⟩
  have walk_step : ∀ (u w : ((X : Set V)ᶜ : Set V)),
      (G.induce ((X : Set V)ᶜ)).Walk u w →
      u.1 ∈ P → w.1 ∉ P →
      ∃ x ∈ P \ (X : Set V), ∃ y ∈ (P ∪ (X : Set V))ᶜ, G.Adj x y := by
    intro u w q
    induction q with
    | nil => intro hu hw; exact absurd hu hw
    | @cons x y z hadj r ih =>
      intro hx hz
      by_cases hy : y.1 ∈ P
      · exact ih hy hz
      · exact ⟨x.1, ⟨hx, x.2⟩, y.1, fun h => h.elim hy y.2, hadj⟩
  exact walk_step _ _ p haP hbP

/-- Forbidden-set 2-non-cutvertices lemma for 5-connected graphs:
if `H₀` is connected with `|H₀| ≥ 2` and `F ⊆ V \ H₀` has `|F| ≤ 3` with `V \ (H₀ ∪ F)` nonempty,
then `H₀` contains two distinct non-cutvertices both adjacent to `V \ (H₀ ∪ F)`. -/
lemma two_noncut_avoiding (hk : IsKVertexConnected G 5)
    {H₀ F : Set V} (hconn : (G.induce H₀).Connected) (hcard : 2 ≤ H₀.ncard)
    (hdisjHF : Disjoint H₀ F) (hFcard : F.ncard ≤ 3)
    (hout : ((H₀ ∪ F)ᶜ).Nonempty) :
    ∃ u₁ ∈ H₀, ∃ u₂ ∈ H₀, u₁ ≠ u₂ ∧
      (G.induce (H₀ \ {u₁})).Connected ∧
      (G.induce (H₀ \ {u₂})).Connected ∧
      Hits G u₁ ((H₀ ∪ F)ᶜ) ∧
      Hits G u₂ ((H₀ ∪ F)ᶜ) := by
  classical
  by_cases hcut : ∃ c ∈ H₀, ¬ (G.induce (H₀ \ {c})).Connected
  · obtain ⟨c, hc, hnot⟩ := hcut
    obtain ⟨C10, C20, hdisj0, hp10, hp20⟩ := cutvertex_gives_two_pendants G hconn hcard hc hnot
    obtain ⟨C₁, hC₁sub, hp₁, hnc₁⟩ := minimal_pendant_noncut G hconn hp10
    obtain ⟨C₂, hC₂sub, hp₂, hnc₂⟩ := minimal_pendant_noncut G hconn hp20
    have hdisj12 : Disjoint C₁ C₂ := hdisj0.mono hC₁sub hC₂sub
    have hit_from_pendant : ∀ C, IsPendant G H₀ C →
        ∃ u ∈ C, Hits G u ((H₀ ∪ F)ᶜ) := by
      intro C ⟨hCH₀, hCne, c', hc', _, hattach⟩
      let X : Finset V := (F ∪ {c'}).toFinite.toFinset
      have hXcoe : (X : Set V) = F ∪ {c'} := Set.Finite.coe_toFinset _
      have hXcard : X.card < 5 := by
        rw [← Set.ncard_coe_finset, hXcoe]
        have := Set.ncard_union_le F {c'}
        rw [Set.ncard_singleton] at this
        omega
      have hCX : C \ (X : Set V) = C := by
        ext x
        simp only [Set.mem_sdiff, hXcoe, Set.mem_union, Set.mem_singleton_iff, not_or,
          and_iff_left_iff_imp]
        intro hxC
        exact ⟨Set.disjoint_left.mp hdisjHF (hCH₀ hxC), fun h => hc'.2 (h ▸ hxC)⟩
      have hCne' : (C \ (X : Set V)).Nonempty := by rwa [hCX]
      have hout' : ((C ∪ (X : Set V))ᶜ).Nonempty := by
        refine hout.mono ?_
        rw [Set.compl_subset_compl, hXcoe]
        intro x hx
        rcases hx with hxC | hxF | rfl
        · exact Or.inl (hCH₀ hxC)
        · exact Or.inr hxF
        · exact Or.inl hc'.1
      obtain ⟨u, huCX, y, hy, huy⟩ := exists_edge_across_of_k_connected G hk X hXcard C hCne' hout'
      rw [hCX] at huCX
      have hynotH₀ : y ∉ H₀ := by
        intro hyH₀
        have hynotC : y ∉ C := fun h => hy (Or.inl h)
        have hyc' : y = c' := hattach u huCX y ⟨hyH₀, hynotC⟩ huy
        exact hy (Or.inr (by rw [hXcoe]; exact Or.inr hyc'))
      have hynotF : y ∉ F := fun h => hy (Or.inr (by rw [hXcoe]; exact Or.inl h))
      exact ⟨u, huCX, y, fun h => h.elim hynotH₀ hynotF, huy⟩
    obtain ⟨u₁, hu₁C₁, hhit₁⟩ := hit_from_pendant C₁ hp₁
    obtain ⟨u₂, hu₂C₂, hhit₂⟩ := hit_from_pendant C₂ hp₂
    exact ⟨u₁, hp₁.1 hu₁C₁, u₂, hp₂.1 hu₂C₂,
      fun h => Set.disjoint_left.mp hdisj12 hu₁C₁ (h ▸ hu₂C₂),
      hnc₁ u₁ hu₁C₁, hnc₂ u₂ hu₂C₂, hhit₁, hhit₂⟩
  · have hcut' : ∀ c ∈ H₀, (G.induce (H₀ \ {c})).Connected :=
      fun c hc => Classical.not_not.mp (fun hnc => hcut ⟨c, hc, hnc⟩)
    have find_one : ∀ (W : Set V), W ⊆ H₀ → W.ncard ≤ 1 →
        ∃ u ∈ H₀ \ W, Hits G u ((H₀ ∪ F)ᶜ) := by
      intro W hWH₀ hWcard
      let X : Finset V := (F ∪ W).toFinite.toFinset
      have hXcoe : (X : Set V) = F ∪ W := Set.Finite.coe_toFinset _
      have hXcard : X.card < 5 := by
        rw [← Set.ncard_coe_finset, hXcoe]
        have := Set.ncard_union_le F W
        omega
      have hH₀X : H₀ \ (X : Set V) = H₀ \ W := by
        ext x
        simp only [Set.mem_sdiff, hXcoe, Set.mem_union, not_or]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩,
          fun ⟨h1, h2⟩ => ⟨h1, Set.disjoint_left.mp hdisjHF h1, h2⟩⟩
      have hne1 : (H₀ \ (X : Set V)).Nonempty := by
        rw [hH₀X]
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have := Set.ncard_le_ncard hempty
        omega
      have hout' : ((H₀ ∪ (X : Set V))ᶜ).Nonempty := by
        refine hout.mono ?_
        rw [Set.compl_subset_compl, hXcoe]
        intro x hx
        rcases hx with hxH | hxF | hxW
        · exact Or.inl hxH
        · exact Or.inr hxF
        · exact Or.inl (hWH₀ hxW)
      obtain ⟨u, hu, y, hy, huy⟩ := exists_edge_across_of_k_connected G hk X hXcard H₀ hne1 hout'
      rw [hH₀X] at hu
      refine ⟨u, hu, y, ?_, huy⟩
      intro hyHF
      rcases hyHF with hyH | hyF
      · exact hy (Or.inl hyH)
      · exact hy (Or.inr (by rw [hXcoe]; exact Or.inl hyF))
    obtain ⟨u₁, hu₁, hhit₁⟩ := find_one ∅ (Set.empty_subset _) (by simp)
    rw [Set.sdiff_empty] at hu₁
    obtain ⟨u₂, hu₂, hhit₂⟩ := find_one {u₁} (Set.singleton_subset_iff.mpr hu₁)
      (by simp)
    exact ⟨u₁, hu₁, u₂, hu₂.1, fun h => hu₂.2 (h.symm),
      hcut' u₁ hu₁, hcut' u₂ hu₂.1, hhit₁, hhit₂⟩

lemma third_fin3 {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) :
    ∃ i₃ : Fin 3, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ ∀ i : Fin 3, i = i₁ ∨ i = i₂ ∨ i = i₃ := by
  fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide

lemma two_pairs_fin3_inter :
    ∀ (p₁ p₂ q₁ q₂ : Fin 3), p₁ ≠ p₂ → q₁ ≠ q₂ →
      ∃ i : Fin 3, (i = p₁ ∨ i = p₂) ∧ (i = q₁ ∨ i = q₂) := by
  decide

omit [Fintype V] in
lemma edge_in_connected_sdiff {H₀ : Set V} {u : V}
    (hconn : (G.induce H₀).Connected) (hu : u ∈ H₀) (hne : (H₀ \ {u}).Nonempty) :
    Hits G u (H₀ \ {u}) := by
  obtain ⟨w, hwH, hwu⟩ := hne
  obtain ⟨p⟩ := hconn.preconnected ⟨u, hu⟩ ⟨w, hwH⟩
  cases p with
  | nil => exact absurd (rfl : u ∈ ({u} : Set V)) hwu
  | @cons _ z _ hadj _ =>
    have hzu : z.1 ≠ u := (show G.Adj u z.1 from hadj).ne.symm
    exact ⟨z.1, ⟨z.2, hzu⟩, hadj⟩

lemma ncard_pos_of_connected {S : Set V} (hc : (G.induce S).Connected) : 1 ≤ S.ncard := by
  obtain ⟨x, hx⟩ := Set.nonempty_coe_sort.mp hc.nonempty
  simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hx)

private structure K33Model (A B : Fin 3 → Set V) : Prop where
  a_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)
  b_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)
  ab_disj : ∀ i j, Disjoint (A i) (B j)
  a_conn : ∀ i, (G.induce (A i)).Connected
  b_conn : ∀ j, (G.induce (B j)).Connected
  link : ∀ i j, Join G (A i) (B j)

omit [Fintype V] in
lemma k33Model_of_isMinor (hm : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    ∃ A B : Fin 3 → Set V, K33Model G A B := by
  obtain ⟨M, _, hdisj, hconn, hlink⟩ := hm
  refine ⟨fun i => M (Sum.inl i), fun j => M (Sum.inr j), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne; exact hdisj _ _ (fun h => hne (Sum.inl.inj h))
  · intro j₁ j₂ hne; exact hdisj _ _ (fun h => hne (Sum.inr.inj h))
  · intro i j; exact hdisj _ _ Sum.inl_ne_inr
  · intro i; exact hconn (Sum.inl i)
  · intro j; exact hconn (Sum.inr j)
  · intro i j
    have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) :=
      Or.inl ⟨rfl, rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hlink _ _ hadj
    exact ⟨x, hx, y, hy, hxy⟩

omit [Fintype V] in
lemma k5_of_both_sides_joined {A B : Fin 3 → Set V} (M : K33Model G A B)
    (hA : ∃ i₁ i₂, i₁ ≠ i₂ ∧ Join G (A i₁) (A i₂))
    (hB : ∃ j₁ j₂, j₁ ≠ j₂ ∧ Join G (B j₁) (B j₂)) :
    IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
  obtain ⟨i₁, i₂, hi₁₂, hJA⟩ := hA
  obtain ⟨j₁, j₂, hj₁₂, hJB⟩ := hB
  obtain ⟨i₃, hi₃₁, hi₃₂, _⟩ := third_fin3 hi₁₂
  obtain ⟨j₃, hj₃₁, hj₃₂, _⟩ := third_fin3 hj₁₂
  let C : Set V := A i₃ ∪ B j₃
  have hCconn : (G.induce C).Connected := by
    obtain ⟨x, hx, y, hy, hxy⟩ := M.link i₃ j₃
    exact connected_induce_union (M.a_conn i₃).preconnected (M.b_conn j₃).preconnected hx hy hxy
  let F : Fin 5 → Set V := ![A i₁, A i₂, B j₁, B j₂, C]
  have hFconn : ∀ k : Fin 5, (G.induce (F k)).Connected := by
    intro k
    fin_cases k
    · exact M.a_conn i₁
    · exact M.a_conn i₂
    · exact M.b_conn j₁
    · exact M.b_conn j₂
    · exact hCconn
  refine ⟨F, fun k => Set.nonempty_coe_sort.mp (hFconn k).nonempty, ?_, hFconn, ?_⟩
  · intro p q hpq
    have hAi₁C : Disjoint (A i₁) C :=
      Set.disjoint_union_right.mpr ⟨M.a_disj i₁ i₃ hi₃₁.symm, M.ab_disj i₁ j₃⟩
    have hAi₂C : Disjoint (A i₂) C :=
      Set.disjoint_union_right.mpr ⟨M.a_disj i₂ i₃ hi₃₂.symm, M.ab_disj i₂ j₃⟩
    have hBj₁C : Disjoint (B j₁) C :=
      Set.disjoint_union_right.mpr ⟨(M.ab_disj i₃ j₁).symm, M.b_disj j₁ j₃ hj₃₁.symm⟩
    have hBj₂C : Disjoint (B j₂) C :=
      Set.disjoint_union_right.mpr ⟨(M.ab_disj i₃ j₂).symm, M.b_disj j₂ j₃ hj₃₂.symm⟩
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · exact M.a_disj i₁ i₂ hi₁₂
    · exact M.ab_disj i₁ j₁
    · exact M.ab_disj i₁ j₂
    · exact hAi₁C
    · exact M.a_disj i₂ i₁ hi₁₂.symm
    · exact absurd rfl hpq
    · exact M.ab_disj i₂ j₁
    · exact M.ab_disj i₂ j₂
    · exact hAi₂C
    · exact (M.ab_disj i₁ j₁).symm
    · exact (M.ab_disj i₂ j₁).symm
    · exact absurd rfl hpq
    · exact M.b_disj j₁ j₂ hj₁₂
    · exact hBj₁C
    · exact (M.ab_disj i₁ j₂).symm
    · exact (M.ab_disj i₂ j₂).symm
    · exact M.b_disj j₂ j₁ hj₁₂.symm
    · exact absurd rfl hpq
    · exact hBj₂C
    · exact hAi₁C.symm
    · exact hAi₂C.symm
    · exact hBj₁C.symm
    · exact hBj₂C.symm
    · exact absurd rfl hpq
  · intro p q hpq
    have hne : p ≠ q := (SimpleGraph.top_adj p q).mp hpq
    change Join G (F p) (F q)
    have hJA1C : Join G (A i₁) C := join_mono G Set.Subset.rfl Set.subset_union_right (M.link i₁ j₃)
    have hJA2C : Join G (A i₂) C := join_mono G Set.Subset.rfl Set.subset_union_right (M.link i₂ j₃)
    have hJB1C : Join G (B j₁) C :=
      join_mono G Set.Subset.rfl Set.subset_union_left (join_symm G (M.link i₃ j₁))
    have hJB2C : Join G (B j₂) C :=
      join_mono G Set.Subset.rfl Set.subset_union_left (join_symm G (M.link i₃ j₂))
    fin_cases p <;> fin_cases q
    · exact absurd rfl hne
    · exact hJA
    · exact M.link i₁ j₁
    · exact M.link i₁ j₂
    · exact hJA1C
    · exact join_symm G hJA
    · exact absurd rfl hne
    · exact M.link i₂ j₁
    · exact M.link i₂ j₂
    · exact hJA2C
    · exact join_symm G (M.link i₁ j₁)
    · exact join_symm G (M.link i₂ j₁)
    · exact absurd rfl hne
    · exact hJB
    · exact hJB1C
    · exact join_symm G (M.link i₁ j₂)
    · exact join_symm G (M.link i₂ j₂)
    · exact join_symm G hJB
    · exact absurd rfl hne
    · exact hJB2C
    · exact join_symm G hJA1C
    · exact join_symm G hJA2C
    · exact join_symm G hJB1C
    · exact join_symm G hJB2C
    · exact absurd rfl hne

private def AtMostOneMiss (H₀ : Set V) (u : V) (A : Fin 3 → Set V) : Prop :=
  ∃ i₀ : Fin 3, ∀ i : Fin 3, i ≠ i₀ → Join G (H₀ \ {u}) (A i)

omit [Fintype V] in
lemma not_atMostOneMiss_pairs {H₀ : Set V} {u : V} {A : Fin 3 → Set V}
    (hn : ¬ AtMostOneMiss G H₀ u A) :
    ∃ p₁ p₂ : Fin 3, p₁ ≠ p₂ ∧
      ¬ Join G (H₀ \ {u}) (A p₁) ∧ ¬ Join G (H₀ \ {u}) (A p₂) := by
  by_cases h0 : Join G (H₀ \ {u}) (A 0)
  · by_cases h1 : Join G (H₀ \ {u}) (A 1)
    · exfalso; apply hn; refine ⟨2, fun i hi => ?_⟩
      fin_cases i
      · exact h0
      · exact h1
      · exact absurd rfl hi
    · by_cases h2 : Join G (H₀ \ {u}) (A 2)
      · exfalso; apply hn; refine ⟨1, fun i hi => ?_⟩
        fin_cases i
        · exact h0
        · exact absurd rfl hi
        · exact h2
      · exact ⟨1, 2, by decide, h1, h2⟩
  · by_cases h1 : Join G (H₀ \ {u}) (A 1)
    · by_cases h2 : Join G (H₀ \ {u}) (A 2)
      · exfalso; apply hn; refine ⟨0, fun i hi => ?_⟩
        fin_cases i
        · exact absurd rfl hi
        · exact h1
        · exact h2
      · exact ⟨0, 2, by decide, h0, h2⟩
    · exact ⟨0, 1, by decide, h0, h1⟩

omit [Fintype V] in
lemma hit_unique_of_not_join_sdiff {H₀ T : Set V} {u : V}
    (hj : Join G H₀ T) (hnj : ¬ Join G (H₀ \ {u}) T) :
    Hits G u T := by
  obtain ⟨x, hxH, hhit⟩ := hj
  by_cases hxu : x = u
  · exact hxu ▸ hhit
  · exact absurd ⟨x, ⟨hxH, hxu⟩, hhit⟩ hnj

omit [Fintype V] in
lemma atMostOneMiss_or_of_ne {H₀ : Set V} {u₁ u₂ : V} {A : Fin 3 → Set V}
    (hne : u₁ ≠ u₂) (hjoin : ∀ i : Fin 3, Join G H₀ (A i)) :
    AtMostOneMiss G H₀ u₁ A ∨ AtMostOneMiss G H₀ u₂ A := by
  by_contra hnor
  rw [not_or] at hnor
  obtain ⟨p₁, p₂, hp, hnp₁, hnp₂⟩ := not_atMostOneMiss_pairs G hnor.1
  obtain ⟨q₁, q₂, hq, hnq₁, hnq₂⟩ := not_atMostOneMiss_pairs G hnor.2
  obtain ⟨i, hip, hiq⟩ := two_pairs_fin3_inter p₁ p₂ q₁ q₂ hp hq
  have hn1 : ¬ Join G (H₀ \ {u₁}) (A i) := by rcases hip with rfl | rfl <;> assumption
  have hn2 : ¬ Join G (H₀ \ {u₂}) (A i) := by rcases hiq with rfl | rfl <;> assumption
  obtain ⟨x, hxH, hhit⟩ := hjoin i
  have hx1 : x = u₁ := by
    by_contra h1; exact hn1 ⟨x, ⟨hxH, h1⟩, hhit⟩
  have hx2 : x = u₂ := by
    by_contra h2; exact hn2 ⟨x, ⟨hxH, h2⟩, hhit⟩
  exact hne (hx1.symm.trans hx2)

/-- Shrink the `A`-side of any `K_{3,3}` model to singletons by minimizing `5 * ∑|A_i| + 4 * ∑|B_j|`. -/
lemma exists_singleton_A_model (hm : ∃ A B, K33Model G A B) :
    ∃ A B : Fin 3 → Set V, K33Model G A B ∧ ∀ i : Fin 3, (A i).ncard = 1 := by
  classical
  let F : Set ((Fin 3 → Set V) × (Fin 3 → Set V)) := {p | K33Model G p.1 p.2}
  have hFne : F.Nonempty := by
    obtain ⟨A, B, hM⟩ := hm; exact ⟨⟨A, B⟩, hM⟩
  let cost : (Fin 3 → Set V) × (Fin 3 → Set V) → ℕ := fun p =>
    5 * ((p.1 0).ncard + (p.1 1).ncard + (p.1 2).ncard) +
    4 * ((p.2 0).ncard + (p.2 1).ncard + (p.2 2).ncard)
  obtain ⟨⟨A, B⟩, hM, hmin⟩ := Set.exists_min_image F cost F.toFinite hFne
  change K33Model G A B at hM
  refine ⟨A, B, hM, ?_⟩
  intro i₀
  have hpos : 1 ≤ (A i₀).ncard := ncard_pos_of_connected G (hM.a_conn i₀)
  by_contra hne1
  have hge2 : 2 ≤ (A i₀).ncard := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne12, hnc₁, hnc₂⟩ := two_noncut_plain G (hM.a_conn i₀) hge2
  have hmiss := atMostOneMiss_or_of_ne G hne12 (fun j => hM.link i₀ j)
  have shrink_step : ∀ u ∈ A i₀, (G.induce (A i₀ \ {u})).Connected →
      AtMostOneMiss G (A i₀) u B → False := by
    intro u hu hnc ⟨j₀, hj₀⟩
    have hrem_ne : (A i₀ \ {u}).Nonempty := Set.nonempty_coe_sort.mp hnc.nonempty
    have hcard_dec : (A i₀ \ {u}).ncard + 1 = (A i₀).ncard :=
      Set.ncard_sdiff_singleton_add_one hu
    by_cases hj0 : Join G (A i₀ \ {u}) (B j₀)
    · let A' : Fin 3 → Set V := fun i => if i = i₀ then A i₀ \ {u} else A i
      have hM' : K33Model G A' B := by
        refine ⟨?_, hM.b_disj, ?_, ?_, hM.b_conn, ?_⟩
        · intro i₁ i₂ hi
          dsimp only [A']
          split_ifs with h1 h2 h2
          · exact absurd (h1.trans h2.symm) hi
          · subst h1; exact (hM.a_disj i₁ i₂ hi).mono_left Set.sdiff_subset
          · subst h2; exact (hM.a_disj i₁ i₂ hi).mono_right Set.sdiff_subset
          · exact hM.a_disj i₁ i₂ hi
        · intro i j; dsimp only [A']
          split_ifs with hi
          · subst hi; exact (hM.ab_disj i j).mono_left Set.sdiff_subset
          · exact hM.ab_disj i j
        · intro i; dsimp only [A']
          by_cases hi : i = i₀
          · rw [if_pos hi]; exact hnc
          · rw [if_neg hi]; exact hM.a_conn i
        · intro i j; dsimp only [A']
          split_ifs with hi
          · by_cases hj : j = j₀
            · exact hj ▸ hj0
            · exact hj₀ j hj
          · exact hM.link i j
      have hlt : cost ⟨A', B⟩ < cost ⟨A, B⟩ := by
        have hi0 : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
        rcases hi0 with rfl | rfl | rfl <;> dsimp only [cost, A'] <;>
          simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] <;> omega
      exact hlt.not_ge (hmin ⟨A', B⟩ hM')
    · have hhitB : Hits G u (B j₀) := hit_unique_of_not_join_sdiff G (hM.link i₀ j₀) hj0
      have hhitA : Hits G u (A i₀ \ {u}) := edge_in_connected_sdiff G (hM.a_conn i₀) hu hrem_ne
      have hunotB : u ∉ B j₀ := Set.disjoint_left.mp (hM.ab_disj i₀ j₀) hu
      have hcard_inc : (B j₀ ∪ {u}).ncard = (B j₀).ncard + 1 := by
        rw [Set.union_comm, ← Set.insert_eq, Set.ncard_insert_of_notMem hunotB]
      let A' : Fin 3 → Set V := fun i => if i = i₀ then A i₀ \ {u} else A i
      let B' : Fin 3 → Set V := fun j => if j = j₀ then B j₀ ∪ {u} else B j
      have hB'conn : (G.induce (B j₀ ∪ {u})).Connected := by
        obtain ⟨y, hy, huy⟩ := hhitB
        exact connected_induce_union (hM.b_conn j₀).preconnected (single_connected G u).preconnected
          hy rfl huy.symm
      have hM' : K33Model G A' B' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i₁ i₂ hi; dsimp only [A']
          split_ifs with h1 h2 h2
          · exact absurd (h1.trans h2.symm) hi
          · subst h1; exact (hM.a_disj i₁ i₂ hi).mono_left Set.sdiff_subset
          · subst h2; exact (hM.a_disj i₁ i₂ hi).mono_right Set.sdiff_subset
          · exact hM.a_disj i₁ i₂ hi
        · intro j₁ j₂ hj; dsimp only [B']
          split_ifs with h1 h2 h2
          · exact absurd (h1.trans h2.symm) hj
          · subst h1
            exact Set.disjoint_union_left.mpr ⟨hM.b_disj j₁ j₂ hj,
              Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (hM.ab_disj i₀ j₂) hu)⟩
          · subst h2
            exact Set.disjoint_union_right.mpr ⟨hM.b_disj j₁ j₂ hj,
              Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.ab_disj i₀ j₁) hu)⟩
          · exact hM.b_disj j₁ j₂ hj
        · intro i j; dsimp only [A', B']
          split_ifs with hi hj hj
          · exact Set.disjoint_union_right.mpr ⟨(hM.ab_disj i₀ j₀).mono_left Set.sdiff_subset,
              Set.disjoint_singleton_right.mpr (fun h => h.2 rfl)⟩
          · exact (hM.ab_disj i₀ j).mono_left Set.sdiff_subset
          · exact Set.disjoint_union_right.mpr ⟨hM.ab_disj i j₀,
              Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.a_disj i₀ i (Ne.symm hi)) hu)⟩
          · exact hM.ab_disj i j
        · intro i; dsimp only [A']
          by_cases hi : i = i₀
          · rw [if_pos hi]; exact hnc
          · rw [if_neg hi]; exact hM.a_conn i
        · intro j; dsimp only [B']
          by_cases hj : j = j₀
          · rw [if_pos hj]; exact hB'conn
          · rw [if_neg hj]; exact hM.b_conn j
        · intro i j; dsimp only [A', B']
          split_ifs with hi hj hj
          · obtain ⟨z, hz, huz⟩ := hhitA
            exact ⟨z, hz, u, Or.inr rfl, huz.symm⟩
          · exact hj₀ j hj
          · exact join_mono G Set.Subset.rfl Set.subset_union_left (hM.link i j₀)
          · exact hM.link i j
      have hlt : cost ⟨A', B'⟩ < cost ⟨A, B⟩ := by
        have hi0 : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
        have hj0' : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by fin_cases j₀ <;> simp
        rcases hi0 with rfl | rfl | rfl <;> rcases hj0' with rfl | rfl | rfl <;>
          dsimp only [cost, A', B'] <;>
          simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, hcard_inc] <;> omega
      exact hlt.not_ge (hmin ⟨A', B'⟩ hM')
  rcases hmiss with hm₁ | hm₂
  · exact shrink_step u₁ hu₁ hnc₁ hm₁
  · exact shrink_step u₂ hu₂ hnc₂ hm₂

/-- A spanning `K_{3,3}` model with at least one cross-edge on the `B`-side. -/
private def ValidSpanB (A B : Fin 3 → Set V) : Prop :=
  K33Model G A B ∧
    (A 0 ∪ A 1 ∪ A 2) ∪ (B 0 ∪ B 1 ∪ B 2) = Set.univ ∧
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ Join G (B j₁) (B j₂)

/-- Expand `B` in the connected graph `G - (A 0 ∪ A 1 ∪ A 2)` (where `|A_i| = 1`) to obtain `ValidSpanB`. -/
lemma exists_validSpanB (hk : IsKVertexConnected G 5) (hm : ∃ A B, K33Model G A B) :
    ∃ A B : Fin 3 → Set V, ValidSpanB G A B := by
  classical
  obtain ⟨A, B₀, hM₀, hA1⟩ := exists_singleton_A_model G hm
  let F : Set (Fin 3 → Set V) := {B | K33Model G A B}
  have hFne : F.Nonempty := ⟨B₀, hM₀⟩
  let bsum : (Fin 3 → Set V) → ℕ := fun B => (B 0).ncard + (B 1).ncard + (B 2).ncard
  obtain ⟨B, hM, hmax⟩ := Set.exists_max_image F bsum F.toFinite hFne
  change K33Model G A B at hM
  let U_A : Set V := A 0 ∪ A 1 ∪ A 2
  let U_B : Set V := B 0 ∪ B 1 ∪ B 2
  have hUA_card : U_A.ncard ≤ 3 := by
    have h1 := Set.ncard_union_le (A 0 ∪ A 1) (A 2)
    have h2 := Set.ncard_union_le (A 0) (A 1)
    have := hA1 0; have := hA1 1; have := hA1 2
    dsimp only [U_A]; omega
  let X : Finset V := U_A.toFinite.toFinset
  have hXcoe : (X : Set V) = U_A := Set.Finite.coe_toFinset _
  have hXcard : X.card < 5 := by
    rw [← Set.ncard_coe_finset, hXcoe]; omega
  have hdisj_AB : Disjoint U_A U_B := by
    refine Set.disjoint_left.mpr (fun x hxA hxB => ?_)
    have hA_idx : ∃ i, x ∈ A i := by
      rcases hxA with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    have hB_idx : ∃ j, x ∈ B j := by
      rcases hxB with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨i, hi⟩ := hA_idx
    obtain ⟨j, hj⟩ := hB_idx
    exact Set.disjoint_left.mp (hM.ab_disj i j) hi hj
  have hspan : U_A ∪ U_B = Set.univ := by
    by_contra hnotspan
    have hout : ((U_B ∪ (X : Set V))ᶜ).Nonempty := by
      rw [hXcoe, Set.union_comm]
      exact Set.nonempty_compl.mpr hnotspan
    have hUBX : U_B \ (X : Set V) = U_B := by
      rw [hXcoe]; exact Disjoint.sdiff_eq_left hdisj_AB.symm
    have hUBne : (U_B \ (X : Set V)).Nonempty := by
      rw [hUBX]
      obtain ⟨z, hz⟩ := Set.nonempty_coe_sort.mp (hM.b_conn 0).nonempty
      exact ⟨z, Or.inl (Or.inl hz)⟩
    obtain ⟨x, hxUB, y, hy, hxy⟩ :=
      exists_edge_across_of_k_connected G hk X hXcard U_B hUBne hout
    rw [hUBX] at hxUB
    have hynotUB : y ∉ U_B := fun h => hy (Or.inl h)
    have hynotUA : y ∉ U_A := fun h => hy (Or.inr (by rwa [hXcoe]))
    have grow : ∀ j₀ : Fin 3, x ∈ B j₀ → False := by
      intro j₀ hxj
      let B' : Fin 3 → Set V := fun j => if j = j₀ then B j₀ ∪ {y} else B j
      have hunot : y ∉ B j₀ := by
        intro h; apply hynotUB; fin_cases j₀
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hcard_inc : (B j₀ ∪ {y}).ncard = (B j₀).ncard + 1 := by
        rw [Set.union_comm, ← Set.insert_eq, Set.ncard_insert_of_notMem hunot]
      have hM' : K33Model G A B' := by
        refine ⟨hM.a_disj, ?_, ?_, hM.a_conn, ?_, ?_⟩
        · intro j₁ j₂ hj; dsimp only [B']
          split_ifs with h1 h2 h2
          · exact absurd (h1.trans h2.symm) hj
          · subst h1
            refine Set.disjoint_union_left.mpr ⟨hM.b_disj j₁ j₂ hj, Set.disjoint_singleton_left.mpr ?_⟩
            intro hy2; apply hynotUB; fin_cases j₂
            · exact Or.inl (Or.inl hy2)
            · exact Or.inl (Or.inr hy2)
            · exact Or.inr hy2
          · subst h2
            refine Set.disjoint_union_right.mpr ⟨hM.b_disj j₁ j₂ hj, Set.disjoint_singleton_right.mpr ?_⟩
            intro hy1; apply hynotUB; fin_cases j₁
            · exact Or.inl (Or.inl hy1)
            · exact Or.inl (Or.inr hy1)
            · exact Or.inr hy1
          · exact hM.b_disj j₁ j₂ hj
        · intro i j; dsimp only [B']
          split_ifs with hj
          · refine Set.disjoint_union_right.mpr ⟨hM.ab_disj i j₀, Set.disjoint_singleton_right.mpr ?_⟩
            intro hyi; apply hynotUA; fin_cases i
            · exact Or.inl (Or.inl hyi)
            · exact Or.inl (Or.inr hyi)
            · exact Or.inr hyi
          · exact hM.ab_disj i j
        · intro j; dsimp only [B']
          by_cases hj : j = j₀
          · rw [if_pos hj]
            exact connected_induce_union (hM.b_conn j₀).preconnected (single_connected G y).preconnected
              hxj rfl hxy
          · rw [if_neg hj]; exact hM.b_conn j
        · intro i j; dsimp only [B']
          split_ifs
          · exact join_mono G Set.Subset.rfl Set.subset_union_left (hM.link i j₀)
          · exact hM.link i j
      have hgt : bsum B < bsum B' := by
        have hj0' : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by fin_cases j₀ <;> simp
        rcases hj0' with rfl | rfl | rfl <;> dsimp only [bsum, B'] <;>
          simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, hcard_inc] <;> omega
      exact hgt.not_ge (hmax B' hM')
    rcases hxUB with (hx0 | hx1) | hx2
    · exact grow 0 hx0
    · exact grow 1 hx1
    · exact grow 2 hx2
  have hB0_sub : B 0 ⊆ U_B := fun z hz => Or.inl (Or.inl hz)
  have hB0X : B 0 \ (X : Set V) = B 0 := by
    rw [hXcoe]
    exact Disjoint.sdiff_eq_left (hdisj_AB.symm.mono_left hB0_sub)
  have hB0ne : (B 0 \ (X : Set V)).Nonempty := by
    rw [hB0X]; exact Set.nonempty_coe_sort.mp (hM.b_conn 0).nonempty
  have houtB0 : ((B 0 ∪ (X : Set V))ᶜ).Nonempty := by
    obtain ⟨z, hz⟩ := Set.nonempty_coe_sort.mp (hM.b_conn 1).nonempty
    refine ⟨z, ?_⟩
    rw [hXcoe]
    rintro (hz0 | hzUA)
    · exact Set.disjoint_left.mp (hM.b_disj 1 0 (by decide)) hz hz0
    · exact Set.disjoint_right.mp hdisj_AB (Or.inl (Or.inr hz)) hzUA
  obtain ⟨x, hx0, y, hy, hxy⟩ :=
    exists_edge_across_of_k_connected G hk X hXcard (B 0) hB0ne houtB0
  rw [hB0X] at hx0
  have hyUB : y ∈ U_B := by
    have : y ∈ U_A ∪ U_B := by rw [hspan]; trivial
    rcases this with hyUA | hyUB
    · exfalso; exact hy (Or.inr (by rwa [hXcoe]))
    · exact hyUB
  have heB : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ Join G (B j₁) (B j₂) := by
    rcases hyUB with (hy0 | hy1) | hy2
    · exact absurd (Or.inl hy0) hy
    · exact ⟨0, 1, by decide, x, hx0, y, hy1, hxy⟩
    · exact ⟨0, 2, by decide, x, hx0, y, hy2, hxy⟩
  exact ⟨A, B, hM, hspan, heB⟩

omit [Fintype V] in
lemma mem_bags_of_span {A B : Fin 3 → Set V}
    (hspan : (A 0 ∪ A 1 ∪ A 2) ∪ (B 0 ∪ B 1 ∪ B 2) = Set.univ) (x : V) :
    (∃ i : Fin 3, x ∈ A i) ∨ (∃ j : Fin 3, x ∈ B j) := by
  have hx : x ∈ (A 0 ∪ A 1 ∪ A 2) ∪ (B 0 ∪ B 1 ∪ B 2) := by rw [hspan]; trivial
  rcases hx with ((h | h) | h) | ((h | h) | h)
  · exact Or.inl ⟨0, h⟩
  · exact Or.inl ⟨1, h⟩
  · exact Or.inl ⟨2, h⟩
  · exact Or.inr ⟨0, h⟩
  · exact Or.inr ⟨1, h⟩
  · exact Or.inr ⟨2, h⟩

omit [Fintype V] in
lemma span_of_forall_mem {A B : Fin 3 → Set V}
    (h : ∀ x : V, (∃ i : Fin 3, x ∈ A i) ∨ (∃ j : Fin 3, x ∈ B j)) :
    (A 0 ∪ A 1 ∪ A 2) ∪ (B 0 ∪ B 1 ∪ B 2) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rcases h x with ⟨i, hi⟩ | ⟨j, hj⟩
  · fin_cases i
    · exact Or.inl (Or.inl (Or.inl hi))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
  · fin_cases j
    · exact Or.inr (Or.inl (Or.inl hj))
    · exact Or.inr (Or.inl (Or.inr hj))
    · exact Or.inr (Or.inr hj)

omit [Fintype V] in
lemma validSpanB_perm {A B : Fin 3 → Set V} (hv : ValidSpanB G A B) (σ : Equiv.Perm (Fin 3)) :
    ValidSpanB G A (B ∘ σ) := by
  rcases hv with ⟨hM, hspan, j₁, j₂, hj, hJ⟩
  refine ⟨⟨hM.a_disj, ?_, ?_, hM.a_conn, ?_, ?_⟩, ?_, ?_⟩
  · intro p q hpq; exact hM.b_disj (σ p) (σ q) (σ.injective.ne hpq)
  · intro i j; exact hM.ab_disj i (σ j)
  · intro j; exact hM.b_conn (σ j)
  · intro i j; exact hM.link i (σ j)
  · apply span_of_forall_mem
    intro x
    rcases mem_bags_of_span hspan x with hA | ⟨j, hjB⟩
    · exact Or.inl hA
    · exact Or.inr ⟨σ.symm j, by simpa using hjB⟩
  · exact ⟨σ.symm j₁, σ.symm j₂, σ.symm.injective.ne hj, by simpa using hJ⟩

/-- Unified connectivity-cut contradiction: no `A i*` can lose all edges to `(B j) \ S`
for a set `S ⊆ B 0 ∪ B 1 ∪ B 2` of size `≤ 4` when `e(A) = 0`. -/
lemma no_a_isolated_by_four (hk : IsKVertexConnected G 5)
    {A B : Fin 3 → Set V} (hM : K33Model G A B)
    (hspan : (A 0 ∪ A 1 ∪ A 2) ∪ (B 0 ∪ B 1 ∪ B 2) = Set.univ)
    (hnoA : ∀ i₁ i₂, i₁ ≠ i₂ → ¬ Join G (A i₁) (A i₂))
    (i₀ : Fin 3) (S : Set V) (hSB : S ⊆ B 0 ∪ B 1 ∪ B 2) (hScard : S.ncard ≤ 4)
    (hnoJ : ∀ j : Fin 3, ¬ Join G (A i₀) (B j \ S)) : False := by
  classical
  let X : Finset V := S.toFinite.toFinset
  have hXcoe : (X : Set V) = S := Set.Finite.coe_toFinset _
  have hXcard : X.card < 5 := by rw [← Set.ncard_coe_finset, hXcoe]; omega
  have hdisj_AS : ∀ i : Fin 3, Disjoint (A i) S := by
    intro i
    refine Set.disjoint_left.mpr (fun x hxA hxS => ?_)
    rcases hSB hxS with (h | h) | h
    · exact Set.disjoint_left.mp (hM.ab_disj i 0) hxA h
    · exact Set.disjoint_left.mp (hM.ab_disj i 1) hxA h
    · exact Set.disjoint_left.mp (hM.ab_disj i 2) hxA h
  have hAX : A i₀ \ (X : Set V) = A i₀ := by
    rw [hXcoe]; exact Disjoint.sdiff_eq_left (hdisj_AS i₀)
  have hAne : (A i₀ \ (X : Set V)).Nonempty := by
    rw [hAX]; exact Set.nonempty_coe_sort.mp (hM.a_conn i₀).nonempty
  let i₁ : Fin 3 := if i₀ = 0 then 1 else 0
  have hi₁ : i₁ ≠ i₀ := by fin_cases i₀ <;> decide
  have hout : ((A i₀ ∪ (X : Set V))ᶜ).Nonempty := by
    obtain ⟨z, hz⟩ := Set.nonempty_coe_sort.mp (hM.a_conn i₁).nonempty
    refine ⟨z, ?_⟩
    rw [hXcoe]
    rintro (hza | hzs)
    · exact Set.disjoint_left.mp (hM.a_disj i₁ i₀ hi₁) hz hza
    · exact Set.disjoint_left.mp (hdisj_AS i₁) hz hzs
  obtain ⟨x, hxA, y, hy, hxy⟩ :=
    exists_edge_across_of_k_connected G hk X hXcard (A i₀) hAne hout
  rw [hAX] at hxA
  have hynotA₀ : y ∉ A i₀ := fun h => hy (Or.inl h)
  have hynotS : y ∉ S := fun h => hy (Or.inr (by rwa [hXcoe]))
  rcases mem_bags_of_span hspan y with ⟨i, hyAi⟩ | ⟨j, hyBj⟩
  · have hii₀ : i₀ ≠ i := fun h => hynotA₀ (h ▸ hyAi)
    exact hnoA i₀ i hii₀ ⟨x, hxA, y, hyAi, hxy⟩
  · exact hnoJ j ⟨x, hxA, y, ⟨hyBj, hynotS⟩, hxy⟩

/-- Move a non-cutvertex `u ∈ B j₀` into `A i₀`. -/
lemma move_B_to_A_model {A B : Fin 3 → Set V} (hM : K33Model G A B)
    (hspan : (A 0 ∪ A 1 ∪ A 2) ∪ (B 0 ∪ B 1 ∪ B 2) = Set.univ)
    (j₀ i₀ : Fin 3) {u : V} (hu : u ∈ B j₀)
    (hnc : (G.induce (B j₀ \ {u})).Connected)
    (hhitA : Hits G u (A i₀))
    (hmiss : ∀ i : Fin 3, i ≠ i₀ → Join G (B j₀ \ {u}) (A i)) :
    let A' : Fin 3 → Set V := fun i => if i = i₀ then A i₀ ∪ {u} else A i
    let B' : Fin 3 → Set V := fun j => if j = j₀ then B j₀ \ {u} else B j
    K33Model G A' B' ∧
      (A' 0 ∪ A' 1 ∪ A' 2) ∪ (B' 0 ∪ B' 1 ∪ B' 2) = Set.univ ∧
      ((B' 0).ncard + (B' 1).ncard + (B' 2).ncard) + 1 =
        (B 0).ncard + (B 1).ncard + (B 2).ncard := by
  intro A' B'
  have hrem_ne : (B j₀ \ {u}).Nonempty := Set.nonempty_coe_sort.mp hnc.nonempty
  have hhitB : Hits G u (B j₀ \ {u}) := edge_in_connected_sdiff G (hM.b_conn j₀) hu hrem_ne
  have hA'conn : (G.induce (A i₀ ∪ {u})).Connected := by
    obtain ⟨x, hx, hux⟩ := hhitA
    exact connected_induce_union (hM.a_conn i₀).preconnected (single_connected G u).preconnected
      hx rfl hux.symm
  have hcard_dec : (B j₀ \ {u}).ncard + 1 = (B j₀).ncard :=
    Set.ncard_sdiff_singleton_add_one hu
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i₁ i₂ hi; dsimp only [A']
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hi
    · subst h1
      exact Set.disjoint_union_left.mpr ⟨hM.a_disj i₁ i₂ hi,
        Set.disjoint_singleton_left.mpr (Set.disjoint_right.mp (hM.ab_disj i₂ j₀) hu)⟩
    · subst h2
      exact Set.disjoint_union_right.mpr ⟨hM.a_disj i₁ i₂ hi,
        Set.disjoint_singleton_right.mpr (Set.disjoint_right.mp (hM.ab_disj i₁ j₀) hu)⟩
    · exact hM.a_disj i₁ i₂ hi
  · intro j₁ j₂ hj; dsimp only [B']
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hj
    · subst h1; exact (hM.b_disj j₁ j₂ hj).mono_left Set.sdiff_subset
    · subst h2; exact (hM.b_disj j₁ j₂ hj).mono_right Set.sdiff_subset
    · exact hM.b_disj j₁ j₂ hj
  · intro i j; dsimp only [A', B']
    split_ifs with hi hj hj
    · exact Set.disjoint_union_left.mpr ⟨(hM.ab_disj i₀ j₀).mono_right Set.sdiff_subset,
        Set.disjoint_singleton_left.mpr (fun h => h.2 rfl)⟩
    · exact Set.disjoint_union_left.mpr ⟨hM.ab_disj i₀ j,
        Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (hM.b_disj j₀ j (Ne.symm hj)) hu)⟩
    · exact (hM.ab_disj i j₀).mono_right Set.sdiff_subset
    · exact hM.ab_disj i j
  · intro i; dsimp only [A']
    by_cases hi : i = i₀
    · rw [if_pos hi]; exact hA'conn
    · rw [if_neg hi]; exact hM.a_conn i
  · intro j; dsimp only [B']
    by_cases hj : j = j₀
    · rw [if_pos hj]; exact hnc
    · rw [if_neg hj]; exact hM.b_conn j
  · intro i j; dsimp only [A', B']
    split_ifs with hi hj hj
    · obtain ⟨z, hz, huz⟩ := hhitB
      exact ⟨u, Or.inr rfl, z, hz, huz⟩
    · exact join_mono G Set.subset_union_left Set.Subset.rfl (hM.link i₀ j)
    · exact join_symm G (hmiss i hi)
    · exact hM.link i j
  · apply span_of_forall_mem
    intro x
    by_cases hxu : x = u
    · subst hxu; exact Or.inl ⟨i₀, by simp [A']⟩
    · rcases mem_bags_of_span hspan x with ⟨i, hi⟩ | ⟨j, hj⟩
      · refine Or.inl ⟨i, ?_⟩
        dsimp only [A']; split_ifs with h
        · exact Or.inl (h ▸ hi)
        · exact hi
      · refine Or.inr ⟨j, ?_⟩
        dsimp only [B']; split_ifs with h
        · exact ⟨h ▸ hj, hxu⟩
        · exact hj
  · have hj0' : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by fin_cases j₀ <;> simp
    rcases hj0' with rfl | rfl | rfl <;> dsimp only [B'] <;>
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] <;> omega

/-- Move a non-cutvertex `u ∈ B j₀` into `B k₀` (`k₀ ≠ j₀`), automatically preserving `ValidSpanB`. -/
lemma move_B_to_B_valid {A B : Fin 3 → Set V} (hM : K33Model G A B)
    (hspan : (A 0 ∪ A 1 ∪ A 2) ∪ (B 0 ∪ B 1 ∪ B 2) = Set.univ)
    (j₀ k₀ : Fin 3) (hjk : j₀ ≠ k₀) {u : V} (hu : u ∈ B j₀)
    (hnc : (G.induce (B j₀ \ {u})).Connected)
    (hhitB : Hits G u (B k₀))
    (hall : ∀ i : Fin 3, Join G (B j₀ \ {u}) (A i)) :
    let B' : Fin 3 → Set V :=
      fun j => if j = j₀ then B j₀ \ {u} else if j = k₀ then B k₀ ∪ {u} else B j
    ValidSpanB G A B' ∧
      (∀ j, (B' j).ncard =
        if j = j₀ then (B j₀).ncard - 1 else if j = k₀ then (B k₀).ncard + 1 else (B j).ncard) ∧
      2 ≤ (B j₀).ncard := by
  intro B'
  have hrem_ne : (B j₀ \ {u}).Nonempty := Set.nonempty_coe_sort.mp hnc.nonempty
  have hrem_pos : 1 ≤ (B j₀ \ {u}).ncard := ncard_pos_of_connected G hnc
  have hcard_dec : (B j₀ \ {u}).ncard + 1 = (B j₀).ncard :=
    Set.ncard_sdiff_singleton_add_one hu
  have hunotBk : u ∉ B k₀ := Set.disjoint_left.mp (hM.b_disj j₀ k₀ hjk) hu
  have hcard_inc : (B k₀ ∪ {u}).ncard = (B k₀).ncard + 1 := by
    rw [Set.union_comm, ← Set.insert_eq, Set.ncard_insert_of_notMem hunotBk]
  have hhit_rem : Hits G u (B j₀ \ {u}) := edge_in_connected_sdiff G (hM.b_conn j₀) hu hrem_ne
  have hBk'conn : (G.induce (B k₀ ∪ {u})).Connected := by
    obtain ⟨y, hy, huy⟩ := hhitB
    exact connected_induce_union (hM.b_conn k₀).preconnected (single_connected G u).preconnected
      hy rfl huy.symm
  refine ⟨⟨⟨hM.a_disj, ?_, ?_, hM.a_conn, ?_, ?_⟩, ?_, ?_⟩, ?_, by omega⟩
  · intro j₁ j₂ hj; dsimp only [B']
    by_cases h1j : j₁ = j₀ <;> by_cases h2j : j₂ = j₀
    · exact absurd (h1j.trans h2j.symm) hj
    · subst h1j; rw [if_pos rfl, if_neg h2j]
      split_ifs with h2k
      · subst h2k
        exact Set.disjoint_union_right.mpr ⟨(hM.b_disj j₁ j₂ hj).mono_left Set.sdiff_subset,
          Set.disjoint_singleton_right.mpr (fun h => h.2 rfl)⟩
      · exact (hM.b_disj j₁ j₂ hj).mono_left Set.sdiff_subset
    · subst h2j; rw [if_neg h1j, if_pos rfl]
      split_ifs with h1k
      · subst h1k
        exact Set.disjoint_union_left.mpr ⟨(hM.b_disj j₁ j₂ hj).mono_right Set.sdiff_subset,
          Set.disjoint_singleton_left.mpr (fun h => h.2 rfl)⟩
      · exact (hM.b_disj j₁ j₂ hj).mono_right Set.sdiff_subset
    · rw [if_neg h1j, if_neg h2j]
      by_cases h1k : j₁ = k₀ <;> by_cases h2k : j₂ = k₀
      · exact absurd (h1k.trans h2k.symm) hj
      · subst h1k; rw [if_pos rfl, if_neg h2k]
        exact Set.disjoint_union_left.mpr ⟨hM.b_disj j₁ j₂ hj,
          Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (hM.b_disj j₀ j₂ (Ne.symm h2j)) hu)⟩
      · subst h2k; rw [if_neg h1k, if_pos rfl]
        exact Set.disjoint_union_right.mpr ⟨hM.b_disj j₁ j₂ hj,
          Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.b_disj j₀ j₁ (Ne.symm h1j)) hu)⟩
      · rw [if_neg h1k, if_neg h2k]; exact hM.b_disj j₁ j₂ hj
  · intro i j; dsimp only [B']
    split_ifs with hj hk
    · exact (hM.ab_disj i j₀).mono_right Set.sdiff_subset
    · exact Set.disjoint_union_right.mpr ⟨hM.ab_disj i k₀,
        Set.disjoint_singleton_right.mpr (Set.disjoint_right.mp (hM.ab_disj i j₀) hu)⟩
    · exact hM.ab_disj i j
  · intro j; dsimp only [B']
    by_cases hj : j = j₀
    · rw [if_pos hj]; exact hnc
    · rw [if_neg hj]
      by_cases hk : j = k₀
      · rw [if_pos hk]; exact hBk'conn
      · rw [if_neg hk]; exact hM.b_conn j
  · intro i j; dsimp only [B']
    split_ifs with hj hk
    · exact join_symm G (hall i)
    · exact join_mono G Set.Subset.rfl Set.subset_union_left (hM.link i k₀)
    · exact hM.link i j
  · apply span_of_forall_mem
    intro x
    by_cases hxu : x = u
    · subst hxu
      refine Or.inr ⟨k₀, ?_⟩
      dsimp only [B']; rw [if_neg hjk.symm, if_pos rfl]; exact Or.inr rfl
    · rcases mem_bags_of_span hspan x with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨i, hi⟩
      · refine Or.inr ⟨j, ?_⟩
        dsimp only [B']
        split_ifs with h1 h2
        · exact ⟨h1 ▸ hj, hxu⟩
        · exact Or.inl (h2 ▸ hj)
        · exact hj
  · refine ⟨k₀, j₀, hjk.symm, ?_⟩
    dsimp only [B']
    rw [if_neg hjk.symm, if_pos rfl, if_pos rfl]
    obtain ⟨z, hz, huz⟩ := hhit_rem
    exact ⟨u, Or.inr rfl, z, hz, huz⟩
  · intro j; dsimp only [B']
    split_ifs
    · omega
    · exact hcard_inc
    · rfl

omit [Fintype V] in
lemma classify_noncut_move {A B : Fin 3 → Set V} (hM : K33Model G A B)
    (hspan : (A 0 ∪ A 1 ∪ A 2) ∪ (B 0 ∪ B 1 ∪ B 2) = Set.univ)
    (j₀ : Fin 3) (F : Set V) {u : V}
    (hmiss : AtMostOneMiss G (B j₀) u A)
    (hhit : Hits G u ((B j₀ ∪ F)ᶜ)) :
    (∃ i₀ : Fin 3, Hits G u (A i₀) ∧ ∀ i : Fin 3, i ≠ i₀ → Join G (B j₀ \ {u}) (A i)) ∨
    ((∀ i : Fin 3, Join G (B j₀ \ {u}) (A i)) ∧
      ∃ k₀ : Fin 3, k₀ ≠ j₀ ∧ Hits G u (B k₀ \ F)) := by
  obtain ⟨i₀, hi₀⟩ := hmiss
  by_cases hj : Join G (B j₀ \ {u}) (A i₀)
  · have hall : ∀ i : Fin 3, Join G (B j₀ \ {u}) (A i) := by
      intro i; by_cases h : i = i₀
      · exact h ▸ hj
      · exact hi₀ i h
    obtain ⟨y, hy, huy⟩ := hhit
    have hynotBj : y ∉ B j₀ := fun h => hy (Or.inl h)
    have hynotF : y ∉ F := fun h => hy (Or.inr h)
    rcases mem_bags_of_span hspan y with ⟨i₁, hyA⟩ | ⟨k₀, hyB⟩
    · exact Or.inl ⟨i₁, ⟨y, hyA, huy⟩, fun i _ => hall i⟩
    · have hk : k₀ ≠ j₀ := fun h => hynotBj (h ▸ hyB)
      exact Or.inr ⟨hall, k₀, hk, y, ⟨hyB, hynotF⟩, huy⟩
  · exact Or.inl ⟨i₀, hit_unique_of_not_join_sdiff G (join_symm G (hM.link i₀ j₀)) hj, hi₀⟩

/-- Every 5-vertex-connected finite simple graph with a `K_{3,3}` minor has a `K_5` minor. -/
theorem five_connected_k33_minor_imp_k5_minor (hk : IsKVertexConnected G 5)
    (hm : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
  classical
  by_contra hnoK5
  obtain ⟨A₀, B₀, hv₀⟩ := exists_validSpanB G hk (k33Model_of_isMinor G hm)
  let base : ℕ := Fintype.card V + 1
  let phi : (Fin 3 → Set V) × (Fin 3 → Set V) → ℕ := fun p =>
    base * base * ((p.2 0).ncard + (p.2 1).ncard + (p.2 2).ncard) +
    base * (p.2 0).ncard + (p.2 1).ncard
  let Fset : Set ((Fin 3 → Set V) × (Fin 3 → Set V)) := {p | ValidSpanB G p.1 p.2}
  have hFne : Fset.Nonempty := ⟨⟨A₀, B₀⟩, hv₀⟩
  obtain ⟨⟨A, B⟩, hv, hmin⟩ := Set.exists_min_image Fset phi Fset.toFinite hFne
  change ValidSpanB G A B at hv
  rcases hv with ⟨hM, hspan, heB⟩
  have hnoA : ∀ i₁ i₂, i₁ ≠ i₂ → ¬ Join G (A i₁) (A i₂) :=
    fun i₁ i₂ hne hjA => hnoK5 (k5_of_both_sides_joined G hM ⟨i₁, i₂, hne, hjA⟩ heB)
  have hle_card : ∀ S : Set V, S.ncard ≤ Fintype.card V := by
    intro S
    have := Set.ncard_le_ncard (Set.subset_univ S)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  have hlt_base : ∀ S : Set V, S.ncard < base := fun S => Nat.lt_succ_of_le (hle_card S)
  have not_valid_lt_bsum : ∀ {A' B' : Fin 3 → Set V}, ValidSpanB G A' B' →
      (B' 0).ncard + (B' 1).ncard + (B' 2).ncard <
        (B 0).ncard + (B 1).ncard + (B 2).ncard → False := by
    intro A' B' hv' hlt
    have hb0 := hlt_base (B' 0)
    have hb1 := hlt_base (B' 1)
    have hphi_lt : phi ⟨A', B'⟩ < phi ⟨A, B⟩ := by
      dsimp only [phi]
      have h1 : (B' 0).ncard + (B' 1).ncard + (B' 2).ncard + 1 ≤
          (B 0).ncard + (B 1).ncard + (B 2).ncard := hlt
      nlinarith
    exact hphi_lt.not_ge (hmin ⟨A', B'⟩ hv')
  have move_to_A_kills_eB : ∀ (j₀ i₀ : Fin 3) {u : V} (hu : u ∈ B j₀)
      (hnc : (G.induce (B j₀ \ {u})).Connected)
      (hhitA : Hits G u (A i₀))
      (hmiss : ∀ i : Fin 3, i ≠ i₀ → Join G (B j₀ \ {u}) (A i)),
      let B' : Fin 3 → Set V := fun j => if j = j₀ then B j₀ \ {u} else B j
      ∀ p q : Fin 3, p ≠ q → ¬ Join G (B' p) (B' q) := by
    intro j₀ i₀ u hu hnc hhitA hmiss B' p q hpq hJ
    obtain ⟨hM', hspan', hdec⟩ := move_B_to_A_model G hM hspan j₀ i₀ hu hnc hhitA hmiss
    have hBeq : (fun j : Fin 3 => @ite _ (j = j₀) (instDecidableEqFin 3 j j₀) (B j₀ \ {u}) (B j)) = B' := by
      ext j; dsimp only [B']; split_ifs <;> rfl
    rw [hBeq] at hM' hspan' hdec
    exact not_valid_lt_bsum ⟨hM', hspan', p, q, hpq, hJ⟩ (by omega)
  have two_noncut_ordered : ∀ (j₀ : Fin 3) (F : Set V),
      2 ≤ (B j₀).ncard → Disjoint (B j₀) F → F.ncard ≤ 3 → (((B j₀) ∪ F)ᶜ).Nonempty →
      ∃ u₁ ∈ B j₀, ∃ u₂ ∈ B j₀, u₁ ≠ u₂ ∧
        (G.induce (B j₀ \ {u₁})).Connected ∧ (G.induce (B j₀ \ {u₂})).Connected ∧
        Hits G u₁ (((B j₀) ∪ F)ᶜ) ∧ Hits G u₂ (((B j₀) ∪ F)ᶜ) ∧
        AtMostOneMiss G (B j₀) u₁ A := by
    intro j₀ F hcard hdisj hFc hout
    obtain ⟨u₁, hu₁, u₂, hu₂, hne, hnc₁, hnc₂, hh₁, hh₂⟩ :=
      two_noncut_avoiding G hk (hM.b_conn j₀) hcard hdisj hFc hout
    rcases atMostOneMiss_or_of_ne G hne (fun i => join_symm G (hM.link i j₀)) with hm₁ | hm₂
    · exact ⟨u₁, hu₁, u₂, hu₂, hne, hnc₁, hnc₂, hh₁, hh₂, hm₁⟩
    · exact ⟨u₂, hu₂, u₁, hu₁, hne.symm, hnc₂, hnc₁, hh₂, hh₁, hm₂⟩
  have hB0_le_B1 : (B 0).ncard ≤ (B 1).ncard := by
    have hv01 := validSpanB_perm G ⟨hM, hspan, heB⟩ (Equiv.swap 0 1)
    have hle := hmin ⟨A, B ∘ Equiv.swap 0 1⟩ hv01
    dsimp only [phi, Function.comp_apply] at hle
    have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rw [hs0, hs1, hs2] at hle
    have hbase2 : 2 ≤ base := by have := hk.1; dsimp only [base]; omega
    nlinarith
  have hB1_le_B2 : (B 1).ncard ≤ (B 2).ncard := by
    have hv12 := validSpanB_perm G ⟨hM, hspan, heB⟩ (Equiv.swap 1 2)
    have hle := hmin ⟨A, B ∘ Equiv.swap 1 2⟩ hv12
    dsimp only [phi, Function.comp_apply] at hle
    have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rw [hs0, hs1, hs2] at hle
    nlinarith
  have hB0_pos : 1 ≤ (B 0).ncard := ncard_pos_of_connected G (hM.b_conn 0)
  have hBsum_ge5 : 5 ≤ (B 0).ncard + (B 1).ncard + (B 2).ncard := by
    by_contra hlt5
    have hUB_le4 : (B 0 ∪ B 1 ∪ B 2).ncard ≤ 4 := by
      have h1 := Set.ncard_union_le (B 0 ∪ B 1) (B 2)
      have h2 := Set.ncard_union_le (B 0) (B 1)
      omega
    refine no_a_isolated_by_four G hk hM hspan hnoA 0 (B 0 ∪ B 1 ∪ B 2) Set.Subset.rfl hUB_le4 ?_
    intro j
    have hsub : B j ⊆ B 0 ∪ B 1 ∪ B 2 := by
      fin_cases j
      · exact fun x hx => Or.inl (Or.inl hx)
      · exact fun x hx => Or.inl (Or.inr hx)
      · exact fun x hx => Or.inr hx
    rw [Set.sdiff_eq_empty.mpr hsub]
    rintro ⟨_, _, _, ⟨⟩, _⟩
  have hout_of_sub_B : ∀ S : Set V, S ⊆ B 0 ∪ B 1 ∪ B 2 → (Sᶜ).Nonempty := by
    intro S hS
    obtain ⟨a, ha⟩ := Set.nonempty_coe_sort.mp (hM.a_conn 0).nonempty
    refine ⟨a, fun haS => ?_⟩
    rcases hS haS with (h | h) | h
    · exact Set.disjoint_left.mp (hM.ab_disj 0 0) ha h
    · exact Set.disjoint_left.mp (hM.ab_disj 0 1) ha h
    · exact Set.disjoint_left.mp (hM.ab_disj 0 2) ha h
  by_cases hB0_ge2 : 2 ≤ (B 0).ncard
  · -- CASE A: 2 ≤ |B 0| ≤ |B 1| ≤ |B 2|
    have hB1_ge2 : 2 ≤ (B 1).ncard := le_trans hB0_ge2 hB0_le_B1
    have hB2_ge2 : 2 ≤ (B 2).ncard := le_trans hB1_ge2 hB1_le_B2
    obtain ⟨u₁, hu₁, _, _, _, hnc_u₁, _, hhit_u₁, _, hm_u₁⟩ :=
      two_noncut_ordered 0 ∅ hB0_ge2 (Set.disjoint_empty _) (by simp)
        (hout_of_sub_B _ (by simp; exact fun x hx => Or.inl (Or.inl hx)))
    have hkill0 : ¬ Join G (B 1) (B 2) ∧
        ¬ Join G (B 0 \ {u₁}) (B 1) ∧ ¬ Join G (B 0 \ {u₁}) (B 2) := by
      rcases classify_noncut_move G hM hspan 0 ∅ hm_u₁ hhit_u₁ with
        ⟨i₀, hhitA, hmiss⟩ | ⟨hall, k₀, hk₀, hhitBk⟩
      · have hk0 := move_to_A_kills_eB 0 i₀ hu₁ hnc_u₁ hhitA hmiss
        refine ⟨?_, ?_, ?_⟩
        · simpa using hk0 1 2 (by decide)
        · simpa using hk0 0 1 (by decide)
        · simpa using hk0 0 2 (by decide)
      · rw [Set.sdiff_empty] at hhitBk
        obtain ⟨hv', hcards, _⟩ := move_B_to_B_valid G hM hspan 0 k₀ hk₀.symm hu₁ hnc_u₁ hhitBk hall
        let B' : Fin 3 → Set V := fun j => if j = 0 then B 0 \ {u₁} else if j = k₀ then B k₀ ∪ {u₁} else B j
        have hphi_lt : phi ⟨A, B'⟩ < phi ⟨A, B⟩ := by
          dsimp only [phi, B']
          have hc0 := hcards 0
          have hc1 := hcards 1
          have hc2 := hcards 2
          have hb1 := hlt_base (B 1)
          have hbase2 : 2 ≤ base := by have := hk.1; dsimp only [base]; omega
          obtain ⟨m0, hm0⟩ : ∃ m0, (B 0).ncard = m0 + 2 := Nat.exists_eq_add_of_le' hB0_ge2
          have hk0' : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 := by fin_cases k₀ <;> simp
          rcases hk0' with rfl | rfl | rfl
          · exact absurd rfl hk₀
          · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at hc0 hc1 hc2 ⊢
            rw [hc0, hc1, hm0, show m0 + 2 - 1 = m0 + 1 from rfl]; nlinarith
          · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at hc0 hc1 hc2 ⊢
            rw [hc0, hc2, hm0, show m0 + 2 - 1 = m0 + 1 from rfl]; nlinarith
        exact False.elim (hphi_lt.not_ge (hmin ⟨A, B'⟩ hv'))
    have hdisj_B1_u1 : Disjoint (B 1) {u₁} :=
      Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.b_disj 0 1 (by decide)) hu₁)
    obtain ⟨v₁, hv₁, _, _, _, hnc_v₁, _, hhit_v₁, _, hm_v₁⟩ :=
      two_noncut_ordered 1 {u₁} hB1_ge2 hdisj_B1_u1 (by simp)
        (hout_of_sub_B _ (Set.union_subset (fun x hx => Or.inl (Or.inr hx))
          (Set.singleton_subset_iff.mpr (Or.inl (Or.inl hu₁)))))
    have hno_B0_B2 : ¬ Join G (B 0) (B 2) := by
      rcases classify_noncut_move G hM hspan 1 {u₁} hm_v₁ hhit_v₁ with
        ⟨i₀, hhitA, hmiss⟩ | ⟨_, k₀, hk₀, y, ⟨hyBk, hynotu₁⟩, hv₁y⟩
      · have hk1 := move_to_A_kills_eB 1 i₀ hv₁ hnc_v₁ hhitA hmiss
        simpa using hk1 0 2 (by decide)
      · exfalso
        fin_cases k₀
        · exact hkill0.2.1 ⟨y, ⟨hyBk, hynotu₁⟩, v₁, hv₁, hv₁y.symm⟩
        · exact hk₀ rfl
        · exact hkill0.1 ⟨v₁, hv₁, y, hyBk, hv₁y⟩
    have hJoin_B0_B1 : Join G (B 0) (B 1) := by
      obtain ⟨j₁, j₂, hj, hJ⟩ := heB
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hj
      · exact hJ
      · exact absurd hJ hno_B0_B2
      · exact join_symm G hJ
      · exact absurd rfl hj
      · exact absurd hJ hkill0.1
      · exact absurd (join_symm G hJ) hno_B0_B2
      · exact absurd (join_symm G hJ) hkill0.1
      · exact absurd rfl hj
    obtain ⟨w₁, hw₁, _, _, _, hnc_w₁, _, hhit_w₁, _, hm_w₁⟩ :=
      two_noncut_ordered 2 ∅ hB2_ge2 (Set.disjoint_empty _) (by simp)
        (hout_of_sub_B _ (by simp))
    rcases classify_noncut_move G hM hspan 2 ∅ hm_w₁ hhit_w₁ with
      ⟨i₀, hhitA, hmiss⟩ | ⟨_, k₀, hk₀, y, ⟨hyBk, _⟩, hw₁y⟩
    · have hk2 := move_to_A_kills_eB 2 i₀ hw₁ hnc_w₁ hhitA hmiss 0 1 (by decide)
      exact hk2 (by simpa using hJoin_B0_B1)
    · fin_cases k₀
      · exact hno_B0_B2 ⟨y, hyBk, w₁, hw₁, hw₁y.symm⟩
      · exact hkill0.1 ⟨y, hyBk, w₁, hw₁, hw₁y.symm⟩
      · exact hk₀ rfl
  · have hB0_eq1 : (B 0).ncard = 1 := by omega
    by_cases hB1_ge2 : 2 ≤ (B 1).ncard
    · -- CASE B: |B 0| = 1 ∧ 2 ≤ |B 1| ≤ |B 2|
      have hB2_ge2 : 2 ≤ (B 2).ncard := le_trans hB1_ge2 hB1_le_B2
      have try_B1 : ∀ {u : V}, u ∈ B 1 → (G.induce (B 1 \ {u})).Connected →
          Hits G u ((B 1 ∪ B 0)ᶜ) → AtMostOneMiss G (B 1) u A →
          ¬ Join G (B 0) (B 2) ∧ ¬ Join G (B 1 \ {u}) (B 0) ∧ ¬ Join G (B 1 \ {u}) (B 2) := by
        intro u hu hnc hhit hm_u
        rcases classify_noncut_move G hM hspan 1 (B 0) hm_u hhit with
          ⟨i₀, hhitA, hmiss⟩ | ⟨hall, k₀, hk₀, y, ⟨hyBk, hynotB0⟩, huy⟩
        · have hk1 := move_to_A_kills_eB 1 i₀ hu hnc hhitA hmiss
          exact ⟨by simpa using hk1 0 2 (by decide),
                 by simpa using hk1 1 0 (by decide),
                 by simpa using hk1 1 2 (by decide)⟩
        · exfalso
          fin_cases k₀
          · exact hynotB0 hyBk
          · exact hk₀ rfl
          · obtain ⟨hv', hcards, _⟩ :=
              move_B_to_B_valid G hM hspan 1 2 (by decide) hu hnc ⟨y, hyBk, huy⟩ hall
            let B' : Fin 3 → Set V := fun j => if j = 1 then B 1 \ {u} else if j = (2 : Fin 3) then B 2 ∪ {u} else B j
            have hphi_lt : phi ⟨A, B'⟩ < phi ⟨A, B⟩ := by
              dsimp only [phi, B']
              have hc0 := hcards 0; have hc1 := hcards 1; have hc2 := hcards 2
              obtain ⟨m1, hm1⟩ : ∃ m1, (B 1).ncard = m1 + 2 := Nat.exists_eq_add_of_le' hB1_ge2
              simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at hc0 hc1 hc2 ⊢
              rw [hc1, hc2, hm1, show m1 + 2 - 1 = m1 + 1 from rfl]; nlinarith
            exact hphi_lt.not_ge (hmin ⟨A, B'⟩ hv')
      obtain ⟨u₁, hu₁, u₂, hu₂, hne_u, hnc_u₁, hnc_u₂, hhit_u₁, hhit_u₂, hm_u₁⟩ :=
        two_noncut_ordered 1 (B 0) hB1_ge2 (hM.b_disj 1 0 (by decide)) (by omega)
          (hout_of_sub_B _ (Set.union_subset (fun x hx => Or.inl (Or.inr hx))
            (fun x hx => Or.inl (Or.inl hx))))
      obtain ⟨hno_B0_B2, hno_u1_B0, hno_u1_B2⟩ := try_B1 hu₁ hnc_u₁ hhit_u₁ hm_u₁
      have hu₁_hits_02 : Hits G u₁ (B 0) ∨ Hits G u₁ (B 2) := by
        obtain ⟨j₁, j₂, hj, x, hx, y, hy, hxy⟩ := heB
        fin_cases j₁ <;> fin_cases j₂
        · exact absurd rfl hj
        · by_cases hyu : y = u₁
          · exact Or.inl ⟨x, hx, hyu ▸ hxy.symm⟩
          · exact absurd ⟨y, ⟨hy, hyu⟩, x, hx, hxy.symm⟩ hno_u1_B0
        · exact absurd ⟨x, hx, y, hy, hxy⟩ hno_B0_B2
        · by_cases hxu : x = u₁
          · exact Or.inl ⟨y, hy, hxu ▸ hxy⟩
          · exact absurd ⟨x, ⟨hx, hxu⟩, y, hy, hxy⟩ hno_u1_B0
        · exact absurd rfl hj
        · by_cases hxu : x = u₁
          · exact Or.inr ⟨y, hy, hxu ▸ hxy⟩
          · exact absurd ⟨x, ⟨hx, hxu⟩, y, hy, hxy⟩ hno_u1_B2
        · exact absurd ⟨y, hy, x, hx, hxy.symm⟩ hno_B0_B2
        · by_cases hyu : y = u₁
          · exact Or.inr ⟨x, hx, hyu ▸ hxy.symm⟩
          · exact absurd ⟨y, ⟨hy, hyu⟩, x, hx, hxy.symm⟩ hno_u1_B2
        · exact absurd rfl hj
      have hnot_m_u₂ : ¬ AtMostOneMiss G (B 1) u₂ A := by
        intro hm_u₂
        obtain ⟨_, hno_u2_B0, hno_u2_B2⟩ := try_B1 hu₂ hnc_u₂ hhit_u₂ hm_u₂
        rcases hu₁_hits_02 with hh0 | hh2
        · exact hno_u2_B0 ⟨u₁, ⟨hu₁, hne_u⟩, hh0⟩
        · exact hno_u2_B2 ⟨u₁, ⟨hu₁, hne_u⟩, hh2⟩
      have hdisj_B2_u1 : Disjoint (B 2) {u₁} :=
        Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hM.b_disj 1 2 (by decide)) hu₁)
      have try_B2 : ∀ {w : V}, w ∈ B 2 → (G.induce (B 2 \ {w})).Connected →
          Hits G w ((B 2 ∪ {u₁})ᶜ) → AtMostOneMiss G (B 2) w A →
          ¬ Join G (B 0) (B 1) ∧ ¬ Join G (B 1) (B 2 \ {w}) := by
        intro w hw hnc hhit hm_w
        rcases classify_noncut_move G hM hspan 2 {u₁} hm_w hhit with
          ⟨i₀, hhitA, hmiss⟩ | ⟨_, k₀, hk₀, y, ⟨hyBk, hynotu₁⟩, hwy⟩
        · have hk2 := move_to_A_kills_eB 2 i₀ hw hnc hhitA hmiss
          exact ⟨by simpa using hk2 0 1 (by decide),
                 by simpa using hk2 1 2 (by decide)⟩
        · exfalso
          fin_cases k₀
          · exact hno_B0_B2 ⟨y, hyBk, w, hw, hwy.symm⟩
          · exact hno_u1_B2 ⟨y, ⟨hyBk, hynotu₁⟩, w, hw, hwy.symm⟩
          · exact hk₀ rfl
      obtain ⟨w₁, hw₁, w₂, hw₂, hne_w, hnc_w₁, hnc_w₂, hhit_w₁, hhit_w₂, hm_w₁⟩ :=
        two_noncut_ordered 2 {u₁} hB2_ge2 hdisj_B2_u1 (by simp)
          (hout_of_sub_B _ (Set.union_subset (fun x hx => Or.inr hx)
            (Set.singleton_subset_iff.mpr (Or.inl (Or.inr hu₁)))))
      obtain ⟨hno_B0_B1, hno_B1_w1⟩ := try_B2 hw₁ hnc_w₁ hhit_w₁ hm_w₁
      have hu₁_hits_B2 : Hits G u₁ (B 2) :=
        hu₁_hits_02.resolve_left (fun hh0 => hno_B0_B1 (join_symm G ⟨u₁, hu₁, hh0⟩))
      have hadj_u1_w1 : G.Adj u₁ w₁ := by
        obtain ⟨y, hyB2, huy⟩ := hu₁_hits_B2
        by_cases hyw : y = w₁
        · exact hyw ▸ huy
        · exact False.elim (hno_B1_w1 ⟨u₁, hu₁, y, ⟨hyB2, hyw⟩, huy⟩)
      have hnot_m_w₂ : ¬ AtMostOneMiss G (B 2) w₂ A := by
        intro hm_w₂
        obtain ⟨_, hno_B1_w2⟩ := try_B2 hw₂ hnc_w₂ hhit_w₂ hm_w₂
        exact hno_B1_w2 ⟨u₁, hu₁, w₁, ⟨hw₁, hne_w⟩, hadj_u1_w1⟩
      obtain ⟨p₁, p₂, hp, hnp₁, hnp₂⟩ := not_atMostOneMiss_pairs G hnot_m_u₂
      obtain ⟨q₁, q₂, hq, hnq₁, hnq₂⟩ := not_atMostOneMiss_pairs G hnot_m_w₂
      obtain ⟨i₀, hip, hiq⟩ := two_pairs_fin3_inter p₁ p₂ q₁ q₂ hp hq
      have hn1 : ¬ Join G (B 1 \ {u₂}) (A i₀) := by rcases hip with rfl | rfl <;> assumption
      have hn2 : ¬ Join G (B 2 \ {w₂}) (A i₀) := by rcases hiq with rfl | rfl <;> assumption
      let S : Set V := B 0 ∪ ({u₂} ∪ {w₂})
      have hSB : S ⊆ B 0 ∪ B 1 ∪ B 2 := by
        intro x hx
        rcases hx with hx0 | rfl | rfl
        · exact Or.inl (Or.inl hx0)
        · exact Or.inl (Or.inr hu₂)
        · exact Or.inr hw₂
      have hScard : S.ncard ≤ 4 := by
        dsimp only [S]
        have h1 := Set.ncard_union_le (B 0) ({u₂} ∪ {w₂})
        have h2 := Set.ncard_union_le ({u₂} : Set V) {w₂}
        rw [Set.ncard_singleton, Set.ncard_singleton] at h2
        omega
      refine no_a_isolated_by_four G hk hM hspan hnoA i₀ S hSB hScard ?_
      intro j
      fin_cases j
      · intro ⟨x, _, y, ⟨hy0, hynotS⟩, _⟩
        exact hynotS (Or.inl hy0)
      · intro hj1
        exact hn1 (join_symm G (join_mono G Set.Subset.rfl
          (fun y hy => ⟨hy.1, fun h => hy.2 (Or.inr (Or.inl h))⟩) hj1))
      · intro hj2
        exact hn2 (join_symm G (join_mono G Set.Subset.rfl
          (fun y hy => ⟨hy.1, fun h => hy.2 (Or.inr (Or.inr h))⟩) hj2))
    · -- CASE C: |B 0| = 1 ∧ |B 1| = 1 ∧ 3 ≤ |B 2|
      have hB1_eq1 : (B 1).ncard = 1 := by omega
      have hB2_ge2 : 2 ≤ (B 2).ncard := by omega
      have hB2_all : ∀ u ∈ B 2, ∀ i : Fin 3, Join G (B 2 \ {u}) (A i) := by
        intro u hu i₀
        by_contra hnj
        let S : Set V := B 0 ∪ B 1 ∪ {u}
        have hSB : S ⊆ B 0 ∪ B 1 ∪ B 2 := by
          intro x hx
          rcases hx with (hx0 | hx1) | rfl
          · exact Or.inl (Or.inl hx0)
          · exact Or.inl (Or.inr hx1)
          · exact Or.inr hu
        have hScard : S.ncard ≤ 4 := by
          dsimp only [S]
          have h1 := Set.ncard_union_le (B 0 ∪ B 1) {u}
          have h2 := Set.ncard_union_le (B 0) (B 1)
          rw [Set.ncard_singleton] at h1
          omega
        refine no_a_isolated_by_four G hk hM hspan hnoA i₀ S hSB hScard ?_
        intro j
        fin_cases j
        · intro ⟨_, _, y, ⟨hy0, hynotS⟩, _⟩; exact hynotS (Or.inl (Or.inl hy0))
        · intro ⟨_, _, y, ⟨hy1, hynotS⟩, _⟩; exact hynotS (Or.inl (Or.inr hy1))
        · intro hj2
          exact hnj (join_symm G (join_mono G Set.Subset.rfl
            (fun y hy => ⟨hy.1, fun h => hy.2 (Or.inr h)⟩) hj2))
      have hdisj_B2_01 : Disjoint (B 2) (B 0 ∪ B 1) :=
        Set.disjoint_union_right.mpr ⟨hM.b_disj 2 0 (by decide), hM.b_disj 2 1 (by decide)⟩
      have hF01_le3 : (B 0 ∪ B 1).ncard ≤ 3 := by
        have := Set.ncard_union_le (B 0) (B 1); omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hne_u, hnc_u₁, hnc_u₂, hhit_u₁, hhit_u₂⟩ :=
        two_noncut_avoiding G hk (hM.b_conn 2) hB2_ge2 hdisj_B2_01 hF01_le3
          (hout_of_sub_B _ (fun x hx => by
            rcases hx with hx2 | hx0 | hx1
            · exact Or.inr hx2
            · exact Or.inl (Or.inl hx0)
            · exact Or.inl (Or.inr hx1)))
      have kill_C : ∀ {u : V}, u ∈ B 2 → (G.induce (B 2 \ {u})).Connected →
          Hits G u ((B 2 ∪ (B 0 ∪ B 1))ᶜ) →
          ¬ Join G (B 0) (B 1) ∧ ¬ Join G (B 0) (B 2 \ {u}) ∧ ¬ Join G (B 1) (B 2 \ {u}) := by
        intro u hu hnc hhit
        have hm_u : AtMostOneMiss G (B 2) u A := ⟨0, fun i _ => hB2_all u hu i⟩
        rcases classify_noncut_move G hM hspan 2 (B 0 ∪ B 1) hm_u hhit with
          ⟨i₀, hhitA, hmiss⟩ | ⟨_, k₀, hk₀, y, ⟨hyBk, hynot01⟩, _⟩
        · have hk2 := move_to_A_kills_eB 2 i₀ hu hnc hhitA hmiss
          exact ⟨by simpa using hk2 0 1 (by decide),
                 by simpa using hk2 0 2 (by decide),
                 by simpa using hk2 1 2 (by decide)⟩
        · exfalso
          fin_cases k₀
          · exact hynot01 (Or.inl hyBk)
          · exact hynot01 (Or.inr hyBk)
          · exact hk₀ rfl
      obtain ⟨hno_01, hno_0_u1, hno_1_u1⟩ := kill_C hu₁ hnc_u₁ hhit_u₁
      obtain ⟨_, hno_0_u2, hno_1_u2⟩ := kill_C hu₂ hnc_u₂ hhit_u₂
      obtain ⟨j₁, j₂, hj, x, hx, y, hy, hxy⟩ := heB
      fin_cases j₁ <;> fin_cases j₂
      · exact hj rfl
      · exact hno_01 ⟨x, hx, y, hy, hxy⟩
      · by_cases hyu1 : y = u₁
        · exact hno_0_u2 ⟨x, hx, y, ⟨hy, hyu1 ▸ hne_u⟩, hxy⟩
        · exact hno_0_u1 ⟨x, hx, y, ⟨hy, hyu1⟩, hxy⟩
      · exact hno_01 ⟨y, hy, x, hx, hxy.symm⟩
      · exact hj rfl
      · by_cases hyu1 : y = u₁
        · exact hno_1_u2 ⟨x, hx, y, ⟨hy, hyu1 ▸ hne_u⟩, hxy⟩
        · exact hno_1_u1 ⟨x, hx, y, ⟨hy, hyu1⟩, hxy⟩
      · by_cases hxu1 : x = u₁
        · exact hno_0_u2 ⟨y, hy, x, ⟨hx, hxu1 ▸ hne_u⟩, hxy.symm⟩
        · exact hno_0_u1 ⟨y, hy, x, ⟨hx, hxu1⟩, hxy.symm⟩
      · by_cases hxu1 : x = u₁
        · exact hno_1_u2 ⟨y, hy, x, ⟨hx, hxu1 ▸ hne_u⟩, hxy.symm⟩
        · exact hno_1_u1 ⟨y, hy, x, ⟨hx, hxu1⟩, hxy.symm⟩
      · exact hj rfl

end GraphHelpers


private lemma edge_to_parent {V : Type} (G : SimpleGraph V) (U : Set V)
    (e : (G.induce U).edgeSet) : Sym2.map Subtype.val e.1 ∈ G.edgeSet := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    simpa [SimpleGraph.mem_edgeSet] using he

private lemma isPlanar_induce {V : Type} (G : SimpleGraph V) (U : Set V)
    (hG : IsPlanar G) : IsPlanar (G.induce U) := by
  rcases hG with ⟨pos, arc, hpos, harc_inj, harc_end, harc_v, harc_disj⟩
  let φ : (G.induce U).edgeSet → G.edgeSet :=
    fun e => ⟨Sym2.map Subtype.val e.1, edge_to_parent G U e⟩
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ h
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
  refine ⟨fun u => pos u.1, fun e => arc (φ e), ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ h
    exact Subtype.ext (hpos h)
  · intro e
    exact harc_inj (φ e)
  · intro e
    have hend := harc_end (φ e)
    simpa [φ, Sym2.map_map] using hend
  · intro e t ht u
    exact harc_v (φ e) t ht u.1
  · intro e f hef s t hs ht
    exact harc_disj (φ e) (φ f) (fun h => hef (hφ_inj h)) s t hs ht

private lemma exists_adj_outside_k {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : IsKVertexConnected G k) (X : Finset V) (hX : X.card < k) (v : V) (hv : v ∉ X) :
    ∃ u : V, u ∉ X ∧ G.Adj v u := by
  classical
  have hlt : (insert v X).card < Fintype.card V := by
    have := Finset.card_insert_le v X
    have := hk.1
    omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ insert v X := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset V) ⊆ insert v X := fun x _ => hcon x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  rw [Finset.mem_insert, not_or] at hw
  have hconn := hk.2 X hX
  have hvX : v ∈ ((X : Set V)ᶜ) := by simpa using hv
  have hwX : w ∈ ((X : Set V)ᶜ) := by simpa using hw.2
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hvX⟩ ⟨w, hwX⟩
  have hne : (⟨v, hvX⟩ : ((X : Set V)ᶜ : Set V)) ≠ ⟨w, hwX⟩ := by
    intro h
    exact hw.1 (congrArg Subtype.val h).symm
  obtain ⟨z, hz⟩ := OMA.R_opg_high_connectivity_no_k_n_R1.exists_adj_of_walk p hne
  refine ⟨z.1, ?_, ?_⟩
  · exact fun h => z.2 (Finset.mem_coe.mpr h)
  · simpa using hz

private lemma minor_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (hk : IsKVertexConnected G 3) : IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  have hpos : 0 < Fintype.card V := by have := hk.1; omega
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨b, -, hab⟩ := exists_adj_outside_k G hk ∅ (by simp) a (by simp)
  obtain ⟨c, hcb, hac⟩ := exists_adj_outside_k G hk {b} (by simp) a (by simpa using hab.ne)
  obtain ⟨d, hda, hbd⟩ := exists_adj_outside_k G hk {a} (by simp) b (by simpa using hab.ne.symm)
  rw [Finset.mem_singleton] at hcb hda
  let R : Set V := (({a, b} : Finset V) : Set V)ᶜ
  have hcR : c ∈ R := by
    simp only [R, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hac.ne.symm, hcb⟩
  have hdR : d ∈ R := by
    simp only [R, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hda, hbd.ne.symm⟩
  have haR : a ∉ R := by simp [R]
  have hbR : b ∉ R := by simp [R]
  have hRconn : (G.induce R).Connected := hk.2 {a, b} (by
    have := Finset.card_le_two (a := a) (b := b)
    omega)
  refine ⟨![{a}, {b}, R], ?_, ?_, ?_, ?_⟩
  · intro w
    fin_cases w
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · exact ⟨c, hcR⟩
  · intro w w' hww'
    fin_cases w <;> fin_cases w' <;> simp_all [Set.disjoint_singleton_left,
      Set.disjoint_singleton_right, hab.ne, hab.ne.symm]
  · intro w
    fin_cases w
    · exact single_connected G a
    · exact single_connected G b
    · exact hRconn
  · intro w w' hww'
    have hne : w ≠ w' := (SimpleGraph.top_adj w w').mp hww'
    fin_cases w <;> fin_cases w'
    · exact absurd rfl hne
    · exact ⟨a, rfl, b, rfl, hab⟩
    · exact ⟨a, rfl, c, hcR, hac⟩
    · exact ⟨b, rfl, a, rfl, hab.symm⟩
    · exact absurd rfl hne
    · exact ⟨b, rfl, d, hdR, hbd⟩
    · exact ⟨c, hcR, a, rfl, hac.symm⟩
    · exact ⟨d, hdR, b, rfl, hbd.symm⟩
    · exact absurd rfl hne

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R1.H1 := by
  intro hFour hKur n h3 h5
  interval_cases n
  · refine ⟨0, fun V _ G _ hk hno => ?_⟩
    exact absurd (minor_three G hk) hno
  · refine ⟨0, fun V _ G _ hk hno => ?_⟩
    exact absurd (hFour V G hk) hno
  · refine ⟨0, fun V _ G _ hk hnoK5 => ?_⟩
    have hnoK33 : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G :=
      fun hK33 => hnoK5 (five_connected_k33_minor_imp_k5_minor G hk hK33)
    exact ⟨∅, rfl, isPlanar_induce G (((∅ : Finset V) : Set V)ᶜ) (hKur V G hnoK5 hnoK33)⟩

end OMA.R_opg_high_connectivity_no_k_n_R1_H1_R2

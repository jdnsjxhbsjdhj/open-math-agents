import OMAReductions.R_mo_462593_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Recursive reduction `mo-462593.R1.H2.R1.H1.R1` of `mo-462593.R1.H2.R1.H1`.

We decompose the construction of the finitely presented lattice `G` on `T 0 × T 1` with
`A_4`/`D_6` stabilizers, exact `V_4`/`C_3`/`S_3` fusion, and normal generation by an infinite
simple group `S` into three independent hypotheses:

1. `H1`: Burger-Mozes (2000, Theorem 6.3) existence of a finitely presented torsion-free infinite
   simple group `S` acting color-preservingly and cocompactly on a product of two 2-colored
   regular locally finite trees of degrees at least 6 with nontrivial projections.
2. `H2`: Pure finite-group torsion-fusion core: existence of isomorphic `V_4` and `C_3` subgroups
   inside `A_4` and `D_6` together with two distinct `S_3` subgroups inside `D_6`.
3. `H3`: Complex-of-groups lattice extension: any cocompact free color-preserving lattice `S` on
   a product of two regular trees of degrees at least 6, together with any `A_4`/`D_6`/`S_3`
   fusion data, extends to a finitely presented faithful cocompact locally 2-transitive lattice
   `G` on a product of two trees `T 0 × T 1` (embedding `U 0 × U 1` equivariantly) with joint
   stabilizers conjugate into `A_4`, `D_6`, or `S_3`, realizing the four conjugacies and normal
   generation by `S`.

Inside `theorem main`, we formally prove:
- every nonempty tree of degree at least 2 is infinite via a non-backtracking ray,
- every cocompact action on `U 0 × U 1` with infinite `U 1` has infinite vertex stabilizers in
  each factor,
- every locally 2-transitive color-preserving action on a 2-colored tree is transitive on each
  color class,
- non-discreteness of `ρ i (G)` at every vertex of `T 0` and `T 1` from simplicity of `S` and the
  equivariant embedding `U i → V i`, and
- full `A_4`/`D_6` joint-stabilizer coverage and `V_4`, `C_3`, `S_3` subgroup fusion in `G`.
-/

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1

open Function Equiv Subgroup

/-- Every nonempty tree in which every vertex has at least 2 neighbors is infinite. -/
private lemma infinite_of_tree_deg_ge_two {V : Type} {T : SimpleGraph V}
    (hTree : T.IsTree) (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 2 ≤ Nat.card (T.neighborSet v)) :
    Infinite V := by
  classical
  obtain ⟨v0⟩ := hTree.connected.nonempty
  have hnext : ∀ u v : V, ∃ w : V, T.Adj v w ∧ w ≠ u := by
    intro u v
    by_contra hno
    push Not at hno
    have hsub : Set.range (Subtype.val : T.neighborSet v → V) ⊆ ({u} : Set V) := by
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      exact Set.mem_singleton_iff.mpr (hno w hw)
    have _ : Finite (T.neighborSet v) := (hDeg v).1.to_subtype
    have hle : Nat.card (T.neighborSet v) ≤ Nat.card ({u} : Set V) := by
      rw [← Nat.card_range_of_injective (Subtype.val_injective : Injective
        (Subtype.val : T.neighborSet v → V))]
      exact Nat.card_mono (Set.toFinite _) hsub
    have h1 : Nat.card ({u} : Set V) = 1 := by simp
    have h2 := (hDeg v).2
    omega
  let step : V × V → V × V := fun p => (p.2, (hnext p.1 p.2).choose)
  let rayPair : ℕ → V × V := fun n => Nat.rec (v0, (hnext v0 v0).choose) (fun _ p => step p) n
  let f : ℕ → V := fun n => (rayPair n).1
  have hadj : ∀ n, T.Adj (f n) (f (n + 1)) := by
    intro n
    cases n with
    | zero => exact (hnext v0 v0).choose_spec.1
    | succ k => exact (hnext (rayPair k).1 (rayPair k).2).choose_spec.1
  have hnoback : ∀ n, f (n + 2) ≠ f n := by
    intro n
    exact (hnext (rayPair n).1 (rayPair n).2).choose_spec.2
  have hwalk : ∀ d a : ℕ, ∃ p : T.Walk (f a) (f (a + d)), p.IsPath ∧
      (d = 0 ∨ ∃ (p' : T.Walk (f (a + 1)) (f (a + d))),
        p = SimpleGraph.Walk.cons (hadj a) p') := by
    intro d
    induction d with
    | zero =>
      intro a
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, Or.inl rfl⟩
    | succ d ih =>
      intro a
      obtain ⟨p, hp, hshape⟩ := ih (a + 1)
      have hnotmem : f a ∉ p.support := by
        intro hmem
        rcases hshape with rfl | ⟨p', rfl⟩
        · have hpnil : p = SimpleGraph.Walk.nil :=
            (hTree.existsUnique_path (f (a + 1)) (f (a + 1))).unique hp SimpleGraph.Walk.IsPath.nil
          rw [hpnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
          exact (hadj a).ne hmem
        · have htu : (SimpleGraph.Walk.cons (hadj (a + 1)) p').takeUntil (f a) hmem =
              (hadj a).symm.toWalk :=
            (hTree.existsUnique_path (f (a + 1)) (f a)).unique
              (hp.takeUntil hmem) (hadj a).symm.isPath_toWalk
          have hmem' : f a ∈ p'.support := by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            exact hmem.resolve_left (hadj a).ne
          rw [SimpleGraph.Walk.takeUntil_cons hmem' (hadj a).ne.symm] at htu
          have hsup := congrArg SimpleGraph.Walk.support htu
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
            SimpleGraph.Walk.support_nil, List.cons.injEq] at hsup
          have hsup2 : f (a + 2) :: (p'.takeUntil (f a) hmem').support.tail = [f a] := by
            rw [SimpleGraph.Walk.cons_tail_support]
            exact hsup.2
          exact hnoback a (List.cons.inj hsup2).1
      have hEq : f (a + 1 + d) = f (a + (d + 1)) := congrArg f (show a + 1 + d = a + (d + 1) by omega)
      generalize hz : f (a + (d + 1)) = z at hEq ⊢
      subst hEq
      exact ⟨SimpleGraph.Walk.cons (hadj a) p, SimpleGraph.Walk.IsPath.cons hp hnotmem,
        Or.inr ⟨p, rfl⟩⟩
  refine Infinite.of_injective f ?_
  intro m n hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    obtain ⟨p, hp, hshape⟩ := hwalk (d + 1) m
    rcases hshape with h0 | ⟨p', rfl⟩
    · exact Nat.succ_ne_zero d h0
    · have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hend : f (m + (d + 1)) ∈ p'.support := SimpleGraph.Walk.end_mem_support p'
      rw [show m + d + 1 = m + (d + 1) by omega] at hmn
      exact hnd.1 (Eq.subst (motive := fun x => x ∈ p'.support) hmn.symm hend)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    obtain ⟨p, hp, hshape⟩ := hwalk (d + 1) n
    rcases hshape with h0 | ⟨p', rfl⟩
    · exact Nat.succ_ne_zero d h0
    · have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hend : f (n + (d + 1)) ∈ p'.support := SimpleGraph.Walk.end_mem_support p'
      rw [show n + d + 1 = n + (d + 1) by omega] at hmn
      exact hnd.1 (Eq.subst (motive := fun x => x ∈ p'.support) hmn hend)

/-- For a cocompact action of `S` on `U0 × U1` with `Infinite U1`, every vertex stabilizer
`{s : S // σ0 s u0 = u0}` is infinite. -/
private lemma infinite_stab_of_cocompact
    {S U0 U1 : Type} [Group S] [Infinite U1]
    (σ0 : S →* Perm U0) (σ1 : S →* Perm U1)
    (hCoc : ∃ E : Finset (U0 × U1), ∀ u v, ∃ s : S, (σ0 s u, σ1 s v) ∈ E)
    (u0 : U0) : Infinite {s : S // σ0 s u0 = u0} := by
  classical
  rcases hCoc with ⟨E, hE⟩
  let pick : U1 → S := fun u1 => (hE u0 u1).choose
  let tag : U1 → E := fun u1 => ⟨(σ0 (pick u1) u0, σ1 (pick u1) u1), (hE u0 u1).choose_spec⟩
  have hfib : ∃ e : E, Set.Infinite (tag ⁻¹' {e}) := by
    by_contra hno
    push Not at hno
    have hfin : (Set.univ : Set U1).Finite := by
      have hun : (Set.univ : Set U1) = ⋃ e : E, tag ⁻¹' {e} := by
        ext u1
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, true_iff]
        exact ⟨tag u1, rfl⟩
      rw [hun]
      exact Set.finite_iUnion hno
    have _ : Finite U1 := Set.finite_univ_iff.mp hfin
    exact not_finite U1
  rcases hfib with ⟨e, he_inf⟩
  have _ : Infinite (tag ⁻¹' {e}) := he_inf.to_subtype
  obtain ⟨u1_0, hu1_0⟩ := he_inf.nonempty
  let s0 : S := pick u1_0
  have hs0_0 : σ0 s0 u0 = e.1.1 := congrArg (fun x : E => x.1.1) hu1_0
  refine Infinite.of_injective
    (fun x : tag ⁻¹' {e} =>
      (⟨s0⁻¹ * pick x.1, by
        have hx0 : σ0 (pick x.1) u0 = e.1.1 := congrArg (fun y : E => y.1.1) x.2
        simp only [map_mul, map_inv, Perm.mul_apply, hx0, ← hs0_0]
        exact (σ0 s0).symm_apply_apply u0⟩ : {s : S // σ0 s u0 = u0})) ?_
  intro x y hxy
  have heq : s0⁻¹ * pick x.1 = s0⁻¹ * pick y.1 := congrArg Subtype.val hxy
  have hpick : pick x.1 = pick y.1 := mul_left_cancel heq
  have hx1 : σ1 (pick x.1) x.1 = e.1.2 := congrArg (fun z : E => z.1.2) x.2
  have hy1 : σ1 (pick y.1) y.1 = e.1.2 := congrArg (fun z : E => z.1.2) y.2
  rw [hpick] at hx1
  exact Subtype.ext ((σ1 (pick y.1)).injective (hx1.trans hy1.symm))

/-- Every 2-colored tree with degree at least 2 contains vertices of both colors. -/
private lemma exists_color_of_tree {V : Type} {T : SimpleGraph V} {c : V → Bool}
    (hTree : T.IsTree) (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 2 ≤ Nat.card (T.neighborSet v))
    (b : Bool) : ∃ v : V, c v = b := by
  obtain ⟨u⟩ := hTree.connected.nonempty
  by_cases hcu : c u = b
  · exact ⟨u, hcu⟩
  · have hne : (T.neighborSet u).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcard : Nat.card (T.neighborSet u) = 0 := by simp [hempty]
      have h2 := (hDeg u).2
      omega
    obtain ⟨v, hv⟩ := hne
    have hdiff := hc u v hv
    refine ⟨v, ?_⟩
    cases hcu' : c u <;> cases hcv' : c v <;> cases b <;> simp_all

/-- Every color-preserving locally 2-transitive action on a 2-colored tree with degree at least 6
is transitive on each color class. -/
private lemma trans_same_color_of_loc2trans
    {G V : Type} [Group G] {T : SimpleGraph V} {c : V → Bool} {ρ : G →* Perm V}
    (hTree : T.IsTree) (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 6 ≤ Nat.card (T.neighborSet v))
    (h2t : ∀ v a b a' b', T.Adj v a → T.Adj v b → a ≠ b →
      T.Adj v a' → T.Adj v b' → a' ≠ b' →
      ∃ g, ρ g v = v ∧ ρ g a = a' ∧ ρ g b = b')
    {u w : V} (hcuw : c u = c w) : ∃ g : G, ρ g u = w := by
  have hstep2 : ∀ x y z : V, T.Adj x y → T.Adj y z → ∃ g : G, ρ g x = z := by
    intro x y z hxy hyz
    by_cases hxz : x = z
    · exact ⟨1, by simp [hxz]⟩
    · have _ : Finite (T.neighborSet y) := (hDeg y).1.to_subtype
      have ⟨⟨b, hb⟩, hbx, hbz⟩ : ∃ b : T.neighborSet y, b.1 ≠ x ∧ b.1 ≠ z := by
        by_contra hno
        push Not at hno
        have hsub : Set.range (Subtype.val : T.neighborSet y → V) ⊆ ({x, z} : Set V) := by
          rintro _ ⟨⟨b, hb⟩, rfl⟩
          by_cases h1 : b = x
          · exact Or.inl h1
          · exact Or.inr (hno ⟨b, hb⟩ h1)
        have hle : Nat.card (T.neighborSet y) ≤ Nat.card ({x, z} : Set V) := by
          rw [← Nat.card_range_of_injective (Subtype.val_injective : Injective
            (Subtype.val : T.neighborSet y → V))]
          exact Nat.card_mono (Set.toFinite _) hsub
        have h2 : Nat.card ({x, z} : Set V) ≤ 2 := by
          classical
          have hfin2 : ({x, z} : Set V) = (({x, z} : Finset V) : Set V) := by simp
          rw [hfin2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
          exact Finset.card_le_two
        have h6 := (hDeg y).2
        omega
      obtain ⟨g, _, hga, _⟩ := h2t y x b z b hxy.symm hb hbx.symm hyz hb hbz.symm
      exact ⟨g, hga⟩
  have hwalk : ∀ n : ℕ, ∀ {a b : V} (p : T.Walk a b), p.length = n → Even n →
      ∃ g : G, ρ g a = b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b p hlen hev
      cases p with
      | nil => exact ⟨1, by simp⟩
      | @cons _ y _ hxy p' =>
        cases p' with
        | nil =>
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
          subst hlen
          exact False.elim (by simp at hev)
        | @cons _ w _ hyw p'' =>
          have hlen' : p''.length + 2 = n := by
            simpa [SimpleGraph.Walk.length_cons] using hlen
          have hev'' : Even p''.length := by
            rcases hev with ⟨k, hk⟩
            exact ⟨k - 1, by omega⟩
          obtain ⟨g1, hg1⟩ := hstep2 a y w hxy hyw
          obtain ⟨g2, hg2⟩ := ih p''.length (by omega) p'' rfl hev''
          exact ⟨g2 * g1, by simp [map_mul, hg1, hg2]⟩
  obtain ⟨p⟩ := hTree.connected u w
  have hev : Even p.length := by
    have hpar : ∀ {a b : V} (q : T.Walk a b), c a = c b ↔ Even q.length := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y z hxy q' ih =>
        have hne : c x ≠ c y := hc x y hxy
        simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
        cases hcx : c x <;> cases hcy : c y <;> cases hcz : c z <;> simp_all
    exact (hpar p).mp hcuw
  exact hwalk p.length p rfl hev

/-- Non-discreteness at every vertex from a simple subgroup with equivariant embedding of an
infinite-stabilizer action on a 2-colored tree. -/
private lemma nondiscrete_of_simple_emb
    {G S U V : Type} [Group G] [Group S] [IsSimpleGroup S]
    {T : SimpleGraph V} {c : V → Bool} {ρ : G →* Perm V}
    (hTree : T.IsTree) (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 6 ≤ Nat.card (T.neighborSet v))
    (h2t : ∀ v a b a' b', T.Adj v a → T.Adj v b → a ≠ b →
      T.Adj v a' → T.Adj v b' → a' ≠ b' →
      ∃ g, ρ g v = v ∧ ρ g a = a' ∧ ρ g b = b')
    {d : U → Bool} {σ : S →* Perm U} (hσnt : σ ≠ 1)
    (φ : S →* G) (emb : U → V) (hemb_inj : Injective emb)
    (hemb_col : ∀ u, c (emb u) = d u) (hemb_eq : ∀ s u, ρ (φ s) (emb u) = emb (σ s u))
    (hcol : ∀ b : Bool, ∃ u : U, d u = b)
    (hstab_inf : ∀ u : U, Infinite {s : S // σ s u = u})
    (v : V) :
    Infinite (Set.range (fun g : {g : G // ρ g v = v} => ρ g.1)) := by
  have hnt : ρ.comp φ ≠ 1 := by
    intro htriv
    apply hσnt
    ext s u
    have h1 : ρ (φ s) (emb u) = emb u := by
      have := DFunLike.congr_fun htriv s
      simp only [MonoidHom.comp_apply, MonoidHom.one_apply] at this
      rw [this]
      rfl
    rw [hemb_eq s u] at h1
    exact hemb_inj h1
  have hinj : Injective (ρ.comp φ) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (ρ.comp φ).ker (ρ.comp φ).normal_ker with
      hbot | htop
    · exact hbot
    · exfalso
      apply hnt
      refine DFunLike.ext _ _ fun s => ?_
      have hs : s ∈ (ρ.comp φ).ker := by rw [htop]; trivial
      exact MonoidHom.mem_ker.mp hs
  obtain ⟨u0, hu0⟩ := hcol (c v)
  have hcv : c (emb u0) = c v := (hemb_col u0).trans hu0
  obtain ⟨g0, hg0⟩ := trans_same_color_of_loc2trans hTree hc hDeg h2t hcv
  have _ : Infinite {s : S // σ s u0 = u0} := hstab_inf u0
  refine Infinite.of_injective
    (fun s : {s : S // σ s u0 = u0} =>
      (⟨ρ (g0 * φ s.1 * g0⁻¹),
        ⟨⟨g0 * φ s.1 * g0⁻¹, by
          simp only [map_mul, map_inv, Perm.mul_apply]
          have hinv : (ρ g0)⁻¹ v = emb u0 := by rw [← hg0]; exact (ρ g0).symm_apply_apply (emb u0)
          rw [hinv, hemb_eq s.1 u0, s.2, hg0]⟩, rfl⟩⟩ :
        Set.range (fun g : {g : G // ρ g v = v} => ρ g.1))) ?_
  intro s1 s2 h
  simp only [Subtype.mk.injEq, map_mul, map_inv] at h
  have h' : ρ (φ s1.1) = ρ (φ s2.1) := mul_right_cancel (mul_left_cancel h)
  exact Subtype.ext (hinj h')

/-- `H1`: Burger-Mozes (2000, Theorem 6.3) existence of a finitely presented torsion-free infinite
simple lattice `S` acting color-preservingly and cocompactly on a product of two 2-colored
regular locally finite trees of degrees at least 6 with nontrivial projections. -/
def H1 : Prop :=
  ∃ (S : Type) (_ : Group S), Group.IsFinitelyPresented S ∧ Infinite S ∧ IsSimpleGroup S ∧
    ∃ (U : Fin 2 → Type) (L : ∀ i, SimpleGraph (U i)) (d : ∀ i, U i → Bool)
      (σ : ∀ i, S →* Perm (U i)),
      (∀ i, (L i).IsTree ∧ (∀ u v, (L i).Adj u v → d i u ≠ d i v ∧ ∀ s, (L i).Adj (σ i s u) (σ i s v)) ∧
        (∀ s u, d i (σ i s u) = d i u) ∧
        (∃ k : ℕ, 6 ≤ k ∧ ∀ u, ((L i).neighborSet u).Finite ∧ Nat.card ((L i).neighborSet u) = k) ∧
        σ i ≠ 1) ∧
      (∀ s u v, σ 0 s u = u → σ 1 s v = v → s = 1) ∧
      (∃ E : Finset (U 0 × U 1), ∀ u v, ∃ s, (σ 0 s u, σ 1 s v) ∈ E)

/-- `H2`: Pure finite-group torsion-fusion core: existence of isomorphic order-4 and order-3
subgroups inside `A_4` and `D_6`, together with two distinct `S_3` subgroups inside `D_6`. -/
def H2 : Prop :=
  ∃ (VA CA : Subgroup (alternatingGroup (Fin 4))) (VD CD S1 S2 : Subgroup (DihedralGroup 6)),
    Nat.card VA = 4 ∧ Nonempty (VA ≃* VD) ∧
    Nat.card CA = 3 ∧ Nonempty (CA ≃* CD) ∧
    S1 ≠ S2 ∧ Nonempty (Perm (Fin 3) ≃* S1) ∧ Nonempty (Perm (Fin 3) ≃* S2)

/-- `H3`: Complex-of-groups lattice extension: any free cocompact color-preserving lattice `S` on
a product of two regular 2-colored trees of degrees at least 6 and any `A_4`/`D_6`/`S_3` fusion
data extend to a finitely presented faithful cocompact locally 2-transitive lattice `G` on a
product of two trees embedding `U 0 × U 1` equivariantly, with joint stabilizers conjugate into
`A_4`, `D_6`, or `S_3`, realizing the four subgroup conjugacies and normal generation by `S`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] (U : Fin 2 → Type) (L : ∀ i, SimpleGraph (U i))
    (d : ∀ i, U i → Bool) (σ : ∀ i, S →* Perm (U i)),
  (∀ i, (L i).IsTree ∧ (∀ u v, (L i).Adj u v → d i u ≠ d i v ∧ ∀ s, (L i).Adj (σ i s u) (σ i s v)) ∧
    (∀ s u, d i (σ i s u) = d i u) ∧ ∃ k, 6 ≤ k ∧ ∀ u, ((L i).neighborSet u).Finite ∧ Nat.card ((L i).neighborSet u) = k) →
  (∀ s u v, σ 0 s u = u → σ 1 s v = v → s = 1) →
  (∃ E : Finset (U 0 × U 1), ∀ u v, ∃ s, (σ 0 s u, σ 1 s v) ∈ E) →
  ∀ (VA CA : Subgroup (alternatingGroup (Fin 4))) (VD CD S1 S2 : Subgroup (DihedralGroup 6))
    (eV : VA ≃* VD) (e3 : CA ≃* CD) (e1 : Perm (Fin 3) ≃* S1) (e2 : Perm (Fin 3) ≃* S2),
  Nat.card VA = 4 → Nat.card CA = 3 → S1 ≠ S2 →
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
  ∃ (V : Fin 2 → Type) (T : ∀ i, SimpleGraph (V i)) (c : ∀ i, V i → Bool) (ρ : ∀ i, G →* Perm (V i))
    (jA : alternatingGroup (Fin 4) →* G) (jD : DihedralGroup 6 →* G) (jS : Perm (Fin 3) →* G)
    (φ : S →* G) (emb : ∀ i, U i → V i),
  (∀ i, (T i).IsTree ∧ (∀ u v, (T i).Adj u v → c i u ≠ c i v ∧ ∀ g, (T i).Adj (ρ i g u) (ρ i g v)) ∧
    (∀ g u, c i (ρ i g u) = c i u) ∧ (∀ v, ((T i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((T i).neighborSet v)) ∧
    (∀ v a b x y, (T i).Adj v a → (T i).Adj v b → a ≠ b → (T i).Adj v x → (T i).Adj v y → x ≠ y →
      ∃ g, ρ i g v = v ∧ ρ i g a = x ∧ ρ i g b = y) ∧
    Injective (emb i) ∧ (∀ u, c i (emb i u) = d i u) ∧ (∀ s u, ρ i (φ s) (emb i u) = emb i (σ i s u))) ∧
  (∀ g, (∀ i, ρ i g = 1) → g = 1) ∧ (∃ F : Finset (V 0 × V 1), ∀ u v, ∃ g, (ρ 0 g u, ρ 1 g v) ∈ F) ∧
  Injective jA ∧ Injective jD ∧ Injective jS ∧
  (∀ u v, ∃ g, ∃ K ∈ ({jA.range, jD.range, jS.range} : Set (Subgroup G)),
    ∀ h, ρ 0 h u = u → ρ 1 h v = v → h ∈ K.map (MulAut.conj g).toMonoidHom) ∧
  (∃ g, ∀ x : VA, g * jA x.1 * g⁻¹ = jD (eV x).1) ∧ (∃ g, ∀ x : CA, g * jA x.1 * g⁻¹ = jD (e3 x).1) ∧
  (∃ g, ∀ x, g * jS x * g⁻¹ = jD (e1 x).1) ∧ (∃ g, ∀ x, g * jS x * g⁻¹ = jD (e2 x).1) ∧
  normalClosure (Set.range φ) = ⊤

theorem main : H1 → H2 → H3 → OMA.R_mo_462593_R1_H2_R1.H1 := by
  intro h1 h2 h3
  rcases h1 with ⟨S, hS, _hFPS, hInfS, hSimpS, U, L, d, σ, hL, hFreeS, hCocS⟩
  let _ : Group S := hS
  rcases h2 with ⟨VA, CA, VD, CD, S1, S2, hVA_card, ⟨eV⟩, hCA_card, ⟨e3⟩, hS12_ne, ⟨e1⟩, ⟨e2⟩⟩
  have hL_strip : ∀ i, (L i).IsTree ∧
      (∀ u v, (L i).Adj u v → d i u ≠ d i v ∧ ∀ s, (L i).Adj (σ i s u) (σ i s v)) ∧
      (∀ s u, d i (σ i s u) = d i u) ∧
      ∃ k : ℕ, 6 ≤ k ∧ ∀ u, ((L i).neighborSet u).Finite ∧
        Nat.card ((L i).neighborSet u) = k := fun i =>
    ⟨(hL i).1, (hL i).2.1, (hL i).2.2.1, (hL i).2.2.2.1⟩
  rcases h3 S U L d σ hL_strip hFreeS hCocS VA CA VD CD S1 S2 eV e3 e1 e2
    hVA_card hCA_card hS12_ne with
    ⟨G, hG, hFPG, V, T, c, ρ, jA, jD, jS, φ, emb, hT, hFaith, hCocG,
      hjA_inj, hjD_inj, hjS_inj, hStab, ⟨gV, hgV⟩, ⟨g3, hg3⟩, ⟨g1, hg1⟩, ⟨g2, hg2⟩, hNormGen⟩
  let _ : Group G := hG
  have hInfU : ∀ i : Fin 2, Infinite (U i) := by
    intro i
    rcases (hL i).2.2.2.1 with ⟨k, hk, hdeg⟩
    exact infinite_of_tree_deg_ge_two (hL i).1
      (fun u => ⟨(hdeg u).1, by rw [(hdeg u).2]; omega⟩)
  have hColU : ∀ i : Fin 2, ∀ b : Bool, ∃ u : U i, d i u = b := by
    intro i b
    rcases (hL i).2.2.2.1 with ⟨k, hk, hdeg⟩
    exact exists_color_of_tree (hL i).1 (fun u v huv => ((hL i).2.1 u v huv).1)
      (fun u => ⟨(hdeg u).1, by rw [(hdeg u).2]; omega⟩) b
  have hStabInfU : ∀ i : Fin 2, ∀ u : U i, Infinite {s : S // σ i s u = u} := by
    intro i u
    fin_cases i
    · have _ : Infinite (U 1) := hInfU 1
      exact infinite_stab_of_cocompact (σ 0) (σ 1) hCocS u
    · have _ : Infinite (U 0) := hInfU 0
      have hCocS_swap : ∃ E : Finset (U 1 × U 0),
          ∀ u v, ∃ s : S, (σ 1 s u, σ 0 s v) ∈ E := by
        classical
        rcases hCocS with ⟨E, hE⟩
        refine ⟨E.image Prod.swap, fun u v => ?_⟩
        obtain ⟨s, hs⟩ := hE v u
        exact ⟨s, Finset.mem_image.mpr ⟨(σ 0 s v, σ 1 s u), hs, rfl⟩⟩
      exact infinite_stab_of_cocompact (σ 1) (σ 0) hCocS_swap u
  have hCocG_prod : ∃ F : Finset (V 0 × V 1), ∀ p : V 0 × V 1, ∃ g : G, (ρ 0 g p.1, ρ 1 g p.2) ∈ F := by
    rcases hCocG with ⟨F, hF⟩
    exact ⟨F, fun p => hF p.1 p.2⟩
  refine ⟨G, hG, hFPG, V, T, c, ρ, ?_, hFaith, hCocG_prod, ?_, S, hS, hInfS, hSimpS, φ, hNormGen⟩
  · intro i
    rcases hT i with ⟨hTi, hAdjCol, hColi, hDegi, h2ti, hemb_inj, hemb_col, hemb_eq⟩
    refine ⟨hTi, fun u v huv => (hAdjCol u v huv).1, fun g u v huv => (hAdjCol u v huv).2 g,
      hColi, hDegi, ?_, h2ti⟩
    intro v
    exact nondiscrete_of_simple_emb hTi (fun u v huv => (hAdjCol u v huv).1) hDegi h2ti
      (hL i).2.2.2.2 φ (emb i) hemb_inj hemb_col hemb_eq (hColU i) (hStabInfU i) v
  · let A : Subgroup G := jA.range
    let D : Subgroup G := jD.range
    have isoA : A ≃* alternatingGroup (Fin 4) :=
      (MulEquiv.ofBijective jA.rangeRestrict
        ⟨fun a b h => hjA_inj (congrArg Subtype.val h), jA.rangeRestrict_surjective⟩).symm
    have isoD : D ≃* DihedralGroup 6 :=
      (MulEquiv.ofBijective jD.rangeRestrict
        ⟨fun a b h => hjD_inj (congrArg Subtype.val h), jD.rangeRestrict_surjective⟩).symm
    have hjS_le_conjD : jS.range ≤ D.map (MulAut.conj g1⁻¹).toMonoidHom := by
      rintro _ ⟨x, rfl⟩
      refine ⟨jD (e1 x).1, ⟨(e1 x).1, rfl⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, ← hg1 x]
      group
    refine ⟨A, D, ⟨isoA⟩, ⟨isoD⟩, ?_, ?_, ?_, ?_⟩
    · intro v0 v1
      rcases hStab v0 v1 with ⟨g, K, hKmem, hK⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hKmem
      rcases hKmem with rfl | rfl | rfl
      · exact ⟨g, Or.inl hK⟩
      · exact ⟨g, Or.inr hK⟩
      · refine ⟨g * g1⁻¹, Or.inr ?_⟩
        intro h h0 h1
        rcases hK h h0 h1 with ⟨y, hy, rfl⟩
        rcases hjS_le_conjD hy with ⟨d0, hd0, rfl⟩
        exact ⟨d0, hd0, by simp [MulAut.conj_apply, mul_assoc]⟩
    · let VA_G : Subgroup G := VA.map jA
      let VD_G : Subgroup G := VD.map jD
      have hVA_le : VA_G ≤ A := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      have hVD_le : VD_G ≤ D := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      have hVA_G_card : Nat.card VA_G = 4 := by
        rw [Subgroup.card_map_of_injective hjA_inj, hVA_card]
      have hVD_G_card : Nat.card VD_G = 4 := by
        rw [Subgroup.card_map_of_injective hjD_inj, ← Nat.card_congr eV.toEquiv, hVA_card]
      have hV_conj : VD_G = VA_G.map (MulAut.conj gV).toMonoidHom := by
        ext z
        simp only [VA_G, VD_G, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨jA (eV.symm ⟨y, hy⟩).1, ⟨(eV.symm ⟨y, hy⟩).1, (eV.symm ⟨y, hy⟩).2, rfl⟩, ?_⟩
          simpa using hgV (eV.symm ⟨y, hy⟩)
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(eV ⟨x, hx⟩).1, (eV ⟨x, hx⟩).2, (hgV ⟨x, hx⟩).symm⟩
      exact ⟨VA_G, VD_G, hVA_le, hVD_le, hVA_G_card, hVD_G_card, gV, hV_conj⟩
    · let CA_G : Subgroup G := CA.map jA
      let CD_G : Subgroup G := CD.map jD
      have hCA_le : CA_G ≤ A := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      have hCD_le : CD_G ≤ D := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      have hCA_G_card : Nat.card CA_G = 3 := by
        rw [Subgroup.card_map_of_injective hjA_inj, hCA_card]
      have hCD_G_card : Nat.card CD_G = 3 := by
        rw [Subgroup.card_map_of_injective hjD_inj, ← Nat.card_congr e3.toEquiv, hCA_card]
      have h3_conj : CD_G = CA_G.map (MulAut.conj g3).toMonoidHom := by
        ext z
        simp only [CA_G, CD_G, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨jA (e3.symm ⟨y, hy⟩).1, ⟨(e3.symm ⟨y, hy⟩).1, (e3.symm ⟨y, hy⟩).2, rfl⟩, ?_⟩
          simpa using hg3 (e3.symm ⟨y, hy⟩)
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨(e3 ⟨x, hx⟩).1, (e3 ⟨x, hx⟩).2, (hg3 ⟨x, hx⟩).symm⟩
      exact ⟨CA_G, CD_G, hCA_le, hCD_le, hCA_G_card, hCD_G_card, g3, h3_conj⟩
    · let S1_G : Subgroup G := S1.map jD
      let S2_G : Subgroup G := S2.map jD
      have hS1_le : S1_G ≤ D := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      have hS2_le : S2_G ≤ D := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      have hS12_G_ne : S1_G ≠ S2_G := by
        intro heq
        apply hS12_ne
        ext x
        have hiff : jD x ∈ S1_G ↔ jD x ∈ S2_G := by rw [heq]
        simp only [S1_G, S2_G, Subgroup.mem_map] at hiff
        constructor
        · intro hx
          obtain ⟨y, hy, hyx⟩ := hiff.mp ⟨x, hx, rfl⟩
          exact hjD_inj hyx ▸ hy
        · intro hx
          obtain ⟨y, hy, hyx⟩ := hiff.mpr ⟨x, hx, rfl⟩
          exact hjD_inj hyx ▸ hy
      have isoS1_G : S1_G ≃* Perm (Fin 3) :=
        (Subgroup.equivMapOfInjective S1 jD hjD_inj).symm.trans e1.symm
      have isoS2_G : S2_G ≃* Perm (Fin 3) :=
        (Subgroup.equivMapOfInjective S2 jD hjD_inj).symm.trans e2.symm
      have hS_conj : S2_G = S1_G.map (MulAut.conj (g2 * g1⁻¹)).toMonoidHom := by
        ext z
        simp only [S1_G, S2_G, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          let x : Perm (Fin 3) := e2.symm ⟨y, hy⟩
          refine ⟨jD (e1 x).1, ⟨(e1 x).1, (e1 x).2, rfl⟩, ?_⟩
          have h1 := hg1 x
          have h2 := hg2 x
          have hy' : (e2 x).1 = y := congrArg Subtype.val (e2.apply_symm_apply ⟨y, hy⟩)
          rw [hy'] at h2
          rw [← h1, ← h2]
          group
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          let x : Perm (Fin 3) := e1.symm ⟨y, hy⟩
          refine ⟨(e2 x).1, (e2 x).2, ?_⟩
          have h1 := hg1 x
          have h2 := hg2 x
          have hy' : (e1 x).1 = y := congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
          rw [hy'] at h1
          rw [← h1, ← h2]
          group
      exact ⟨S1_G, S2_G, hS1_le, hS2_le, hS12_G_ne, ⟨isoS1_G⟩, ⟨isoS2_G⟩, g2 * g1⁻¹, hS_conj⟩

end OMA.R_mo_462593_R1_H2_R1_H1_R1

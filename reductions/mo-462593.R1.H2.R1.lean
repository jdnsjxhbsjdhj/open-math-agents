import OMAReductions.R_mo_462593_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Recursive reduction `mo-462593.R1.H2.R1` of `mo-462593.R1.H2`.

We separate the geometric-group-theory construction of `mo-462593.R1.H2` into two clean
hypotheses, while formally proving the Cartan/Bass-Serre tree fixed-point theorem for finite
groups acting without inversions on 2-colored trees directly inside `theorem main`:

1. `H1`: Existence of a finitely presented group `G` acting faithfully, cocompactly, and
   color-preservingly by graph automorphisms on two locally finite trees `T 0, T 1` (degrees
   at least 6, non-discrete projections, locally 2-transitive), with joint vertex stabilizers
   all conjugate into `A ≃* A_4` or `D ≃* D_6`, exact `V_4`/`C_3`/`S_3` fusion, and normal
   generation by an infinite simple group `S` (realized by our 8-vertex bipartite finite square
   complex of finite groups over `{C_1, S_3, A_4, D_6}` embedding a Burger-Mozes simple complex).
2. `H2`: Burger-Mozes (2000, Theorem 4.1) / Bader-Shalom (2006, Theorem 0.1) Normal Subgroup
   Theorem: every faithful cocompact color-preserving lattice `G` on a product of two locally
   finite trees of degree at least 6 with finite joint vertex stabilizers, non-discrete
   projections, and locally 2-transitive actions is just-infinite.

In `theorem main`, we prove `exists_fixed_vertex_of_tree_action` (unique center of the orbit in
a 2-colored tree via eccentricity minimization and color parity) to deduce that every finite
subgroup of `G` fixes a joint vertex `(v0, v1)` and is therefore conjugate into `A` or `D`,
derive finiteness of joint stabilizers and infiniteness of `G`, and apply `H2`.
-/

namespace OMA.R_mo_462593_R1_H2_R1

private lemma walk_color_parity {V : Type} {T : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, T.Adj u v → c u ≠ c v) {u v : V} (p : T.Walk u v) :
    c u = c v ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b d hab p' ih =>
    have hne : c a ≠ c b := hc a b hab
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    cases hca : c a <;> cases hcb : c b <;> cases hcd : c d <;> simp_all

private lemma isPath_reverse_append_of_tree {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) {m1 w m2 x : V} (h1w : T.Adj m1 w)
    (p' : T.Walk w m2) (hp : (SimpleGraph.Walk.cons h1w p').IsPath)
    (q : T.Walk w x) (hq : q.IsPath) (hm1 : m1 ∈ q.support) :
    (p'.reverse.append q).IsPath := by
  classical
  have hp' : p'.IsPath := hp.of_cons
  have hm1_not_p' : m1 ∉ p'.support := by
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hq_cons : ∃ q' : T.Walk m1 x, q = SimpleGraph.Walk.cons h1w.symm q' := by
    cases q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hm1
      exact False.elim (h1w.ne hm1)
    | @cons _ b _ hwb q' =>
      have hm1' : m1 ∈ q'.support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hm1
        exact hm1.resolve_left h1w.ne
      have htu : (SimpleGraph.Walk.cons hwb q').takeUntil m1 hm1 = h1w.symm.toWalk := by
        have h1 : ((SimpleGraph.Walk.cons hwb q').takeUntil m1 hm1).IsPath := hq.takeUntil hm1
        have h2 : h1w.symm.toWalk.IsPath := h1w.symm.isPath_toWalk
        exact (hT.existsUnique_path w m1).unique h1 h2
      rw [SimpleGraph.Walk.takeUntil_cons hm1' h1w.ne.symm] at htu
      have hb : b = m1 := by
        have hsup := congrArg SimpleGraph.Walk.support htu
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
          SimpleGraph.Walk.support_nil, List.cons.injEq] at hsup
        have hsup2 : b :: (q'.takeUntil m1 hm1').support.tail = [m1] := by
          rw [SimpleGraph.Walk.cons_tail_support]
          exact hsup.2
        exact (List.cons.inj hsup2).1
      subst hb
      exact ⟨q', rfl⟩
  rcases hq_cons with ⟨q', rfl⟩
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_append, List.nodup_append]
  have hrev_nd : p'.reverse.support.Nodup := hp'.reverse.support_nodup
  have htail_nd : (SimpleGraph.Walk.cons h1w.symm q').support.tail.Nodup :=
    hq.support_nodup.tail
  have hdisj : ∀ z ∈ p'.reverse.support,
      z ∉ (SimpleGraph.Walk.cons h1w.symm q').support.tail := by
    intro z hzp hzq
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzp
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hzq
    have hzq_full : z ∈ (SimpleGraph.Walk.cons h1w.symm q').support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ hzq
    have hzw : w ≠ z := by
      intro hEq
      subst hEq
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 hzq
    have heq_path : p'.takeUntil z hzp = (SimpleGraph.Walk.cons h1w.symm q').takeUntil z hzq_full :=
      (hT.existsUnique_path w z).unique (hp'.takeUntil hzp) (hq.takeUntil hzq_full)
    rw [SimpleGraph.Walk.takeUntil_cons hzq hzw] at heq_path
    have hm1_in : m1 ∈ (p'.takeUntil z hzp).support := by
      rw [heq_path, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    exact hm1_not_p' (SimpleGraph.Walk.support_takeUntil_subset_support p' hzp hm1_in)
  refine ⟨hrev_nd, htail_nd, ?_⟩
  intro a ha b hb hab
  subst hab
  exact hdisj a ha hb

private lemma exists_fixed_vertex_of_tree_action
    {K V : Type} [Group K] [Finite K] {T : SimpleGraph V} (hT : T.IsTree)
    {c : V → Bool} (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (ρ : K →* Equiv.Perm V)
    (hAdj : ∀ k u v, T.Adj u v → T.Adj (ρ k u) (ρ k v))
    (hCol : ∀ k u, c (ρ k u) = c u) :
    ∃ v : V, ∀ k : K, ρ k v = v := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hV : Nonempty V := hT.connected.nonempty
  obtain ⟨x0⟩ := hV
  let path (u v : V) : T.Walk u v := (hT.existsUnique_path u v).choose
  have hpath_isPath (u v : V) : (path u v).IsPath := (hT.existsUnique_path u v).choose_spec.1
  have hpath_uniq (u v : V) (p : T.Walk u v) (hp : p.IsPath) : p = path u v :=
    (hT.existsUnique_path u v).choose_spec.2 p hp
  let d (u v : V) : ℕ := (path u v).length
  have hd_inv (k : K) (u v : V) : d (ρ k u) (ρ k v) = d u v := by
    let f : T →g T := ⟨ρ k, fun {a b} hab => hAdj k a b hab⟩
    have hmap : ((path u v).map f).IsPath :=
      (hpath_isPath u v).map (ρ k).injective
    have heq := hpath_uniq (ρ k u) (ρ k v) ((path u v).map f) hmap
    dsimp only [d]
    rw [← heq, SimpleGraph.Walk.length_map]
  let ecc (w : V) : ℕ := Finset.univ.sup (fun k : K => d w (ρ k x0))
  have hecc_inv (k : K) (w : V) : ecc (ρ k w) = ecc w := by
    dsimp only [ecc]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      have h1 : d (ρ k w) (ρ j x0) = d w (ρ (k⁻¹ * j) x0) := by
        calc
          d (ρ k w) (ρ j x0) = d (ρ k⁻¹ (ρ k w)) (ρ k⁻¹ (ρ j x0)) := (hd_inv k⁻¹ _ _).symm
          _ = d w (ρ (k⁻¹ * j) x0) := by
            simp only [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_def,
              Equiv.symm_apply_apply]
      rw [h1]
      exact Finset.le_sup (f := fun j' : K => d w (ρ j' x0)) (Finset.mem_univ (k⁻¹ * j))
    · apply Finset.sup_le
      intro j _
      have h1 : d w (ρ j x0) = d (ρ k w) (ρ (k * j) x0) := by
        calc
          d w (ρ j x0) = d (ρ k w) (ρ k (ρ j x0)) := (hd_inv k _ _).symm
          _ = d (ρ k w) (ρ (k * j) x0) := by simp only [map_mul, Equiv.Perm.mul_apply]
      rw [h1]
      exact Finset.le_sup (f := fun j' : K => d (ρ k w) (ρ j' x0)) (Finset.mem_univ (k * j))
  have hex : ∃ r : ℕ, ∃ w : V, ecc w = r := ⟨ecc x0, x0, rfl⟩
  set r := Nat.find hex with hr_def
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  have hm_r : ecc m = r := hm
  have hmin : ∀ w : V, r ≤ ecc w := fun w => Nat.find_min' hex ⟨w, rfl⟩
  have huniq : ∀ m' : V, ecc m' = r → m' = m := by
    intro m' hm'
    by_contra hne
    set p := path m m'
    have hp : p.IsPath := hpath_isPath m m'
    cases hp_cases : p with
    | nil => exact hne rfl
    | @cons _ w _ hmw p' =>
      rw [hp_cases] at hp
      cases p' with
      | nil =>
        have hpar : ∀ k : K, (c m = c x0 ↔ Even (d m (ρ k x0))) ∧
            (c m' = c x0 ↔ Even (d m' (ρ k x0))) := by
          intro k
          constructor
          · rw [← hCol k x0]; exact walk_color_parity hc (path m (ρ k x0))
          · rw [← hCol k x0]; exact walk_color_parity hc (path m' (ρ k x0))
        have hecc_attain : ∀ v : V, ∃ k : K, ecc v = d v (ρ k x0) := by
          intro v
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            (fun k : K => d v (ρ k x0))
          exact ⟨k, hk⟩
        obtain ⟨k1, hk1⟩ := hecc_attain m
        obtain ⟨k2, hk2⟩ := hecc_attain m'
        have hcm : c m ≠ c m' := hc m m' hmw
        have h1 : c m = c x0 ↔ Even r := by rw [← hm_r, hk1]; exact (hpar k1).1
        have h2 : c m' = c x0 ↔ Even r := by rw [← hm', hk2]; exact (hpar k2).2
        have hne_iff : ¬ (c m = c x0 ↔ c m' = c x0) := by
          cases hcm1 : c m <;> cases hcm2 : c m' <;> cases hcx : c x0 <;> simp_all
        exact hne_iff (h1.trans h2.symm)
      | @cons _ w2 _ hww2 p'' =>
        have hw_lt : ∀ k : K, d w (ρ k x0) < r := by
          intro k
          set q := path w (ρ k x0) with hq_def
          have hq : q.IsPath := hpath_isPath w (ρ k x0)
          by_cases hm_in : m ∈ q.support
          · have hrpath := isPath_reverse_append_of_tree hT hmw (SimpleGraph.Walk.cons hww2 p'')
              hp q hq hm_in
            have huniq_r := hpath_uniq m' (ρ k x0) _ hrpath
            have hlt : d w (ρ k x0) < d m' (ρ k x0) := by
              change q.length < (path m' (ρ k x0)).length
              rw [← huniq_r, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
                SimpleGraph.Walk.length_cons]
              omega
            have hle : d m' (ρ k x0) ≤ r := by
              rw [← hm']
              exact Finset.le_sup (f := fun j : K => d m' (ρ j x0)) (Finset.mem_univ k)
            omega
          · have hcons : (SimpleGraph.Walk.cons hmw q).IsPath :=
              SimpleGraph.Walk.IsPath.cons hq hm_in
            have huniq_c := hpath_uniq m (ρ k x0) _ hcons
            have hlt : d w (ρ k x0) < d m (ρ k x0) := by
              change q.length < (path m (ρ k x0)).length
              rw [← huniq_c, SimpleGraph.Walk.length_cons]
              omega
            have hle : d m (ρ k x0) ≤ r := by
              rw [← hm_r]
              exact Finset.le_sup (f := fun j : K => d m (ρ j x0)) (Finset.mem_univ k)
            omega
        have hecc_w_lt : ecc w < r := by
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            (fun k : K => d w (ρ k x0))
          change (Finset.univ.sup fun k : K => d w (ρ k x0)) < r
          rw [hk]
          exact hw_lt k
        exact absurd (hmin w) (not_le_of_gt hecc_w_lt)
  exact ⟨m, fun k => huniq (ρ k m) ((hecc_inv k m).trans hm_r)⟩

/-- `H1`: Existence of a finitely presented cocompact faithful lattice `G` on a product of two
2-colored locally finite trees of degree at least 6 with non-discrete locally 2-transitive
projections, joint vertex stabilizers conjugate into `A ≃* A_4` or `D ≃* D_6`, exact
`V_4`/`C_3`/`S_3` fusion, and normal generation by an infinite simple group `S`. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
    ∃ (V : Fin 2 → Type) (T : ∀ i, SimpleGraph (V i)) (c : ∀ i, V i → Bool)
      (ρ : ∀ i, G →* Equiv.Perm (V i)),
      (∀ i, (T i).IsTree ∧ (∀ u v, (T i).Adj u v → c i u ≠ c i v) ∧
        (∀ g u v, (T i).Adj u v → (T i).Adj (ρ i g u) (ρ i g v)) ∧
        (∀ g u, c i (ρ i g u) = c i u) ∧
        (∀ v, ((T i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((T i).neighborSet v)) ∧
        (∀ v, Infinite (Set.range (fun g : {g : G // ρ i g v = v} => ρ i g.1))) ∧
        (∀ v a b a' b', (T i).Adj v a → (T i).Adj v b → a ≠ b →
          (T i).Adj v a' → (T i).Adj v b' → a' ≠ b' →
          ∃ g, ρ i g v = v ∧ ρ i g a = a' ∧ ρ i g b = b')) ∧
      (∀ g, (∀ i, ρ i g = 1) → g = 1) ∧
      (∃ F : Finset (V 0 × V 1), ∀ p : V 0 × V 1, ∃ g : G, (ρ 0 g p.1, ρ 1 g p.2) ∈ F) ∧
      (∃ A D : Subgroup G,
        Nonempty (A ≃* alternatingGroup (Fin 4)) ∧ Nonempty (D ≃* DihedralGroup 6) ∧
        (∀ v0 v1, ∃ g : G,
          (∀ h : G, ρ 0 h v0 = v0 → ρ 1 h v1 = v1 → h ∈ A.map (MulAut.conj g).toMonoidHom) ∨
          (∀ h : G, ρ 0 h v0 = v0 → ρ 1 h v1 = v1 → h ∈ D.map (MulAut.conj g).toMonoidHom)) ∧
        (∃ VA VD : Subgroup G, VA ≤ A ∧ VD ≤ D ∧ Nat.card VA = 4 ∧ Nat.card VD = 4 ∧
          ∃ g : G, VD = VA.map (MulAut.conj g).toMonoidHom) ∧
        (∃ CA CD : Subgroup G, CA ≤ A ∧ CD ≤ D ∧ Nat.card CA = 3 ∧ Nat.card CD = 3 ∧
          ∃ g : G, CD = CA.map (MulAut.conj g).toMonoidHom) ∧
        (∃ S1 S2 : Subgroup G, S1 ≤ D ∧ S2 ≤ D ∧ S1 ≠ S2 ∧
          Nonempty (S1 ≃* Equiv.Perm (Fin 3)) ∧ Nonempty (S2 ≃* Equiv.Perm (Fin 3)) ∧
          ∃ g : G, S2 = S1.map (MulAut.conj g).toMonoidHom)) ∧
      ∃ (S : Type) (_ : Group S), Infinite S ∧ IsSimpleGroup S ∧
        ∃ φ : S →* G, Subgroup.normalClosure (Set.range φ) = ⊤

/-- `H2`: Burger-Mozes / Bader-Shalom Normal Subgroup Theorem for faithful cocompact
color-preserving lattices on a product of two locally finite trees (degrees at least 6) with
finite joint vertex stabilizers, non-discrete projections, and locally 2-transitive actions. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (V : Fin 2 → Type) (T : ∀ i, SimpleGraph (V i))
    (c : ∀ i, V i → Bool) (ρ : ∀ i, G →* Equiv.Perm (V i)),
    (∀ i, (T i).IsTree ∧ (∀ u v, (T i).Adj u v → c i u ≠ c i v) ∧
      (∀ g u v, (T i).Adj u v → (T i).Adj (ρ i g u) (ρ i g v)) ∧
      (∀ g u, c i (ρ i g u) = c i u) ∧
      (∀ v, ((T i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((T i).neighborSet v)) ∧
      (∀ v, Infinite (Set.range (fun g : {g : G // ρ i g v = v} => ρ i g.1))) ∧
      (∀ v a b a' b', (T i).Adj v a → (T i).Adj v b → a ≠ b →
        (T i).Adj v a' → (T i).Adj v b' → a' ≠ b' →
        ∃ g, ρ i g v = v ∧ ρ i g a = a' ∧ ρ i g b = b')) →
    (∀ g, (∀ i, ρ i g = 1) → g = 1) →
    (∀ v0 v1, Finite {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1}) →
    (∃ F : Finset (V 0 × V 1), ∀ p : V 0 × V 1, ∃ g : G, (ρ 0 g p.1, ρ 1 g p.2) ∈ F) →
    ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N.FiniteIndex

theorem main : H1 → H2 → OMA.R_mo_462593_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨G, hG, hFP, V, T, c, ρ, hTrees, hFaith, hCocomp,
    ⟨A, D, ⟨isoA⟩, ⟨isoD⟩, hStabAD, hFusV, hFus3, hFusS⟩,
    S, hS, hInfS, hSimpS, φ, hGen⟩
  have hFinA : Finite A := Finite.of_equiv _ isoA.symm.toEquiv
  have hFinD : Finite D := Finite.of_equiv _ isoD.symm.toEquiv
  have hInfG : Infinite G := by
    obtain ⟨v0⟩ := (hTrees 0).1.connected.nonempty
    have _ := (hTrees 0).2.2.2.2.2.1 v0
    have _ : Infinite {g : G // ρ 0 g v0 = v0} :=
      Infinite.of_surjective (Set.rangeFactorization (fun g : {g : G // ρ 0 g v0 = v0} => ρ 0 g.1))
        Set.rangeFactorization_surjective
    exact Infinite.of_injective (Subtype.val : {g : G // ρ 0 g v0 = v0} → G) Subtype.val_injective
  have hFinStab : ∀ v0 v1, Finite {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1} := by
    intro v0 v1
    rcases hStabAD v0 v1 with ⟨g, hA | hD⟩
    · have _ : Finite (A.map (MulAut.conj g).toMonoidHom) :=
        Finite.of_equiv _ (Subgroup.equivMapOfInjective A (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).toEquiv
      exact Finite.of_injective
        (fun x : {h : G | ρ 0 h v0 = v0 ∧ ρ 1 h v1 = v1} =>
          (⟨x.1, hA x.1 x.2.1 x.2.2⟩ : A.map (MulAut.conj g).toMonoidHom))
        (fun a b hab => by simpa [Subtype.ext_iff] using hab)
    · have _ : Finite (D.map (MulAut.conj g).toMonoidHom) :=
        Finite.of_equiv _ (Subgroup.equivMapOfInjective D (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).toEquiv
      exact Finite.of_injective
        (fun x : {h : G | ρ 0 h v0 = v0 ∧ ρ 1 h v1 = v1} =>
          (⟨x.1, hD x.1 x.2.1 x.2.2⟩ : D.map (MulAut.conj g).toMonoidHom))
        (fun a b hab => by simpa [Subtype.ext_iff] using hab)
  have hJIG : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N.FiniteIndex :=
    h2 G V T c ρ hTrees hFaith hFinStab hCocomp
  have hCovAD : ∀ K : Subgroup G, Finite K →
      ∃ g : G, K ≤ A.map (MulAut.conj g).toMonoidHom ∨
               K ≤ D.map (MulAut.conj g).toMonoidHom := by
    intro K hK
    have _ : Finite K := hK
    obtain ⟨v0, hv0⟩ := exists_fixed_vertex_of_tree_action (hTrees 0).1 (hTrees 0).2.1
      ((ρ 0).comp K.subtype)
      (fun k u v huv => (hTrees 0).2.2.1 k.1 u v huv)
      (fun k u => (hTrees 0).2.2.2.1 k.1 u)
    obtain ⟨v1, hv1⟩ := exists_fixed_vertex_of_tree_action (hTrees 1).1 (hTrees 1).2.1
      ((ρ 1).comp K.subtype)
      (fun k u v huv => (hTrees 1).2.2.1 k.1 u v huv)
      (fun k u => (hTrees 1).2.2.2.1 k.1 u)
    rcases hStabAD v0 v1 with ⟨g, hA | hD⟩
    · exact ⟨g, Or.inl (fun k hk => hA k (hv0 ⟨k, hk⟩) (hv1 ⟨k, hk⟩))⟩
    · exact ⟨g, Or.inr (fun k hk => hD k (hv0 ⟨k, hk⟩) (hv1 ⟨k, hk⟩))⟩
  exact ⟨G, hG, hFP, hInfG, hJIG,
    ⟨A, D, ⟨isoA⟩, ⟨isoD⟩, hCovAD, hFusV, hFus3, hFusS⟩,
    S, hS, hInfS, hSimpS, φ, hGen⟩

end OMA.R_mo_462593_R1_H2_R1

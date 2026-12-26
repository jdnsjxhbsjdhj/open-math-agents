import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Two-phase sub-reduction of the stripped Stage-A core packing theorem
`Erdos743.erdos_743.variants.bounded_degree.R1.H1.R2.H4.R1.H1`:
- `H1`: Edge-disjoint packing of the near-spanning trees (orders `7n/8 < k <= n`)
  into `K_n`, leaving a `(49/64, eta)`-quasirandom complement graph `H0`.
- `H2`: Edge-disjoint packing of bounded-order acyclic cores (orders `<= 7n/8`,
  with disjoint marked subfamilies `Jsub` and `Ksub` of orders `<= 3n/4`) into a
  `(49/64, eta)`-quasirandom host graph `H0`, leaving `H = H0 inf (iSup G)^c`
  of density `p` with uniform additive `delta * n` quasirandomness and endpoint
  distribution bounds.

The reduction proves deterministically:
1. Exact vertex counts and edge counts for the excised bare-path forests (`k in J`)
   and two-leaf-pruned trees (`k in K`), together with acyclicity and max-degree
   monotonicity.
2. Exact leftover edge-count accounting `H.edgeFinset.card = 2 * K.card + 11 * J.card * m`.
3. Calibration of `p`, `delta`, and `m = floor(p * n^2 / (22 * J.card))`, and transfer
   of all six uniform additive bounds to the relative `nr` bounds of `H1`.
-/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1_H1_R1

open Filter Finset SimpleGraph Real Function
open scoped Classical

/-- Edge-disjoint packing of the near-spanning trees of orders in `(7n/8, n]` into `K_n`,
leaving a `(49/64, eta)`-quasirandom complement graph `H0`. -/
def H1 : Prop :=
  ∀ η > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ T : (k : ℕ) → SimpleGraph (Fin k),
  (∀ k ∈ Finset.Ioc (7 * n / 8) n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n) →
  ∃ f : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n,
  let G (k : Finset.Ioc (7 * n / 8) n) := (T k.1).map (f k)
  let H₀ := (⨆ k : Finset.Ioc (7 * n / 8) n, G k)ᶜ
  (∀ k l : Finset.Ioc (7 * n / 8) n, k.1 < l.1 → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ u : Fin n, |(H₀.degree u : ℝ) - (49 / 64 : ℝ) * n| ≤ η * n) ∧
  (∀ u v : Fin n, u ≠ v →
    |((H₀.neighborFinset u ∩ H₀.neighborFinset v).card : ℝ) - (49 / 64 : ℝ) ^ 2 * n| ≤ η * n)

/-- Edge-disjoint packing of bounded-order acyclic cores (orders at most `7n/8`, with
disjoint marked subfamilies `Jsub` and `Ksub` of orders at most `3n/4`) into a
`(49/64, eta)`-quasirandom host graph `H0`, leaving `H = H0 inf (iSup G)^c` of density `p`
with uniform additive `delta * n` quasirandomness and endpoint distribution bounds. -/
def H2 : Prop :=
  ∀ p>(0:ℝ), p<1/4 → ∀ δ>(0:ℝ), ∃ η>(0:ℝ), ∃ c>(0:ℝ), ∀ᶠ n:ℕ in atTop,
  let V:=Fin n; let F {α} [Fintype α] (Q:α→Prop):=(univ.filter Q).card
  let cl (x y:ℝ):=|x-y| ≤ δ*n
  ∀ (H₀:SimpleGraph V) (r:ℕ) (sz:Fin r→ℕ) (T:∀ i, SimpleGraph (Fin (sz i)))
    (J K:Finset (Fin r)) (pK₀:∀ i:K, Fin 2→Fin (sz i.1))
    (m:ℕ) (eJ₀:∀ i:J, Fin m→Fin 2→Fin (sz i.1)),
  let N:=H₀.neighborFinset; let e₀:=H₀.edgeFinset.card; let eT:=∑ i, (T i).edgeFinset.card
  (∀ u, |(H₀.degree u:ℝ)-(49/64:ℝ)*n| ≤ η*n) →
  (∀ u v, u≠v → |((N u ∩ N v).card:ℝ)-(49/64:ℝ)^2*n| ≤ η*n) →
  r ≤ n → (∀ i, 1 ≤ sz i ∧ sz i ≤ 7*n/8) →
  (∀ i, (T i).IsAcyclic ∧ ((T i).maxDegree:ℝ) ≤ c*n/log n) →
  Disjoint J K → (∀ i ∈ J ∪ K, sz i ≤ 3*n/4) → m ≤ n/1000 →
  (∀ i:J, Injective fun q:Fin m×Fin 2 => eJ₀ i q.1 q.2) →
  eT ≤ e₀ → |((e₀-eT:ℕ):ℝ)-p*n^2/2| ≤ η*n^2 →
  ∃ f:∀ i, Fin (sz i)↪V,
  let G i:=(T i).map (f i); let H:=H₀ ⊓ (⨆ i, G i)ᶜ
  let U i:=(univ:Finset V)\univ.image (f i); let α i:ℝ:=((U i).card:ℝ)/n
  let pK (s:K×Fin 2):=f s.1.1 (pK₀ s.1 s.2)
  let uJ (i:J) t:=f i.1 (eJ₀ i t 0); let vJ (i:J) t:=f i.1 (eJ₀ i t 1)
  let eJ (i:J) x:=F (fun t => uJ i t=x)+F (fun t => vJ i t=x)
  (∀ i, G i ≤ H₀) ∧ (∀ i j, i≠j → Disjoint (G i).edgeSet (G j).edgeSet) ∧
  (∀ x, (F fun s => pK s=x)^4 ≤ n) ∧
  (∀ X:Finset V, 1 ≤ X.card → X.card ≤ 2 →
    cl (∑ s:K×Fin 2, if ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ U s.1.1 then (α s.1.1)⁻¹^X.card else 0) (p^X.card*(2*K.card:ℝ))) ∧
  (∀ (X:Finset V) (Y:Finset (Fin r)), Y ⊆ J ∪ K → X.card ≤ 2 → Y.card ≤ 2 →
    cl (F fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ i ∈ Y, z ∈ U i) (p^X.card*(∏ i ∈ Y, α i)*n)) ∧
  (∀ X:Finset V, X.card ≤ 2 → cl (∑ i:J, if ∀ x ∈ X, x ∈ U i.1 then (α i.1)⁻¹^X.card else 0) J.card) ∧
  (∀ x (Y:Finset V), Y.card ≤ 1 → x ∉ Y →
    cl (∑ i:J, if ∀ y ∈ Y, y ∈ U i.1 then (α i.1)⁻¹^Y.card*(eJ i x:ℝ) else 0) ((2*J.card*m:ℝ)/n)) ∧
  (∀ x y, x≠y → (∑ i:J, (F fun t => s(uJ i t,vJ i t)=s(x,y):ℝ)) ≤ δ*n)

section Helpers

private def iso_map_equiv {α β : Type*} (G : SimpleGraph α) (e : α ≃ β) :
    G ≃g G.map e.toEmbedding :=
  { toEquiv := e
    map_rel_iff' := by
      intro a b
      constructor
      · intro h
        obtain ⟨x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
        have h1 : x = a := e.injective hx
        have h2 : y = b := e.injective hy
        subst h1; subst h2
        exact hxy
      · intro h
        exact (SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, h, rfl, rfl⟩ }

private lemma isAcyclic_induce_map {k s : ℕ} (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    (C : Set (Fin k)) (e : C ≃ Fin s) :
    ((T.induce C).map e.toEmbedding).IsAcyclic :=
  (iso_map_equiv (T.induce C) e).isAcyclic_iff.mp (hT.isAcyclic.induce C)

private lemma maxDegree_induce_map_le {k s : ℕ} (T : SimpleGraph (Fin k))
    (C : Set (Fin k)) (e : C ≃ Fin s) :
    ((T.induce C).map e.toEmbedding).maxDegree ≤ T.maxDegree := by
  classical
  let G := (T.induce C).map e.toEmbedding
  have hdeg : ∀ v : Fin s, G.degree v ≤ T.maxDegree := by
    intro v
    let c : C := e.symm v
    have hcard : (G.neighborFinset v).card ≤ (T.neighborFinset c.1).card := by
      have hinj : Function.Injective
          (fun x : G.neighborFinset v =>
            (⟨(e.symm x.1).1, by
              rw [SimpleGraph.mem_neighborFinset]
              have hadj : G.Adj v x.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp x.2
              obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).mp hadj
              have ha' : a = c := by
                have := congrArg e.symm ha
                simpa [c] using this
              have hb' : b = e.symm x.1 := by
                have := congrArg e.symm hb
                simpa using this
              rw [← ha', ← hb']
              exact hab⟩ : T.neighborFinset c.1)) := by
        intro x y hxy
        apply Subtype.ext
        apply e.symm.injective
        apply Subtype.ext
        exact Subtype.mk.inj hxy
      exact (Fintype.card_coe _).symm.trans_le
        ((Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe _))
    rw [← G.card_neighborFinset_eq_degree v]
    exact hcard.trans ((T.card_neighborFinset_eq_degree c.1).le.trans (T.degree_le_maxDegree c.1))
  exact G.maxDegree_le_of_forall_degree_le _ hdeg

private lemma complement_edgeFinset_card {n : ℕ} (P : SimpleGraph (Fin n)) :
    Pᶜ.edgeFinset.card + P.edgeFinset.card = n.choose 2 := by
  classical
  have hdisj : Disjoint Pᶜ.edgeFinset P.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e hec he
    rw [mem_edgeFinset] at hec he
    induction e using Sym2.ind with
    | _ u v => exact ((P.compl_adj u v).mp hec).2 he
  have hunion : Pᶜ.edgeFinset ∪ P.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    simp only [mem_union, mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun h => h.elim And.left P.ne_of_adj,
        fun h => by by_cases hp : P.Adj u v; exact Or.inr hp; exact Or.inl ⟨h, hp⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)

private lemma inf_compl_edgeFinset_card {n : ℕ} (H₀ G : SimpleGraph (Fin n)) (hG : G ≤ H₀) :
    (H₀ ⊓ Gᶜ).edgeFinset.card + G.edgeFinset.card = H₀.edgeFinset.card := by
  classical
  have hdisj : Disjoint (H₀ ⊓ Gᶜ).edgeFinset G.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_edgeFinset] at h1 h2
    induction e using Sym2.ind with
    | _ u v => exact h1.2.2 h2
  have hunion : (H₀ ⊓ Gᶜ).edgeFinset ∪ G.edgeFinset = H₀.edgeFinset := by
    ext e
    simp only [mem_union, mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, inf_adj, compl_adj]
      constructor
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact hG h
      · intro h
        by_cases hg : G.Adj u v
        · exact Or.inr hg
        · exact Or.inl ⟨h, H₀.ne_of_adj h, hg⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma iSup_edgeFinset_card {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → SimpleGraph (Fin n))
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint (fun k => (G k).edgeSet)) :
    (⨆ k, G k).edgeFinset.card = ∑ k, (G k).edgeFinset.card := by
  classical
  have heq : (⨆ k, G k).edgeFinset = univ.biUnion (fun k => (G k).edgeFinset) := by
    ext e
    simp only [mem_edgeFinset, mem_biUnion, mem_univ, true_and]
    induction e using Sym2.ind with
    | _ u v => simp [mem_edgeSet, iSup_adj]
  rw [heq, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Function.onFun, Finset.disjoint_left]
  intro e ha hb
  rw [mem_edgeFinset] at ha hb
  exact Set.disjoint_left.mp (hdisj (Set.mem_univ a) (Set.mem_univ b) hab) ha hb

private lemma map_emb_edgeFinset_card {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (f : α ↪ β) :
    (G.map f).edgeFinset.card = G.edgeFinset.card := by
  classical
  symm
  refine Finset.card_bij (fun e _ => Sym2.map f e) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk]
      exact (map_adj _ _ _ _).mpr ⟨a, b, he, rfl, rfl⟩
  · intro e1 _ e2 _ heq
    exact Sym2.map.injective f.injective heq
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp he
      exact ⟨s(a, b), mem_edgeFinset.mpr hab, Sym2.map_mk f a b⟩

private lemma edgeFinset_card_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂)
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h; congr 1; ext e; simp

private lemma bare_path_interior_neighbors {k m : ℕ} (G : SimpleGraph (Fin k))
    (bp : Fin m × Fin 12 → Fin k)
    (hinj : Injective bp)
    (hadj : ∀ i (j : Fin 11), G.Adj (bp (i, j.castSucc)) (bp (i, j.succ)))
    (hdeg : ∀ i j, G.degree (bp (i, j)) = 2)
    (i : Fin m) (j : Fin 10) {y : Fin k}
    (hxy : G.Adj (bp (i, ⟨j.val + 1, by omega⟩)) y) :
    y = bp (i, ⟨j.val, by omega⟩) ∨ y = bp (i, ⟨j.val + 2, by omega⟩) := by
  let v := bp (i, ⟨j.val + 1, by omega⟩)
  let a := bp (i, ⟨j.val, by omega⟩)
  let b := bp (i, ⟨j.val + 2, by omega⟩)
  have hva : G.Adj v a := (hadj i ⟨j.val, by omega⟩).symm
  have hvb : G.Adj v b := hadj i ⟨j.val + 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := hinj h
    simp only [Prod.mk.injEq, Fin.ext_iff] at this
    omega
  have hsub : ({a, b} : Finset (Fin k)) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact hva
    · exact hvb
  have hcard : ({a, b} : Finset (Fin k)).card = (G.neighborFinset v).card := by
    rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have heq : ({a, b} : Finset (Fin k)) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hy : y ∈ ({a, b} : Finset (Fin k)) := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hxy
  simpa only [mem_insert, mem_singleton] using hy

private lemma induce_edgeFinset_card_add_removed {k : ℕ} (T : SimpleGraph (Fin k))
    (C : Set (Fin k)) (rem : Finset (Sym2 (Fin k)))
    (hrem : ∀ e, e ∈ rem ↔ e ∈ T.edgeFinset ∧ ∃ v : Fin k, v ∈ e ∧ v ∉ C) :
    (T.induce C).edgeFinset.card + rem.card = T.edgeFinset.card := by
  classical
  let kept : Finset (Sym2 (Fin k)) :=
    T.edgeFinset.filter fun e => ∀ v : Fin k, v ∈ e → v ∈ C
  have hpart : kept.card + rem.card = T.edgeFinset.card := by
    have hdisj : Disjoint kept rem := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨_, hall⟩ := mem_filter.mp h1
      obtain ⟨_, v, hv, hnc⟩ := (hrem e).mp h2
      exact hnc (hall v hv)
    have hunion : kept ∪ rem = T.edgeFinset := by
      ext e
      simp only [kept, Finset.mem_union, mem_filter, hrem]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        by_cases hall : ∀ v : Fin k, v ∈ e → v ∈ C
        · exact Or.inl ⟨he, hall⟩
        · push Not at hall
          exact Or.inr ⟨he, hall⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbij : (T.induce C).edgeFinset.card = kept.card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk]
        refine mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact a.2
        · exact b.2
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heT, hall⟩ := mem_filter.mp he
      rw [mem_edgeFinset] at heT
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ C := hall a (Sym2.mem_mk_left a b)
        have hb : b ∈ C := hall b (Sym2.mem_mk_right a b)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr heT, Sym2.map_mk Subtype.val _ _⟩
  rw [hbij]
  exact hpart

private lemma bare_path_core_card_edges {k m : ℕ} (T : SimpleGraph (Fin k))
    (bp : Fin m × Fin 12 → Fin k)
    (hinj : Injective bp)
    (hadj : ∀ i (j : Fin 11), T.Adj (bp (i, j.castSucc)) (bp (i, j.succ)))
    (hdeg : ∀ i j, T.degree (bp (i, j)) = 2) :
    let C : Set (Fin k) := {x : Fin k | ∀ (i : Fin m) (j : Fin 10), x ≠ bp (i, ⟨j.1 + 1, by omega⟩)}
    Fintype.card C + 10 * m = k ∧
    (T.induce C).edgeFinset.card + 11 * m = T.edgeFinset.card := by
  classical
  intro C
  let intr : Finset (Fin k) :=
    univ.image fun p : Fin m × Fin 10 => bp (p.1, ⟨p.2.1 + 1, by omega⟩)
  have hintr_card : intr.card = 10 * m := by
    have hinj' : Injective (fun p : Fin m × Fin 10 => bp (p.1, ⟨p.2.1 + 1, by omega⟩)) := by
      intro p q hpq
      have h := hinj hpq
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hC_card : Fintype.card C + 10 * m = k := by
    have hcomp : (univ.filter fun x : Fin k => x ∈ C) = univ \ intr := by
      ext x
      simp only [C, intr, mem_filter, mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
        Set.mem_ofPred_eq, not_exists, Prod.forall]
      constructor
      · intro h i j heq; exact h i j heq.symm
      · intro h i j heq; exact h i j heq.symm
    have h1 : Fintype.card C = (univ \ intr).card := by
      rw [← hcomp, ← Fintype.card_subtype]
    have h2 : (univ \ intr).card + intr.card = k := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let remE : Finset (Sym2 (Fin k)) :=
    univ.image fun p : Fin m × Fin 11 => s(bp (p.1, p.2.castSucc), bp (p.1, p.2.succ))
  have hremE_card : remE.card = 11 * m := by
    have hinjE : Injective (fun p : Fin m × Fin 11 =>
        s(bp (p.1, p.2.castSucc), bp (p.1, p.2.succ))) := by
      intro p q hpq
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h := hinj h1
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      · have h1' := hinj h1
        have h2' := hinj h2
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1' h2'
        omega
    rw [Finset.card_image_of_injective _ hinjE, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hrem_iff : ∀ e, e ∈ remE ↔ e ∈ T.edgeFinset ∧ ∃ v : Fin k, v ∈ e ∧ v ∉ C := by
    intro e
    simp only [mem_edgeFinset, remE, Finset.mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, r⟩, rfl⟩
      refine ⟨hadj i r, ?_⟩
      by_cases hr : r.1 = 0
      · refine ⟨bp (i, r.succ), Sym2.mem_mk_right _ _, ?_⟩
        simp only [C, Set.mem_ofPred_eq, not_forall, not_ne_iff]
        exact ⟨i, ⟨0, by omega⟩, congrArg bp (Prod.ext rfl (Fin.ext (by simp [hr])))⟩
      · refine ⟨bp (i, r.castSucc), Sym2.mem_mk_left _ _, ?_⟩
        simp only [C, Set.mem_ofPred_eq, not_forall, not_ne_iff]
        exact ⟨i, ⟨r.1 - 1, by omega⟩, congrArg bp (Prod.ext rfl (Fin.ext (by simp; omega)))⟩
    · rintro ⟨he, v, hv, hnc⟩
      simp only [C, Set.mem_ofPred_eq, not_forall, not_ne_iff] at hnc
      obtain ⟨i, j, rfl⟩ := hnc
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · rcases bare_path_interior_neighbors T bp hinj hadj hdeg i j he with rfl | rfl
          · refine ⟨(i, ⟨j.1, by omega⟩), ?_⟩
            rw [Sym2.eq_swap]
            rfl
          · exact ⟨(i, ⟨j.1 + 1, by omega⟩), rfl⟩
        · rcases bare_path_interior_neighbors T bp hinj hadj hdeg i j he.symm with rfl | rfl
          · exact ⟨(i, ⟨j.1, by omega⟩), rfl⟩
          · refine ⟨(i, ⟨j.1 + 1, by omega⟩), ?_⟩
            rw [Sym2.eq_swap]
            rfl
  have hE := induce_edgeFinset_card_add_removed T C remE hrem_iff
  rw [hremE_card] at hE
  exact ⟨hC_card, by convert hE⟩

private lemma leaf_pair_core_card_edges {k : ℕ} (T : SimpleGraph (Fin k))
    (L P : Fin 2 → Fin k)
    (hL01 : L 0 ≠ L 1) (hP0L1 : P 0 ≠ L 1)
    (hAdj : ∀ b z, T.Adj (L b) z ↔ z = P b) :
    let C : Set (Fin k) := {x : Fin k | ∀ r : Fin 2, x ≠ L r}
    Fintype.card C + 2 = k ∧
    (T.induce C).edgeFinset.card + 2 = T.edgeFinset.card ∧
    (∀ b : Fin 2, P b ∈ C) := by
  classical
  intro C
  have hP_mem : ∀ b : Fin 2, P b ∈ C := by
    intro b r heq
    have hadj : T.Adj (L b) (P b) := (hAdj b (P b)).mpr rfl
    rw [heq] at hadj
    fin_cases b <;> fin_cases r
    · exact T.ne_of_adj hadj rfl
    · exact hP0L1 (((hAdj 0 (L 1)).mp hadj).symm)
    · exact hP0L1 (((hAdj 0 (L 1)).mp hadj.symm).symm)
    · exact T.ne_of_adj hadj rfl
  let ls : Finset (Fin k) := {L 0, L 1}
  have hls_card : ls.card = 2 := Finset.card_pair hL01
  have hC_card : Fintype.card C + 2 = k := by
    have hcomp : (univ.filter fun x : Fin k => x ∈ C) = univ \ ls := by
      ext x
      simp only [C, ls, mem_filter, mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_ofPred_eq, Fin.forall_fin_two, not_or]
    have h1 : Fintype.card C = (univ \ ls).card := by
      rw [← hcomp, ← Fintype.card_subtype]
    have h2 : (univ \ ls).card + ls.card = k := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have he_ne : s(L 0, P 0) ≠ s(L 1, P 1) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hL01 h1
    · exact hP0L1 h2
  let remE : Finset (Sym2 (Fin k)) := {s(L 0, P 0), s(L 1, P 1)}
  have hremE_card : remE.card = 2 := Finset.card_pair he_ne
  have hrem_iff : ∀ e, e ∈ remE ↔ e ∈ T.edgeFinset ∧ ∃ v : Fin k, v ∈ e ∧ v ∉ C := by
    intro e
    simp only [mem_edgeFinset, remE, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · refine ⟨(hAdj 0 (P 0)).mpr rfl, L 0, Sym2.mem_mk_left _ _, ?_⟩
        intro h; exact h 0 rfl
      · refine ⟨(hAdj 1 (P 1)).mpr rfl, L 1, Sym2.mem_mk_left _ _, ?_⟩
        intro h; exact h 1 rfl
    · rintro ⟨he, v, hv, hnc⟩
      simp only [C, Set.mem_ofPred_eq, Fin.forall_fin_two, not_and_or, not_ne_iff] at hnc
      induction e using Sym2.ind with
      | _ a b =>
        rcases hnc with rfl | rfl
        · rcases Sym2.mem_iff.mp hv with rfl | rfl
          · left; rw [(hAdj 0 b).mp he]
          · left; rw [(hAdj 0 a).mp he.symm, Sym2.eq_swap]
        · rcases Sym2.mem_iff.mp hv with rfl | rfl
          · right; rw [(hAdj 1 b).mp he]
          · right; rw [(hAdj 1 a).mp he.symm, Sym2.eq_swap]
  have hE := induce_edgeFinset_card_add_removed T C remE hrem_iff
  rw [hremE_card] at hE
  exact ⟨hC_card, by convert hE, hP_mem⟩

private lemma mem_C_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (C : ∀ k, Set (Fin k))
    {x : Fin k₁} (hx : x ∈ C k₁) : (⟨x.1, h ▸ x.2⟩ : Fin k₂) ∈ C k₂ := by
  subst h; exact hx

private lemma f_lo_cast {r n : ℕ} {C : ∀ k, Set (Fin k)} {sz : Fin r → ℕ}
    (e_core : ∀ i : Fin r, C (i.1 + 2) ≃ Fin (sz i))
    (f_lo : ∀ i : Fin r, Fin (sz i) ↪ Fin n)
    {i j : Fin r} (hij : j = i) (x : C (i.1 + 2))
    (hx : (⟨x.1.1, by omega⟩ : Fin (j.1 + 2)) ∈ C (j.1 + 2)) :
    f_lo j (e_core j ⟨⟨x.1.1, by omega⟩, hx⟩) = f_lo i (e_core i x) := by
  subst hij; rfl

private lemma U_target_eq_of_eq {n k₁ k₂ : ℕ} (h : k₁ = k₂)
    (C : ∀ k, Set (Fin k)) (f : ∀ k, Fin k → Fin n) :
    (univ.filter fun v : Fin n => ∀ x : Fin k₁, x ∈ C k₁ → f k₁ x ≠ v) =
    (univ.filter fun v : Fin n => ∀ x : Fin k₂, x ∈ C k₂ → f k₂ x ≠ v) := by
  subst h; rfl

private lemma h0_edge_count {n : ℕ} (hn : 8 ≤ n)
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (f_big : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n)
    (hT_big : ∀ k ∈ Finset.Ioc (7 * n / 8) n, (T k).IsTree)
    (hbig_disj : ∀ k l : Finset.Ioc (7 * n / 8) n, k.1 < l.1 →
      Disjoint ((T k.1).map (f_big k)).edgeSet ((T l.1).map (f_big l)).edgeSet)
    (H₀ : SimpleGraph (Fin n))
    (hH0_eq : H₀ = (⨆ k : Finset.Ioc (7 * n / 8) n, (T k.1).map (f_big k))ᶜ) :
    H₀.edgeFinset.card = ∑ i : Fin (7 * n / 8 - 1), (i.1 + 1) := by
  classical
  let G_big (k : Finset.Ioc (7 * n / 8) n) : SimpleGraph (Fin n) := (T k.1).map (f_big k)
  have hpw : (Set.univ : Set (Finset.Ioc (7 * n / 8) n)).PairwiseDisjoint
      (fun k => (G_big k).edgeSet) := by
    intro a _ b _ hne
    have hval : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hbig_disj a b hlt
    · exact (hbig_disj b a hgt).symm
  have hcompl := complement_edgeFinset_card (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k)
  have hsup := iSup_edgeFinset_card G_big hpw
  have hbig_sum : (∑ k : Finset.Ioc (7 * n / 8) n, (G_big k).edgeFinset.card) =
      ∑ k ∈ Finset.Ioc (7 * n / 8) n, (k - 1) := by
    have hterm : ∀ k : Finset.Ioc (7 * n / 8) n, (G_big k).edgeFinset.card = k.1 - 1 := by
      intro k
      dsimp only [G_big]
      have hmap := map_emb_edgeFinset_card (T k.1) (f_big k)
      have hcard : ((T k.1).map (f_big k)).edgeFinset.card = (T k.1).edgeFinset.card := by
        convert hmap
      rw [hcard]
      have ht := (hT_big k.1 k.2).card_edgeFinset
      rw [Fintype.card_fin] at ht
      omega
    simp_rw [hterm]
    exact Finset.sum_coe_sort (Finset.Ioc (7 * n / 8) n) (fun k => k - 1)
  have hsmall_sum : (∑ i : Fin (7 * n / 8 - 1), (i.1 + 1)) =
      ∑ k ∈ Finset.Icc 2 (7 * n / 8), (k - 1) := by
    refine Finset.sum_bij (fun i _ => i.1 + 2) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; exact Fin.ext (by omega)
    · intro k hk
      have hkm := Finset.mem_Icc.mp hk
      exact ⟨⟨k - 2, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro i _; omega
  have hpart : (∑ k ∈ Finset.Icc 2 (7 * n / 8), (k - 1)) +
      (∑ k ∈ Finset.Ioc (7 * n / 8) n, (k - 1)) = n.choose 2 := by
    rw [← Finset.sum_union]
    · have hunion : Finset.Icc 2 (7 * n / 8) ∪ Finset.Ioc (7 * n / 8) n = Finset.Icc 2 n := by
        ext k
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hunion, Erdos743.sum_Icc_two_sub_one n]
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_Icc.mp hk1).2
      have h2 := (Finset.mem_Ioc.mp hk2).1
      omega
  have hH0c : H₀.edgeFinset.card = (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k)ᶜ.edgeFinset.card :=
    edgeFinset_card_eq_of_eq hH0_eq
  have hsup' : (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k).edgeFinset.card =
      ∑ k ∈ Finset.Ioc (7 * n / 8) n, (k - 1) := by
    rw [← hbig_sum]; convert hsup
  omega


private lemma card_set_eq_of_eq_univ {k : ℕ} {C : Set (Fin k)} [Fintype C] (h : C = Set.univ) :
    Fintype.card C = k := by
  subst h
  rw [Fintype.card_congr (Equiv.Set.univ (Fin k)), Fintype.card_fin]

private lemma card_induce_of_set_eq {k : ℕ} (T : SimpleGraph (Fin k))
    {C₁ C₂ : Set (Fin k)} [Fintype C₁] [Fintype C₂]
    [Fintype (T.induce C₁).edgeSet] [Fintype (T.induce C₂).edgeSet]
    (h : C₁ = C₂) :
    Fintype.card C₁ = Fintype.card C₂ ∧
    (T.induce C₁).edgeFinset.card = (T.induce C₂).edgeFinset.card := by
  subst h
  exact ⟨by convert rfl, by convert rfl⟩

private lemma floor_m_calibration {p η : ℝ} {n jCard kCard : ℕ}
    (hp0 : 0 < p) (hp_tiny : p ≤ (1 : ℝ) / 1000000) (_hη : 0 < η)
    (hn4000 : 4000 ≤ n) (hj : jCard = n / 1000) (hk : kCard ≤ n)
    (h11_le_ηn : (11 : ℝ) ≤ η * (n : ℝ)) :
    let m : ℕ := Nat.floor (p * (n : ℝ) ^ 2 / (22 * (jCard : ℝ)))
    m ≤ n / 1000 ∧
    |((2 * kCard + 11 * jCard * m : ℕ) : ℝ) - p * (n : ℝ) ^ 2 / 2| ≤ η * (n : ℝ) ^ 2 ∧
    |(2 * (jCard : ℝ) * (m : ℝ)) / (n : ℝ) - p * (n : ℝ) / 11| ≤ 1 := by
  intro m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hj_pos : 0 < jCard := by omega
  have hJpos : (0 : ℝ) < (jCard : ℝ) := by exact_mod_cast hj_pos
  have hJcard_ge : (n : ℝ) / 2000 ≤ (jCard : ℝ) := by
    rw [hj]
    have hnat : n ≤ 2000 * (n / 1000) := by omega
    have hreal : (n : ℝ) ≤ 2000 * ((n / 1000 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_le : m ≤ n / 1000 := by
    have hval_le : p * (n : ℝ) ^ 2 / (22 * (jCard : ℝ)) ≤ ((n / 1000 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 22 * (jCard : ℝ))]
      have h1 : p * (n : ℝ) ^ 2 ≤ ((1 : ℝ) / 1000000) * (n : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (n : ℝ)]
      have h2 : (n : ℝ) / 2000 ≤ ((n / 1000 : ℕ) : ℝ) := by
        rw [← hj]; exact hJcard_ge
      have h3 : (11 : ℝ) / 2000000 * (n : ℝ) ^ 2 ≤
          ((n / 1000 : ℕ) : ℝ) * (22 * (jCard : ℝ)) := by
        have hmul : ((n : ℝ) / 2000) * (22 * ((n : ℝ) / 2000)) ≤
            ((n / 1000 : ℕ) : ℝ) * (22 * (jCard : ℝ)) := by gcongr
        nlinarith
      nlinarith
    exact Nat.floor_le_of_le hval_le
  have hm_ub : (m : ℝ) ≤ p * (n : ℝ) ^ 2 / (22 * (jCard : ℝ)) := Nat.floor_le (by positivity)
  have hm_lb : p * (n : ℝ) ^ 2 / (22 * (jCard : ℝ)) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  have hrem : |((2 * kCard + 11 * jCard * m : ℕ) : ℝ) - p * (n : ℝ) ^ 2 / 2| ≤ η * (n : ℝ) ^ 2 := by
    have h11_ub : 11 * (jCard : ℝ) * (m : ℝ) ≤ p * (n : ℝ) ^ 2 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hm_ub (by positivity : (0 : ℝ) ≤ 11 * (jCard : ℝ))
      have h2 : 11 * (jCard : ℝ) * (p * (n : ℝ) ^ 2 / (22 * (jCard : ℝ))) = p * (n : ℝ) ^ 2 / 2 := by
        field_simp; ring
      linarith
    have h11_lb : p * (n : ℝ) ^ 2 / 2 - 11 * (jCard : ℝ) < 11 * (jCard : ℝ) * (m : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hm_lb (by positivity : (0 : ℝ) < 11 * (jCard : ℝ))
      have h2 : 11 * (jCard : ℝ) * (p * (n : ℝ) ^ 2 / (22 * (jCard : ℝ)) - 1) =
          p * (n : ℝ) ^ 2 / 2 - 11 * (jCard : ℝ) := by
        field_simp; ring
      linarith
    have hJ_le_n : (jCard : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show jCard ≤ n by omega)
    have hK_le_n : (kCard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have h11n : (11 : ℝ) * (n : ℝ) ≤ η * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h11_le_ηn (le_of_lt hn_pos)
      nlinarith
    rw [abs_le]
    push_cast
    constructor <;> linarith
  have heJ : |(2 * (jCard : ℝ) * (m : ℝ)) / (n : ℝ) - p * (n : ℝ) / 11| ≤ 1 := by
    have heJ_ub : (2 * (jCard : ℝ) * (m : ℝ)) / (n : ℝ) ≤ p * (n : ℝ) / 11 := by
      have h1 : 2 * (jCard : ℝ) * (m : ℝ) ≤ p * (n : ℝ) ^ 2 / 11 := by
        have := mul_le_mul_of_nonneg_left hm_ub (by positivity : (0 : ℝ) ≤ 2 * (jCard : ℝ))
        have heq : 2 * (jCard : ℝ) * (p * (n : ℝ) ^ 2 / (22 * (jCard : ℝ))) =
            p * (n : ℝ) ^ 2 / 11 := by field_simp; ring
        linarith
      rw [div_le_iff₀ hn_pos]
      linarith
    have heJ_lb : p * (n : ℝ) / 11 - 1 ≤ (2 * (jCard : ℝ) * (m : ℝ)) / (n : ℝ) := by
      have h1 : p * (n : ℝ) ^ 2 / 11 - 2 * (jCard : ℝ) < 2 * (jCard : ℝ) * (m : ℝ) := by
        have := mul_lt_mul_of_pos_left hm_lb (by positivity : (0 : ℝ) < 2 * (jCard : ℝ))
        have heq : 2 * (jCard : ℝ) * (p * (n : ℝ) ^ 2 / (22 * (jCard : ℝ)) - 1) =
            p * (n : ℝ) ^ 2 / 11 - 2 * (jCard : ℝ) := by field_simp; ring
        linarith
      have h2J_le : 2 * (jCard : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show 2 * jCard ≤ n by omega)
      rw [le_div_iff₀ hn_pos]
      nlinarith
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hm_le, hrem, heJ⟩

private lemma transfer_K_sum {n r : ℕ} {p ε δ : ℝ}
    {K : Finset ℕ} {Ksub : Finset (Fin r)} (eK : K ≃ Ksub) (hKsub_card : Ksub.card = K.card)
    (H : SimpleGraph (Fin n)) (U_tgt : ℕ → Finset (Fin n)) (U_lo : Fin r → Finset (Fin n))
    (pK_tgt : K × Fin 2 → Fin n) (pK_lo : Ksub × Fin 2 → Fin n)
    (hpK_eq : ∀ (k : K) (t : Fin 2), pK_tgt (k, t) = pK_lo (eK k, t))
    (hU_eq : ∀ k : K, U_tgt k.1 = U_lo (eK k).1)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hδ_p2 : δ ≤ ε * p ^ 2) (hKcard : 4 * n ≤ 3 * (2 * K.card))
    (hpK_qr : ∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
      |(∑ s : Ksub × Fin 2, if ∀ x ∈ X, H.Adj (pK_lo s) x ∧ x ∈ U_lo s.1.1
        then (((U_lo s.1.1).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0) -
        p ^ X.card * (2 * Ksub.card : ℝ)| ≤ δ * (n : ℝ)) :
    ∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
      |(∑ s : K × Fin 2, if ∀ x ∈ X, H.Adj (pK_tgt s) x ∧ x ∈ U_tgt s.1.1
        then (((U_tgt s.1.1).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0) -
        p ^ X.card * (2 * K.card : ℝ)| ≤ ε * (p ^ X.card * (2 * K.card : ℝ)) := by
  intro X hX1 hX2
  have hsum_eq :
      (∑ s : K × Fin 2, if ∀ x ∈ X, H.Adj (pK_tgt s) x ∧ x ∈ U_tgt s.1.1
        then (((U_tgt s.1.1).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0) =
      ∑ s : Ksub × Fin 2, if ∀ x ∈ X, H.Adj (pK_lo s) x ∧ x ∈ U_lo s.1.1
        then (((U_lo s.1.1).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0 := by
    refine Finset.sum_equiv (Equiv.prodCongr eK (Equiv.refl (Fin 2))) (fun _ => by simp) ?_
    rintro ⟨k, t⟩ _
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hpK_eq k t, hU_eq k]
  have hEst := hpK_qr X hX1 hX2
  rw [hKsub_card] at hEst
  rw [hsum_eq]
  have hp_pow : p ^ 2 ≤ p ^ X.card := by
    have : X.card = 1 ∨ X.card = 2 := by omega
    rcases this with h | h
    · rw [h]; nlinarith
    · rw [h]
  have h2K : (n : ℝ) ≤ (2 * K.card : ℝ) := by
    have : n ≤ 2 * K.card := by omega
    exact_mod_cast this
  have htarget : δ * (n : ℝ) ≤ ε * (p ^ X.card * (2 * (K.card : ℝ))) := by
    have h1 : p ^ 2 * (n : ℝ) ≤ p ^ X.card * (2 * (K.card : ℝ)) :=
      mul_le_mul hp_pow h2K (le_of_lt hn_pos) (by positivity)
    have h2 : δ * (n : ℝ) ≤ ε * (p ^ 2 * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hδ_p2 (le_of_lt hn_pos)
      linarith
    have h3 : ε * (p ^ 2 * (n : ℝ)) ≤ ε * (p ^ X.card * (2 * (K.card : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
    linarith
  exact hEst.trans htarget

private lemma transfer_HY {n r : ℕ} {p ε δ : ℝ}
    {J K : Finset ℕ} {Jsub Ksub : Finset (Fin r)}
    (hr : r = 7 * n / 8 - 1) (hn4000 : 4000 ≤ n)
    (hJsub : J ⊆ Icc ((n + 3) / 4) (n / 2)) (hKsub : K ⊆ Icc 3 (3 * n / 4))
    (hJdef : Jsub = univ.filter fun i : Fin r => i.1 + 2 ∈ J)
    (hKdef : Ksub = univ.filter fun i : Fin r => i.1 + 2 ∈ K)
    (H : SimpleGraph (Fin n)) (U_tgt : ℕ → Finset (Fin n)) (U_lo : Fin r → Finset (Fin n))
    (hU_eq : ∀ i : Fin r, U_tgt (i.1 + 2) = U_lo i)
    (hα_ge : ∀ i ∈ Jsub ∪ Ksub, (1 : ℝ) / 4 ≤ ((U_lo i).card : ℝ) / (n : ℝ))
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hδ_p2_16 : δ ≤ ε * p ^ 2 / 16)
    (hHY_qr : ∀ (X : Finset (Fin n)) (Y : Finset (Fin r)), Y ⊆ Jsub ∪ Ksub → X.card ≤ 2 → Y.card ≤ 2 →
      |((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ i ∈ Y, z ∈ U_lo i).card : ℝ) -
        p ^ X.card * (∏ i ∈ Y, (((U_lo i).card : ℝ) / (n : ℝ))) * (n : ℝ)| ≤ δ * (n : ℝ)) :
    ∀ (X : Finset (Fin n)) (Y : Finset ℕ), Y ⊆ J ∪ K → X.card ≤ 2 → Y.card ≤ 2 →
      |((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U_tgt k).card : ℝ) -
        p ^ X.card * (∏ k ∈ Y, (((U_tgt k).card : ℝ) / (n : ℝ))) * (n : ℝ)| ≤
        ε * (p ^ X.card * (∏ k ∈ Y, (((U_tgt k).card : ℝ) / (n : ℝ))) * (n : ℝ)) := by
  intro X Y hYsub hX2 hY2
  let Ysub : Finset (Fin r) := univ.filter fun i => i.1 + 2 ∈ Y
  have hYsub_sub : Ysub ⊆ Jsub ∪ Ksub := by
    intro i hi
    have hmem := hYsub (mem_filter.mp hi).2
    rw [hJdef, hKdef]
    rcases mem_union.mp hmem with hJ | hK
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hJ⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hK⟩)
  have hYsub_card : Ysub.card = Y.card := by
    refine Finset.card_bij (fun i _ => i.1 + 2) ?_ ?_ ?_
    · intro i hi; exact (mem_filter.mp hi).2
    · intro a _ b _ hab; exact Fin.ext (by omega)
    · intro k hk
      have hkm : 2 ≤ k ∧ k ≤ 7 * n / 8 := by
        rcases mem_union.mp (hYsub hk) with hJ | hK
        · have := Finset.mem_Icc.mp (hJsub hJ); omega
        · have := Finset.mem_Icc.mp (hKsub hK); omega
      exact ⟨⟨k - 2, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa [show k - 2 + 2 = k by omega] using hk⟩, by dsimp; omega⟩
  have hfilt_eq :
      (univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U_tgt k) =
      univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ i ∈ Ysub, z ∈ U_lo i := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h i hi
      rw [← hU_eq i]
      exact h (i.1 + 2) (mem_filter.mp hi).2
    · intro h k hk
      have hkm : 2 ≤ k ∧ k ≤ 7 * n / 8 := by
        rcases mem_union.mp (hYsub hk) with hJ | hK
        · have := Finset.mem_Icc.mp (hJsub hJ); omega
        · have := Finset.mem_Icc.mp (hKsub hK); omega
      let i : Fin r := ⟨k - 2, by omega⟩
      have hik : i.1 + 2 = k := by dsimp [i]; omega
      have hiY : i ∈ Ysub := mem_filter.mpr ⟨mem_univ _, by rwa [hik]⟩
      have hz := h i hiY
      rw [← hU_eq i] at hz
      simpa [hik] using hz
  have hprod_eq :
      (∏ k ∈ Y, (((U_tgt k).card : ℝ) / (n : ℝ))) =
        ∏ i ∈ Ysub, (((U_lo i).card : ℝ) / (n : ℝ)) := by
    symm
    refine Finset.prod_bij (fun i _ => i.1 + 2) ?_ ?_ ?_ ?_
    · intro i hi; exact (mem_filter.mp hi).2
    · intro a _ b _ hab; exact Fin.ext (by omega)
    · intro k hk
      have hkm : 2 ≤ k ∧ k ≤ 7 * n / 8 := by
        rcases mem_union.mp (hYsub hk) with hJ | hK
        · have := Finset.mem_Icc.mp (hJsub hJ); omega
        · have := Finset.mem_Icc.mp (hKsub hK); omega
      exact ⟨⟨k - 2, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa [show k - 2 + 2 = k by omega] using hk⟩, by dsimp; omega⟩
    · intro i _; rw [hU_eq i]
  have hEst := hHY_qr X Ysub hYsub_sub hX2 (by rw [hYsub_card]; exact hY2)
  rw [hfilt_eq, hprod_eq]
  have hp_pow : p ^ 2 ≤ p ^ X.card := by
    have : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 := by omega
    rcases this with h | h | h
    · rw [h]; nlinarith
    · rw [h]; nlinarith
    · rw [h]
  have hprod_ge : ((1 : ℝ) / 16) ≤ ∏ i ∈ Ysub, (((U_lo i).card : ℝ) / (n : ℝ)) := by
    have h1 : ∏ i ∈ Ysub, ((1 : ℝ) / 4) ≤ ∏ i ∈ Ysub, (((U_lo i).card : ℝ) / (n : ℝ)) :=
      Finset.prod_le_prod (fun _ _ => by norm_num) fun i hi => hα_ge i (hYsub_sub hi)
    rw [Finset.prod_const] at h1
    have hpow : ((1 : ℝ) / 16) ≤ ((1 : ℝ) / 4) ^ Ysub.card := by
      have : Ysub.card = 0 ∨ Ysub.card = 1 ∨ Ysub.card = 2 := by omega
      rcases this with h | h | h <;> rw [h] <;> norm_num
    exact hpow.trans h1
  have htarget : δ * (n : ℝ) ≤
      ε * (p ^ X.card * (∏ i ∈ Ysub, (((U_lo i).card : ℝ) / (n : ℝ))) * (n : ℝ)) := by
    have h1 : p ^ 2 * ((1 : ℝ) / 16) ≤
        p ^ X.card * (∏ i ∈ Ysub, (((U_lo i).card : ℝ) / (n : ℝ))) :=
      mul_le_mul hp_pow hprod_ge (by norm_num) (by positivity)
    have h2 : δ ≤ ε * (p ^ 2 * ((1 : ℝ) / 16)) := by linarith
    have h3 : δ ≤ ε * (p ^ X.card * (∏ i ∈ Ysub, (((U_lo i).card : ℝ) / (n : ℝ)))) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hε))
    have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hn_pos)
    linarith
  exact hEst.trans htarget

private lemma transfer_J_U {n r : ℕ} {ε δ : ℝ}
    {J : Finset ℕ} {Jsub : Finset (Fin r)} (eJ : J ≃ Jsub) (hJsub_card : Jsub.card = J.card)
    (U_tgt : ℕ → Finset (Fin n)) (U_lo : Fin r → Finset (Fin n))
    (hU_eq : ∀ k : J, U_tgt k.1 = U_lo (eJ k).1)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hε : 0 < ε) (hδ_2000 : δ ≤ ε / 2000)
    (hJcard_ge : (n : ℝ) / 2000 ≤ (J.card : ℝ))
    (hJ_U : ∀ X : Finset (Fin n), X.card ≤ 2 →
      |(∑ i : Jsub, if ∀ x ∈ X, x ∈ U_lo i.1
        then (((U_lo i.1).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0) - (Jsub.card : ℝ)| ≤ δ * (n : ℝ)) :
    ∀ X : Finset (Fin n), X.card ≤ 2 →
      |(∑ k : J, if ∀ x ∈ X, x ∈ U_tgt k.1
        then (((U_tgt k.1).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0) - (J.card : ℝ)| ≤ ε * (J.card : ℝ) := by
  intro X hX2
  have hsum_eq :
      (∑ k : J, if ∀ x ∈ X, x ∈ U_tgt k.1
        then (((U_tgt k.1).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0) =
      ∑ i : Jsub, if ∀ x ∈ X, x ∈ U_lo i.1
        then (((U_lo i.1).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0 := by
    refine Finset.sum_equiv eJ (fun _ => by simp) ?_
    intro k _
    simp only [hU_eq k]
  have hEst := hJ_U X hX2
  rw [hJsub_card] at hEst
  rw [hsum_eq]
  have htarget : δ * (n : ℝ) ≤ ε * (J.card : ℝ) := by
    have h1 : δ * (n : ℝ) ≤ (ε / 2000) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_2000 (le_of_lt hn_pos)
    have h2 : (ε / 2000) * (n : ℝ) = ε * ((n : ℝ) / 2000) := by ring
    have h3 : ε * ((n : ℝ) / 2000) ≤ ε * (J.card : ℝ) :=
      mul_le_mul_of_nonneg_left hJcard_ge (le_of_lt hε)
    linarith
  exact hEst.trans htarget

private lemma transfer_J_eJ {n r m : ℕ} {p ε δ : ℝ}
    {J : Finset ℕ} {Jsub : Finset (Fin r)} (eJ : J ≃ Jsub) (hJsub_card : Jsub.card = J.card)
    (U_tgt : ℕ → Finset (Fin n)) (U_lo : Fin r → Finset (Fin n))
    (u_tgt v_tgt : J → Fin m → Fin n) (u_lo v_lo : Jsub → Fin m → Fin n)
    (hU_eq : ∀ k : J, U_tgt k.1 = U_lo (eJ k).1)
    (hu_eq : ∀ (k : J) (t : Fin m), u_tgt k t = u_lo (eJ k) t)
    (hv_eq : ∀ (k : J) (t : Fin m), v_tgt k t = v_lo (eJ k) t)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hδ_p22 : δ ≤ ε * p / 22)
    (h22_le_εpn : (22 : ℝ) ≤ ε * p * (n : ℝ))
    (hdiff : |(2 * (J.card : ℝ) * (m : ℝ)) / (n : ℝ) - p * (n : ℝ) / 11| ≤ 1)
    (hJ_eJ : ∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
      |(∑ i : Jsub, if ∀ y ∈ Y, y ∈ U_lo i.1
        then (((U_lo i.1).card : ℝ) / (n : ℝ))⁻¹ ^ Y.card *
          (((univ.filter fun t : Fin m => u_lo i t = x).card +
            (univ.filter fun t : Fin m => v_lo i t = x).card : ℕ) : ℝ) else 0) -
        (2 * (Jsub.card : ℝ) * (m : ℝ)) / (n : ℝ)| ≤ δ * (n : ℝ)) :
    ∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
      |(∑ k : J, if ∀ y ∈ Y, y ∈ U_tgt k.1
        then (((U_tgt k.1).card : ℝ) / (n : ℝ))⁻¹ ^ Y.card *
          (((univ.filter fun t : Fin m => u_tgt k t = x).card +
            (univ.filter fun t : Fin m => v_tgt k t = x).card : ℕ) : ℝ) else 0) -
        p * (n : ℝ) / 11| ≤ ε * (p * (n : ℝ) / 11) := by
  intro x Y hY1 hxY
  have hsum_eq :
      (∑ k : J, if ∀ y ∈ Y, y ∈ U_tgt k.1
        then (((U_tgt k.1).card : ℝ) / (n : ℝ))⁻¹ ^ Y.card *
          (((univ.filter fun t : Fin m => u_tgt k t = x).card +
            (univ.filter fun t : Fin m => v_tgt k t = x).card : ℕ) : ℝ) else 0) =
      ∑ i : Jsub, if ∀ y ∈ Y, y ∈ U_lo i.1
        then (((U_lo i.1).card : ℝ) / (n : ℝ))⁻¹ ^ Y.card *
          (((univ.filter fun t : Fin m => u_lo i t = x).card +
            (univ.filter fun t : Fin m => v_lo i t = x).card : ℕ) : ℝ) else 0 := by
    refine Finset.sum_equiv eJ (fun _ => by simp) ?_
    intro k _
    simp only [hU_eq k, hu_eq k, hv_eq k]
  have hEst := hJ_eJ x Y hY1 hxY
  rw [hJsub_card] at hEst
  rw [hsum_eq]
  have htr := abs_sub_le
    (∑ i : Jsub, if ∀ y ∈ Y, y ∈ U_lo i.1
      then (((U_lo i.1).card : ℝ) / (n : ℝ))⁻¹ ^ Y.card *
        (((univ.filter fun t : Fin m => u_lo i t = x).card +
          (univ.filter fun t : Fin m => v_lo i t = x).card : ℕ) : ℝ) else 0)
    ((2 * (J.card : ℝ) * (m : ℝ)) / (n : ℝ)) (p * (n : ℝ) / 11)
  have h1_le : (1 : ℝ) ≤ (ε * p / 22) * (n : ℝ) := by linarith
  have hδn : δ * (n : ℝ) ≤ (ε * p / 22) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hδ_p22 (le_of_lt hn_pos)
  linarith

private lemma pack_from_H2 {n r m : ℕ} {p ε δ : ℝ}
    (T : ∀ k, SimpleGraph (Fin k)) (J K : Finset ℕ)
    (bp : ∀ k : J, Fin (n / 1000) × Fin 12 → Fin k)
    (L P : ∀ k : K, Fin 2 → Fin k)
    (hr : r = 7 * n / 8 - 1) (hn4000 : 4000 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hδ_p2_16 : δ ≤ ε * p ^ 2 / 16) (hδ_2000 : δ ≤ ε / 2000)
    (hδ_p2 : δ ≤ ε * p ^ 2) (hδ_p22 : δ ≤ ε * p / 22)
    (h22_le_εpn : (22 : ℝ) ≤ ε * p * (n : ℝ))
    (hJsub : J ⊆ Icc ((n + 3) / 4) (n / 2)) (hJcard_ge : (n : ℝ) / 2000 ≤ (J.card : ℝ))
    (hKsub : K ⊆ Icc 3 (3 * n / 4)) (hKcard : 4 * n ≤ 3 * (2 * K.card))
    (hm_le : m ≤ n / 1000)
    (heJ_cal : |(2 * (J.card : ℝ) * (m : ℝ)) / (n : ℝ) - p * (n : ℝ) / 11| ≤ 1)
    (f_big : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n)
    (hbig_disj : ∀ k l : Finset.Ioc (7 * n / 8) n, k.1 < l.1 →
      Disjoint ((T k.1).map (f_big k)).edgeSet ((T l.1).map (f_big l)).edgeSet)
    (H₀ : SimpleGraph (Fin n))
    (hH0_eq : H₀ = (⨆ k : Finset.Ioc (7 * n / 8) n, (T k.1).map (f_big k))ᶜ)
    (C : ∀ k, Set (Fin k))
    (hC_def : ∀ k, C k = {x : Fin k |
      (∀ h : k ∈ J, ∀ (t : Fin m) (j : Fin 10), x ≠ bp ⟨k, h⟩ (⟨t.1, by omega⟩, ⟨j.1 + 1, by omega⟩)) ∧
      ∀ h : k ∈ K, ∀ s : Fin 2, x ≠ L ⟨k, h⟩ s})
    (hC_other : ∀ k : ℕ, k ∉ J → k ∉ K → C k = Set.univ)
    (hK_P_mem : ∀ (k : ℕ) (hk : k ∈ K) (t : Fin 2), P ⟨k, hk⟩ t ∈ C k)
    (hJ_end0_mem : ∀ (k : J) (t : Fin m), bp k (⟨t.1, by omega⟩, 0) ∈ C k.1)
    (hJ_end11_mem : ∀ (k : J) (t : Fin m), bp k (⟨t.1, by omega⟩, 11) ∈ C k.1)
    (sz : Fin r → ℕ) (e_core : ∀ i : Fin r, C (i.1 + 2) ≃ Fin (sz i))
    (F_lo : ∀ i : Fin r, SimpleGraph (Fin (sz i)))
    (hFlo_def : ∀ i : Fin r, F_lo i = ((T (i.1 + 2)).induce (C (i.1 + 2))).map (e_core i).toEmbedding)
    (Jsub Ksub : Finset (Fin r))
    (hJsub_def : Jsub = univ.filter fun i : Fin r => i.1 + 2 ∈ J)
    (hKsub_def : Ksub = univ.filter fun i : Fin r => i.1 + 2 ∈ K)
    (hJsub_mem : ∀ i : Jsub, i.1.1 + 2 ∈ J)
    (hKsub_mem : ∀ i : Ksub, i.1.1 + 2 ∈ K)
    (hJsub_card : Jsub.card = J.card) (hKsub_card : Ksub.card = K.card)
    (hsz_JK : ∀ i ∈ Jsub ∪ Ksub, sz i ≤ 3 * n / 4)
    (hsum_edges : (∑ i : Fin r, (F_lo i).edgeFinset.card) + (2 * K.card + 11 * J.card * m) =
      H₀.edgeFinset.card)
    (parK : ∀ i : Ksub, Fin 2 → Fin (sz i.1))
    (hparK_def : ∀ (i : Ksub) (t : Fin 2),
      parK i t = e_core i.1 ⟨P ⟨i.1.1 + 2, hKsub_mem i⟩ t, hK_P_mem _ (hKsub_mem i) t⟩)
    (endJ : ∀ i : Jsub, Fin m → Fin 2 → Fin (sz i.1))
    (hendJ0_def : ∀ (i : Jsub) (t : Fin m),
      endJ i t 0 = e_core i.1 ⟨bp ⟨i.1.1 + 2, hJsub_mem i⟩ (⟨t.1, by omega⟩, 0),
        hJ_end0_mem ⟨i.1.1 + 2, hJsub_mem i⟩ t⟩)
    (hendJ1_def : ∀ (i : Jsub) (t : Fin m),
      endJ i t 1 = e_core i.1 ⟨bp ⟨i.1.1 + 2, hJsub_mem i⟩ (⟨t.1, by omega⟩, 11),
        hJ_end11_mem ⟨i.1.1 + 2, hJsub_mem i⟩ t⟩)
    (f_lo : ∀ i : Fin r, Fin (sz i) ↪ Fin n)
    (hG_le : ∀ i : Fin r, (F_lo i).map (f_lo i) ≤ H₀)
    (hG_disj : ∀ i j : Fin r, i ≠ j → Disjoint ((F_lo i).map (f_lo i)).edgeSet ((F_lo j).map (f_lo j)).edgeSet)
    (hpK_mult : ∀ x : Fin n, ((univ.filter fun s : Ksub × Fin 2 => f_lo s.1.1 (parK s.1 s.2) = x).card) ^ 4 ≤ n)
    (hpK_qr : ∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
      |(∑ s : Ksub × Fin 2,
        if ∀ x ∈ X, (H₀ ⊓ (⨆ i : Fin r, (F_lo i).map (f_lo i))ᶜ).Adj (f_lo s.1.1 (parK s.1 s.2)) x ∧
          x ∈ (univ : Finset (Fin n)) \ univ.image (f_lo s.1.1)
        then ((((univ : Finset (Fin n)) \ univ.image (f_lo s.1.1)).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0) -
        p ^ X.card * (2 * Ksub.card : ℝ)| ≤ δ * (n : ℝ))
    (hHY_qr : ∀ (X : Finset (Fin n)) (Y : Finset (Fin r)), Y ⊆ Jsub ∪ Ksub → X.card ≤ 2 → Y.card ≤ 2 →
      |((univ.filter fun z => (∀ x ∈ X, (H₀ ⊓ (⨆ i : Fin r, (F_lo i).map (f_lo i))ᶜ).Adj x z) ∧
          ∀ i ∈ Y, z ∈ (univ : Finset (Fin n)) \ univ.image (f_lo i)).card : ℝ) -
        p ^ X.card * (∏ i ∈ Y, ((((univ : Finset (Fin n)) \ univ.image (f_lo i)).card : ℝ) / (n : ℝ))) * (n : ℝ)| ≤
        δ * (n : ℝ))
    (hJ_U : ∀ X : Finset (Fin n), X.card ≤ 2 →
      |(∑ i : Jsub, if ∀ x ∈ X, x ∈ (univ : Finset (Fin n)) \ univ.image (f_lo i.1)
        then ((((univ : Finset (Fin n)) \ univ.image (f_lo i.1)).card : ℝ) / (n : ℝ))⁻¹ ^ X.card else 0) -
        (Jsub.card : ℝ)| ≤ δ * (n : ℝ))
    (hJ_eJ : ∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
      |(∑ i : Jsub, if ∀ y ∈ Y, y ∈ (univ : Finset (Fin n)) \ univ.image (f_lo i.1)
        then ((((univ : Finset (Fin n)) \ univ.image (f_lo i.1)).card : ℝ) / (n : ℝ))⁻¹ ^ Y.card *
          (((univ.filter fun t : Fin m => f_lo i.1 (endJ i t 0) = x).card +
            (univ.filter fun t : Fin m => f_lo i.1 (endJ i t 1) = x).card : ℕ) : ℝ) else 0) -
        (2 * (Jsub.card : ℝ) * (m : ℝ)) / (n : ℝ)| ≤ δ * (n : ℝ))
    (hJ_pair : ∀ x y : Fin n, x ≠ y →
      (∑ i : Jsub, ((univ.filter fun t : Fin m =>
        s(f_lo i.1 (endJ i t 0), f_lo i.1 (endJ i t 1)) = s(x, y)).card : ℝ)) ≤ δ * (n : ℝ)) :
    ∃ (m' : ℕ) (hm' : m' ≤ n / 1000) (f : ∀ k, Fin k → Fin n) (H : SimpleGraph (Fin n)),
      let F {α} [Fintype α] (Q : α → Prop) := (univ.filter Q).card
      let b (k : J) (t : Fin m') j := bp k (⟨t.1, by omega⟩, j)
      let C' k := {x : Fin k | (∀ h : k ∈ J, ∀ t (j : Fin 10), x ≠ b ⟨k, h⟩ t ⟨j.1 + 1, by omega⟩) ∧
        ∀ h : k ∈ K, ∀ s, x ≠ L ⟨k, h⟩ s}
      let E k x y := ∃ a d, a ∈ C' k ∧ d ∈ C' k ∧ (T k).Adj a d ∧ f k a = x ∧ f k d = y
      let U k : Finset (Fin n) := univ.filter fun v => ∀ x : Fin k, x ∈ C' k → f k x ≠ v
      let α k : ℝ := ((U k).card : ℝ) / (n : ℝ)
      let pK (s : K × Fin 2) := f s.1 (P s.1 s.2)
      let u k t := f k.1 (b k t 0); let v k t := f k.1 (b k t 11)
      let eJ k x := F (fun t => u k t = x) + F (fun t => v k t = x)
      let nr (x y : ℝ) := |x - y| ≤ ε * y
      (∀ k ∈ Set.Icc 2 n, Set.InjOn (f k) (C' k)) ∧
      (∀ k ∈ Set.Icc 2 n, ∀ l ∈ Set.Icc 2 n, k < l → ∀ x y, E k x y → ¬ E l x y) ∧
      (∀ k ∈ Set.Icc 2 n, ∀ x y, H.Adj x y → ¬ E k x y) ∧ H.edgeFinset.card = 2 * K.card + 11 * J.card * m' ∧
      (∀ x, (F (fun s => pK s = x)) ^ 4 ≤ n) ∧
      (∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
        nr (∑ s : K × Fin 2, if ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ U s.1 then (α s.1)⁻¹ ^ X.card else 0)
          (p ^ X.card * (2 * K.card))) ∧
      (∀ (X : Finset (Fin n)) (Y : Finset ℕ), Y ⊆ J ∪ K → X.card ≤ 2 → Y.card ≤ 2 →
        nr (F fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k) (p ^ X.card * (∏ k ∈ Y, α k) * n)) ∧
      (∀ X : Finset (Fin n), X.card ≤ 2 →
        nr (∑ k : J, if ∀ x ∈ X, x ∈ U k.1 then (α k.1)⁻¹ ^ X.card else 0) (J.card)) ∧
      (∀ x (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
        nr (∑ k : J, if ∀ y ∈ Y, y ∈ U k.1 then (α k.1)⁻¹ ^ Y.card * (eJ k x : ℝ) else 0) (p * n / 11)) ∧
      (∀ x y, x ≠ y → (∑ k : J, (F fun t => s(u k t, v k t) = s(x, y) : ℝ)) ≤ ε * p ^ 2 * n) := by
  classical
  let G_big (k : Finset.Ioc (7 * n / 8) n) : SimpleGraph (Fin n) := (T k.1).map (f_big k)
  let G_lo (i : Fin r) : SimpleGraph (Fin n) := (F_lo i).map (f_lo i)
  let H : SimpleGraph (Fin n) := H₀ ⊓ (⨆ i : Fin r, G_lo i)ᶜ
  let U_lo (i : Fin r) : Finset (Fin n) := (univ : Finset (Fin n)) \ univ.image (f_lo i)
  let f (k : ℕ) (x : Fin k) : Fin n :=
    if hk1 : 2 ≤ k ∧ k ≤ 7 * n / 8 then
      if hx : x ∈ C k then f_lo ⟨k - 2, by omega⟩ (e_core ⟨k - 2, by omega⟩
        ⟨⟨x.1, by dsimp; omega⟩, mem_C_cast (show k = (⟨k - 2, by omega⟩ : Fin r).1 + 2 by dsimp; omega) C hx⟩)
      else ⟨0, by omega⟩
    else if hk2 : 7 * n / 8 < k ∧ k ≤ n then
      f_big ⟨k, Finset.mem_Ioc.mpr hk2⟩ x
    else ⟨0, by omega⟩
  have hf_lo_eq : ∀ (i : Fin r) (x : C (i.1 + 2)), f (i.1 + 2) x.1 = f_lo i (e_core i x) := by
    intro i x
    have hk1 : 2 ≤ i.1 + 2 ∧ i.1 + 2 ≤ 7 * n / 8 := ⟨by omega, by omega⟩
    have hx : x.1 ∈ C (i.1 + 2) := x.2
    simp only [f, dif_pos hk1, dif_pos hx]
    exact f_lo_cast e_core f_lo (Fin.ext (by dsimp; omega)) x _
  have hf_hi_eq : ∀ (k : Finset.Ioc (7 * n / 8) n) (x : Fin k.1), f k.1 x = f_big k x := by
    intro k x
    have hkm := Finset.mem_Ioc.mp k.2
    have hnot1 : ¬ (2 ≤ k.1 ∧ k.1 ≤ 7 * n / 8) := by omega
    simp only [f, dif_neg hnot1, dif_pos hkm]
  have hC_hi : ∀ k ∈ Finset.Ioc (7 * n / 8) n, C k = Set.univ := by
    intro k hk
    have hkm := Finset.mem_Ioc.mp hk
    apply hC_other k
    · intro hJ; have := Finset.mem_Icc.mp (hJsub hJ); omega
    · intro hK; have := Finset.mem_Icc.mp (hKsub hK); omega
  let E_fn (k : ℕ) (x y : Fin n) : Prop :=
    ∃ a d : Fin k, a ∈ C k ∧ d ∈ C k ∧ (T k).Adj a d ∧ f k a = x ∧ f k d = y
  have hE_lo : ∀ (i : Fin r) (x y : Fin n), E_fn (i.1 + 2) x y ↔ (G_lo i).Adj x y := by
    intro i x y
    constructor
    · rintro ⟨a, d, ha, hd, hadj, rfl, rfl⟩
      rw [hf_lo_eq i ⟨a, ha⟩, hf_lo_eq i ⟨d, hd⟩]
      dsimp only [G_lo]
      rw [hFlo_def i]
      exact (SimpleGraph.map_adj _ _ _ _).mpr ⟨e_core i ⟨a, ha⟩, e_core i ⟨d, hd⟩,
        (SimpleGraph.map_adj _ _ _ _).mpr ⟨⟨a, ha⟩, ⟨d, hd⟩, hadj, rfl, rfl⟩, rfl, rfl⟩
    · intro h
      dsimp only [G_lo] at h
      rw [hFlo_def i] at h
      obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      obtain ⟨a, d, hadj, hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
      subst hu; subst hv
      exact ⟨a.1, d.1, a.2, d.2, hadj, hf_lo_eq i a, hf_lo_eq i d⟩
  have hE_hi : ∀ (k : Finset.Ioc (7 * n / 8) n) (x y : Fin n),
      E_fn k.1 x y ↔ (G_big k).Adj x y := by
    intro k x y
    constructor
    · rintro ⟨a, d, _, _, hadj, rfl, rfl⟩
      rw [hf_hi_eq k a, hf_hi_eq k d]
      exact (SimpleGraph.map_adj _ _ _ _).mpr ⟨a, d, hadj, rfl, rfl⟩
    · intro h
      obtain ⟨a, d, hadj, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      have hCu := hC_hi k.1 k.2
      exact ⟨a, d, by rw [hCu]; trivial, by rw [hCu]; trivial, hadj, hf_hi_eq k a, hf_hi_eq k d⟩
  let U_tgt (k : ℕ) : Finset (Fin n) := univ.filter fun v => ∀ x : Fin k, x ∈ C k → f k x ≠ v
  have hU_eq : ∀ i : Fin r, U_tgt (i.1 + 2) = U_lo i := by
    intro i
    ext v
    simp only [U_tgt, U_lo, mem_filter, mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image, not_exists]
    constructor
    · intro hv y heq
      exact hv ((e_core i).symm y).1 ((e_core i).symm y).2
        (by rw [hf_lo_eq i, Equiv.apply_symm_apply]; exact heq)
    · intro hv x hx heq
      exact hv (e_core i ⟨x, hx⟩) (by rw [← hf_lo_eq i ⟨x, hx⟩]; exact heq)
  have hα_ge : ∀ i ∈ Jsub ∪ Ksub, (1 : ℝ) / 4 ≤ ((U_lo i).card : ℝ) / (n : ℝ) := by
    intro i hi
    have hsz34 : sz i ≤ 3 * n / 4 := hsz_JK i hi
    have himg : (univ.image (f_lo i)).card = sz i := by
      rw [Finset.card_image_of_injective _ (f_lo i).injective, Finset.card_univ, Fintype.card_fin]
    have hUcard : (U_lo i).card = n - sz i := by
      dsimp only [U_lo]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg]
    rw [hUcard, div_le_div_iff₀ (by norm_num) hn_pos]
    exact_mod_cast (show 1 * n ≤ (n - sz i) * 4 by omega)
  have hH_edges : H.edgeFinset.card = 2 * K.card + 11 * J.card * m := by
    have hpw : (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i => (G_lo i).edgeSet) :=
      fun a _ b _ hab => hG_disj a b hab
    have h1 : H.edgeFinset.card + (⨆ i : Fin r, G_lo i).edgeFinset.card = H₀.edgeFinset.card := by
      convert inf_compl_edgeFinset_card H₀ (⨆ i : Fin r, G_lo i) (iSup_le hG_le)
    have h2 : (⨆ i : Fin r, G_lo i).edgeFinset.card = ∑ i : Fin r, (G_lo i).edgeFinset.card := by
      convert iSup_edgeFinset_card G_lo hpw
    have h3 : (∑ i : Fin r, (G_lo i).edgeFinset.card) = ∑ i : Fin r, (F_lo i).edgeFinset.card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      convert map_emb_edgeFinset_card (F_lo i) (f_lo i)
    omega
  let eK : K ≃ Ksub :=
    { toFun := fun k => ⟨⟨k.1 - 2, by have := Finset.mem_Icc.mp (hKsub k.2); omega⟩,
        by rw [hKsub_def]; exact mem_filter.mpr ⟨mem_univ _, by
          have := Finset.mem_Icc.mp (hKsub k.2)
          simp [show k.1 - 2 + 2 = k.1 by omega, k.2]⟩⟩
      invFun := fun i => ⟨i.1.1 + 2, hKsub_mem i⟩
      left_inv := fun k => by have := Finset.mem_Icc.mp (hKsub k.2); exact Subtype.ext (by dsimp; omega)
      right_inv := fun i => Subtype.ext (Fin.ext (by dsimp; omega)) }
  let eJ : J ≃ Jsub :=
    { toFun := fun k => ⟨⟨k.1 - 2, by have := Finset.mem_Icc.mp (hJsub k.2); omega⟩,
        by rw [hJsub_def]; exact mem_filter.mpr ⟨mem_univ _, by
          have := Finset.mem_Icc.mp (hJsub k.2)
          simp [show k.1 - 2 + 2 = k.1 by omega, k.2]⟩⟩
      invFun := fun i => ⟨i.1.1 + 2, hJsub_mem i⟩
      left_inv := fun k => by have := Finset.mem_Icc.mp (hJsub k.2); exact Subtype.ext (by dsimp; omega)
      right_inv := fun i => Subtype.ext (Fin.ext (by dsimp; omega)) }
  have hpK_eq : ∀ (k : K) (t : Fin 2), f k.1 (P k t) = f_lo (eK k).1 (parK (eK k) t) := by
    intro k t
    have h : f (eK.symm (eK k)).1 (P (eK.symm (eK k)) t) = f_lo (eK k).1 (parK (eK k) t) := by
      rw [hparK_def]
      exact hf_lo_eq (eK k).1 ⟨P (eK.symm (eK k)) t, hK_P_mem _ (hKsub_mem (eK k)) t⟩
    rwa [eK.symm_apply_apply k] at h
  have huJ_eq : ∀ (k : J) (t : Fin m),
      f k.1 (bp k (⟨t.1, by omega⟩, 0)) = f_lo (eJ k).1 (endJ (eJ k) t 0) := by
    intro k t
    have h : f (eJ.symm (eJ k)).1 (bp (eJ.symm (eJ k)) (⟨t.1, by omega⟩, 0)) =
        f_lo (eJ k).1 (endJ (eJ k) t 0) := by
      rw [hendJ0_def]
      exact hf_lo_eq (eJ k).1 ⟨bp (eJ.symm (eJ k)) (⟨t.1, by omega⟩, 0), hJ_end0_mem (eJ.symm (eJ k)) t⟩
    rwa [eJ.symm_apply_apply k] at h
  have hvJ_eq : ∀ (k : J) (t : Fin m),
      f k.1 (bp k (⟨t.1, by omega⟩, 11)) = f_lo (eJ k).1 (endJ (eJ k) t 1) := by
    intro k t
    have h : f (eJ.symm (eJ k)).1 (bp (eJ.symm (eJ k)) (⟨t.1, by omega⟩, 11)) =
        f_lo (eJ k).1 (endJ (eJ k) t 1) := by
      rw [hendJ1_def]
      exact hf_lo_eq (eJ k).1 ⟨bp (eJ.symm (eJ k)) (⟨t.1, by omega⟩, 11), hJ_end11_mem (eJ.symm (eJ k)) t⟩
    rwa [eJ.symm_apply_apply k] at h
  have hU_eK : ∀ k : K, U_tgt k.1 = U_lo (eK k).1 := fun k =>
    (U_target_eq_of_eq (by have := Finset.mem_Icc.mp (hKsub k.2); dsimp [eK]; omega) C f).trans
      (hU_eq (eK k).1)
  have hU_eJ : ∀ k : J, U_tgt k.1 = U_lo (eJ k).1 := fun k =>
    (U_target_eq_of_eq (by have := Finset.mem_Icc.mp (hJsub k.2); dsimp [eJ]; omega) C f).trans
      (hU_eq (eJ k).1)
  refine ⟨m, hm_le, f, H, ?_, ?_, ?_, by convert hH_edges, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hkS x hx y hy hxy
    dsimp only at hx hy
    rw [← hC_def k] at hx hy
    by_cases hkle : k ≤ 7 * n / 8
    · obtain ⟨i, hi⟩ : ∃ i : Fin r, i.1 + 2 = k :=
        ⟨⟨k - 2, by have := hkS.1; omega⟩, by dsimp; have := hkS.1; omega⟩
      subst hi
      rw [hf_lo_eq i ⟨x, hx⟩, hf_lo_eq i ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val ((e_core i).injective ((f_lo i).injective hxy))
    · have hk_hi : k ∈ Finset.Ioc (7 * n / 8) n := Finset.mem_Ioc.mpr ⟨by omega, hkS.2⟩
      rw [hf_hi_eq ⟨k, hk_hi⟩ x, hf_hi_eq ⟨k, hk_hi⟩ y] at hxy
      exact (f_big ⟨k, hk_hi⟩).injective hxy
  · intro k hkS l hlS hkl x y hEk hEl
    dsimp only at hEk hEl
    have hEk' : E_fn k x y := by simpa only [← hC_def k] using hEk
    have hEl' : E_fn l x y := by simpa only [← hC_def l] using hEl
    by_cases hlle : l ≤ 7 * n / 8
    · let ik : Fin r := ⟨k - 2, by have := hkS.1; omega⟩
      let il : Fin r := ⟨l - 2, by have := hlS.1; omega⟩
      have hik : ik.1 + 2 = k := by dsimp [ik]; have := hkS.1; omega
      have hil : il.1 + 2 = l := by dsimp [il]; have := hlS.1; omega
      have hne : ik ≠ il := fun h => by have := congrArg Fin.val h; omega
      have h1 : s(x, y) ∈ (G_lo ik).edgeSet := (hE_lo ik x y).mp (by rwa [hik])
      have h2 : s(x, y) ∈ (G_lo il).edgeSet := (hE_lo il x y).mp (by rwa [hil])
      exact Set.disjoint_left.mp (hG_disj ik il hne) h1 h2
    · by_cases hkle : k ≤ 7 * n / 8
      · let ik : Fin r := ⟨k - 2, by have := hkS.1; omega⟩
        have hik : ik.1 + 2 = k := by dsimp [ik]; have := hkS.1; omega
        have hl_hi : l ∈ Finset.Ioc (7 * n / 8) n := Finset.mem_Ioc.mpr ⟨by omega, hlS.2⟩
        have hH0 : H₀.Adj x y := hG_le ik ((hE_lo ik x y).mp (by rwa [hik]))
        rw [hH0_eq] at hH0
        exact hH0.2 (SimpleGraph.iSup_adj.mpr ⟨⟨l, hl_hi⟩, (hE_hi ⟨l, hl_hi⟩ x y).mp hEl'⟩)
      · have hk_hi : k ∈ Finset.Ioc (7 * n / 8) n := Finset.mem_Ioc.mpr ⟨by omega, hkS.2⟩
        have hl_hi : l ∈ Finset.Ioc (7 * n / 8) n := Finset.mem_Ioc.mpr ⟨by omega, hlS.2⟩
        have h1 : s(x, y) ∈ (G_big ⟨k, hk_hi⟩).edgeSet := (hE_hi ⟨k, hk_hi⟩ x y).mp hEk'
        have h2 : s(x, y) ∈ (G_big ⟨l, hl_hi⟩).edgeSet := (hE_hi ⟨l, hl_hi⟩ x y).mp hEl'
        exact Set.disjoint_left.mp (hbig_disj ⟨k, hk_hi⟩ ⟨l, hl_hi⟩ hkl) h1 h2
  · intro k hkS x y hHxy hEk
    dsimp only at hEk
    have hEk' : E_fn k x y := by simpa only [← hC_def k] using hEk
    by_cases hkle : k ≤ 7 * n / 8
    · let ik : Fin r := ⟨k - 2, by have := hkS.1; omega⟩
      have hik : ik.1 + 2 = k := by dsimp [ik]; have := hkS.1; omega
      exact hHxy.2.2 (SimpleGraph.iSup_adj.mpr ⟨ik, (hE_lo ik x y).mp (by rwa [hik])⟩)
    · have hk_hi : k ∈ Finset.Ioc (7 * n / 8) n := Finset.mem_Ioc.mpr ⟨by omega, hkS.2⟩
      have hH0 := hHxy.1
      rw [hH0_eq] at hH0
      exact hH0.2 (SimpleGraph.iSup_adj.mpr ⟨⟨k, hk_hi⟩, (hE_hi ⟨k, hk_hi⟩ x y).mp hEk'⟩)
  · intro x
    dsimp only
    have hcard : (univ.filter fun s : K × Fin 2 => f s.1 (P s.1 s.2) = x).card =
        (univ.filter fun s : Ksub × Fin 2 => f_lo s.1.1 (parK s.1 s.2) = x).card := by
      refine Finset.card_bij (fun s _ => (eK s.1, s.2)) ?_ ?_ ?_
      · intro s hs; rw [mem_filter] at hs ⊢; exact ⟨mem_univ _, (hpK_eq s.1 s.2).symm.trans hs.2⟩
      · intro s1 _ s2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (eK.injective h.1) h.2
      · intro s hs; rw [mem_filter] at hs
        refine ⟨(eK.symm s.1, s.2), mem_filter.mpr ⟨mem_univ _, ?_⟩,
          Prod.ext (eK.apply_symm_apply s.1) rfl⟩
        rw [hpK_eq, eK.apply_symm_apply]; exact hs.2
    have hcard' : (univ.filter fun s : K × Fin 2 => f s.1 (P s.1 s.2) = x).card ^ 4 ≤ n := by
      rw [hcard]; exact hpK_mult x
    convert hcard'
  · have h := transfer_K_sum eK hKsub_card H U_tgt U_lo
      (fun s => f s.1 (P s.1 s.2)) (fun s => f_lo s.1.1 (parK s.1 s.2))
      hpK_eq hU_eK hn_pos hp0 hp1 hε hδ_p2 hKcard
      (fun X hX1 hX2 => by convert hpK_qr X hX1 hX2)
    intro X hX1 hX2
    dsimp only
    have hX := h X hX1 hX2
    dsimp only [U_tgt] at hX
    simp only [← hC_def]
    convert hX
  · have h := transfer_HY hr hn4000 hJsub hKsub hJsub_def hKsub_def H U_tgt U_lo hU_eq hα_ge
      hn_pos hp0 hp1 hε hδ_p2_16
      (fun X Y hY hX2 hY2 => by convert hHY_qr X Y hY hX2 hY2)
    intro X Y hYsub hX2 hY2
    dsimp only
    have hXY := h X Y hYsub hX2 hY2
    dsimp only [U_tgt] at hXY
    simp only [← hC_def]
    convert hXY
  · have h := transfer_J_U eJ hJsub_card U_tgt U_lo hU_eJ hn_pos hε hδ_2000 hJcard_ge hJ_U
    intro X hX2
    simpa only [U_tgt, ← hC_def] using h X hX2
  · have h := transfer_J_eJ eJ hJsub_card U_tgt U_lo
      (fun k t => f k.1 (bp k (⟨t.1, by omega⟩, 0))) (fun k t => f k.1 (bp k (⟨t.1, by omega⟩, 11)))
      (fun i t => f_lo i.1 (endJ i t 0)) (fun i t => f_lo i.1 (endJ i t 1))
      hU_eJ huJ_eq hvJ_eq hn_pos hδ_p22 h22_le_εpn heJ_cal hJ_eJ
    intro x Y hY1 hxY
    simpa only [U_tgt, ← hC_def] using h x Y hY1 hxY
  · intro x y hxy
    dsimp only
    have hsum_eq :
        (∑ k : J, ((univ.filter fun t : Fin m =>
          s(f k.1 (bp k (⟨t.1, by omega⟩, 0)), f k.1 (bp k (⟨t.1, by omega⟩, 11))) = s(x, y)).card : ℝ)) =
        ∑ i : Jsub, ((univ.filter fun t : Fin m =>
          s(f_lo i.1 (endJ i t 0), f_lo i.1 (endJ i t 1)) = s(x, y)).card : ℝ) := by
      refine Finset.sum_equiv eJ (fun _ => by simp) ?_
      intro k _; simp only [huJ_eq k, hvJ_eq k]
    refine le_trans (le_of_eq (by convert hsum_eq))
      ((hJ_pair x y hxy).trans (mul_le_mul_of_nonneg_right hδ_p2 (le_of_lt hn_pos)))

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1.H1 := by
  classical
  intro hNear hSmall
  unfold H1 at hNear
  unfold H2 at hSmall
  intro q hq
  let p : ℝ := min (q / 2) ((1 : ℝ) / 1000000)
  have hp0 : 0 < p := lt_min (by positivity) (by norm_num)
  have hpq : p < q := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hp_tiny : p ≤ (1 : ℝ) / 1000000 := min_le_right _ _
  have hp14 : p < (1 : ℝ) / 4 := by linarith
  have hp1 : p ≤ 1 := by linarith
  refine ⟨p, ⟨hp0, hpq⟩, ?_⟩
  intro ε hε
  let δ : ℝ := min (ε * p ^ 2 / 16) (ε / 2000)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_p2_16 : δ ≤ ε * p ^ 2 / 16 := min_le_left _ _
  have hδ_2000 : δ ≤ ε / 2000 := min_le_right _ _
  have hδ_p2 : δ ≤ ε * p ^ 2 := by
    have : 0 ≤ ε * p ^ 2 := by positivity
    linarith
  have hδ_p22 : δ ≤ ε * p / 22 := by
    have h1 : ε * p ^ 2 / 16 ≤ ε * p / 22 := by
      have : p ≤ 16 / 22 := by linarith
      nlinarith
    linarith
  obtain ⟨η, hη, c₂, hc₂, hSmallN⟩ := hSmall p hp0 hp14 δ hδ0
  obtain ⟨c₁, hc₁, hNearN⟩ := hNear η hη
  let c : ℝ := min c₁ c₂
  have hc0 : 0 < c := lt_min hc₁ hc₂
  refine ⟨c, hc0, ?_⟩
  let N₀ : ℕ := max 4000 (max (Nat.ceil (11 / η) + 1) (Nat.ceil (22 / (ε * p)) + 1))
  filter_upwards [hNearN, hSmallN, eventually_ge_atTop N₀] with n hNearn hSmalln hn
  have hn4000 : 4000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have h11_le_ηn : (11 : ℝ) ≤ η * (n : ℝ) := by
    have h1 : (Nat.ceil (11 / η) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (11 / η) ≤ n by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
        omega)
    have h2 : 11 / η ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    have h3 : (11 : ℝ) ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp h2
    linarith
  have h22_le_εpn : (22 : ℝ) ≤ ε * p * (n : ℝ) := by
    have h1 : (Nat.ceil (22 / (ε * p)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (22 / (ε * p)) ≤ n by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
        omega)
    have h2 : 22 / (ε * p) ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    have h3 : (22 : ℝ) ≤ (n : ℝ) * (ε * p) := (div_le_iff₀ (by positivity : (0 : ℝ) < ε * p)).mp h2
    linarith
  dsimp only
  intro T J K bp L P hT hJsub hJcard hbp hKsub hJKdisj hKcard hLP
  have hT_c1 : ∀ k ∈ Finset.Ioc (7 * n / 8) n,
      (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c₁ * n / Real.log n := by
    intro k hk
    have hkm := Finset.mem_Ioc.mp hk
    have hkS : k ∈ Set.Icc 2 n := ⟨by omega, hkm.2⟩
    refine ⟨(hT k hkS).1, (hT k hkS).2.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hn_pos)) hlog_nonneg
  obtain ⟨f_big, hbig_disj, hH0_deg, hH0_cod⟩ := hNearn T hT_c1
  let G_big (k : Finset.Ioc (7 * n / 8) n) : SimpleGraph (Fin n) := (T k.1).map (f_big k)
  let H₀ : SimpleGraph (Fin n) := (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k)ᶜ
  have hH0_edges : H₀.edgeFinset.card = ∑ i : Fin (7 * n / 8 - 1), (i.1 + 1) := by
    convert h0_edge_count (by omega) T f_big (fun k hk => (hT_c1 k hk).1) hbig_disj H₀ rfl
  have hK_le_n : K.card ≤ n := by
    have h1 : K.card ≤ (Finset.Icc 3 (3 * n / 4)).card := Finset.card_le_card hKsub
    rw [Nat.card_Icc] at h1
    omega
  have hJcard_ge : (n : ℝ) / 2000 ≤ (J.card : ℝ) := by
    rw [hJcard]
    have hnat : n ≤ 2000 * (n / 1000) := by omega
    have hreal : (n : ℝ) ≤ 2000 * ((n / 1000 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  let m : ℕ := Nat.floor (p * (n : ℝ) ^ 2 / (22 * (J.card : ℝ)))
  obtain ⟨hm_le, hrem_cal, heJ_cal⟩ :=
    floor_m_calibration hp0 hp_tiny hη hn4000 hJcard hK_le_n h11_le_ηn
  let b (k : J) (t : Fin m) (j : Fin 12) : Fin k.1 := bp k (⟨t.1, by omega⟩, j)
  let C (k : ℕ) : Set (Fin k) :=
    {x : Fin k | (∀ h : k ∈ J, ∀ (t : Fin m) (j : Fin 10), x ≠ b ⟨k, h⟩ t ⟨j.1 + 1, by omega⟩) ∧
      ∀ h : k ∈ K, ∀ r : Fin 2, x ≠ L ⟨k, h⟩ r}
  have hC_J : ∀ (k : ℕ) (hk : k ∈ J),
      C k = {x : Fin k | ∀ (t : Fin m) (j : Fin 10), x ≠ b ⟨k, hk⟩ t ⟨j.1 + 1, by omega⟩} := by
    intro k hk
    have hnotK : k ∉ K := Finset.disjoint_left.mp hJKdisj hk
    ext x
    simp only [C, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1 hk, fun h => ⟨fun _ => h, fun hK => False.elim (hnotK hK)⟩⟩
  have hC_K : ∀ (k : ℕ) (hk : k ∈ K),
      C k = {x : Fin k | ∀ r : Fin 2, x ≠ L ⟨k, hk⟩ r} := by
    intro k hk
    have hnotJ : k ∉ J := Finset.disjoint_right.mp hJKdisj hk
    ext x
    simp only [C, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2 hk, fun h => ⟨fun hJ => False.elim (hnotJ hJ), fun _ => h⟩⟩
  have hC_other : ∀ k : ℕ, k ∉ J → k ∉ K → C k = Set.univ := by
    intro k hnotJ hnotK
    ext x
    simp only [C, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun hJ => False.elim (hnotJ hJ), fun hK => False.elim (hnotK hK)⟩
  have hbp_m : ∀ k : J, Injective (fun p : Fin m × Fin 12 => b k p.1 p.2) ∧
      (∀ t (j : Fin 11), (T k.1).Adj (b k t j.castSucc) (b k t j.succ)) ∧
      (∀ t j, (T k.1).degree (b k t j) = 2) := by
    intro k
    refine ⟨?_, fun t j => (hbp k).2.1 ⟨t.1, by omega⟩ j, fun t j => (hbp k).2.2 ⟨t.1, by omega⟩ j⟩
    intro p1 p2 hp
    have h := (hbp k).1 hp
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hJ_core : ∀ (k : ℕ) (hk : k ∈ J),
      Fintype.card (C k) + 10 * m = k ∧
      ((T k).induce (C k)).edgeFinset.card + 11 * m = (T k).edgeFinset.card := by
    intro k hk
    rcases bare_path_core_card_edges (T k) (fun p : Fin m × Fin 12 => b ⟨k, hk⟩ p.1 p.2)
      (hbp_m ⟨k, hk⟩).1 (hbp_m ⟨k, hk⟩).2.1 (hbp_m ⟨k, hk⟩).2.2 with ⟨h1c, h1e⟩
    rcases card_induce_of_set_eq (T k) (hC_J k hk) with ⟨h2c, h2e⟩
    refine ⟨?_, ?_⟩
    · rw [h2c]; convert h1c
    · rw [h2e]; convert h1e
  have hK_core : ∀ (k : ℕ) (hk : k ∈ K),
      Fintype.card (C k) + 2 = k ∧
      ((T k).induce (C k)).edgeFinset.card + 2 = (T k).edgeFinset.card ∧
      (∀ r : Fin 2, P ⟨k, hk⟩ r ∈ C k) := by
    intro k hk
    rcases leaf_pair_core_card_edges (T k) (L ⟨k, hk⟩) (P ⟨k, hk⟩)
      (hLP ⟨k, hk⟩).1 (hLP ⟨k, hk⟩).2.1 (hLP ⟨k, hk⟩).2.2 with ⟨h1c, h1e, h1p⟩
    rcases card_induce_of_set_eq (T k) (hC_K k hk) with ⟨h2c, h2e⟩
    refine ⟨?_, ?_, fun r => ?_⟩
    · rw [h2c]; convert h1c
    · rw [h2e]; convert h1e
    · rw [hC_K k hk]; exact h1p r
  have hJ_end0_mem : ∀ (k : J) (t : Fin m), b k t 0 ∈ C k.1 := by
    intro k t
    rw [hC_J k.1 k.2]
    intro t' j heq
    have h := (hbp_m k).1 (a₁ := (t, 0)) (a₂ := (t', ⟨j.1 + 1, by omega⟩)) heq
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    omega
  have hJ_end11_mem : ∀ (k : J) (t : Fin m), b k t 11 ∈ C k.1 := by
    intro k t
    rw [hC_J k.1 k.2]
    intro t' j heq
    have h := (hbp_m k).1 (a₁ := (t, 11)) (a₂ := (t', ⟨j.1 + 1, by omega⟩)) heq
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    omega
  let r : ℕ := 7 * n / 8 - 1
  have hr_le : r ≤ n := by dsimp [r]; omega
  let sz (i : Fin r) : ℕ := Fintype.card (C (i.1 + 2))
  let e_core (i : Fin r) : C (i.1 + 2) ≃ Fin (sz i) := Fintype.equivFin (C (i.1 + 2))
  let F_lo (i : Fin r) : SimpleGraph (Fin (sz i)) :=
    ((T (i.1 + 2)).induce (C (i.1 + 2))).map (e_core i).toEmbedding
  let Jsub : Finset (Fin r) := univ.filter fun i => i.1 + 2 ∈ J
  let Ksub : Finset (Fin r) := univ.filter fun i => i.1 + 2 ∈ K
  have hJsub_disj : Disjoint Jsub Ksub := by
    rw [Finset.disjoint_left]
    intro i hiJ hiK
    exact Finset.disjoint_left.mp hJKdisj (mem_filter.mp hiJ).2 (mem_filter.mp hiK).2
  have hJsub_card : Jsub.card = J.card := by
    refine Finset.card_bij (fun i _ => i.1 + 2) ?_ ?_ ?_
    · intro i hi; exact (mem_filter.mp hi).2
    · intro a _ b _ hab; exact Fin.ext (by omega)
    · intro k hk
      have hkm := Finset.mem_Icc.mp (hJsub hk)
      exact ⟨⟨k - 2, by dsimp [r]; omega⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa [show k - 2 + 2 = k by omega] using hk⟩, by dsimp; omega⟩
  have hKsub_card : Ksub.card = K.card := by
    refine Finset.card_bij (fun i _ => i.1 + 2) ?_ ?_ ?_
    · intro i hi; exact (mem_filter.mp hi).2
    · intro a _ b _ hab; exact Fin.ext (by omega)
    · intro k hk
      have hkm := Finset.mem_Icc.mp (hKsub hk)
      exact ⟨⟨k - 2, by dsimp [r]; omega⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa [show k - 2 + 2 = k by omega] using hk⟩, by dsimp; omega⟩
  have hsz_bounds : ∀ i : Fin r, 1 ≤ sz i ∧ sz i ≤ 7 * n / 8 := by
    intro i
    dsimp only [sz]
    by_cases hJ : i.1 + 2 ∈ J
    · have h1 := (hJ_core (i.1 + 2) hJ).1
      have hkm := Finset.mem_Icc.mp (hJsub hJ)
      omega
    · by_cases hK : i.1 + 2 ∈ K
      · have h1 := (hK_core (i.1 + 2) hK).1
        have hkm := Finset.mem_Icc.mp (hKsub hK)
        omega
      · have h1 : Fintype.card (C (i.1 + 2)) = i.1 + 2 :=
          card_set_eq_of_eq_univ (hC_other (i.1 + 2) hJ hK)
        have hi := i.2
        dsimp [r] at hi
        omega
  have hsz_JK : ∀ i ∈ Jsub ∪ Ksub, sz i ≤ 3 * n / 4 := by
    intro i hi
    dsimp only [sz]
    rcases mem_union.mp hi with hiJ | hiK
    · have hJ : i.1 + 2 ∈ J := (mem_filter.mp hiJ).2
      have h1 := (hJ_core (i.1 + 2) hJ).1
      have hkm := Finset.mem_Icc.mp (hJsub hJ)
      omega
    · have hK : i.1 + 2 ∈ K := (mem_filter.mp hiK).2
      have h1 := (hK_core (i.1 + 2) hK).1
      have hkm := Finset.mem_Icc.mp (hKsub hK)
      omega
  have hF_props : ∀ i : Fin r,
      (F_lo i).IsAcyclic ∧ ((F_lo i).maxDegree : ℝ) ≤ c₂ * n / Real.log n := by
    intro i
    have hkS : i.1 + 2 ∈ Set.Icc 2 n := ⟨by omega, by have := i.2; dsimp [r] at this; omega⟩
    refine ⟨isAcyclic_induce_map (T (i.1 + 2)) (hT _ hkS).1 (C (i.1 + 2)) (e_core i), ?_⟩
    have hdeg_nat : (F_lo i).maxDegree ≤ (T (i.1 + 2)).maxDegree := by
      convert maxDegree_induce_map_le (T (i.1 + 2)) (C (i.1 + 2)) (e_core i)
    have hdeg1 : ((F_lo i).maxDegree : ℝ) ≤ ((T (i.1 + 2)).maxDegree : ℝ) :=
      Nat.cast_le.mpr hdeg_nat
    have hdeg2 : ((T (i.1 + 2)).maxDegree : ℝ) ≤ c₂ * n / Real.log n :=
      (hT _ hkS).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hn_pos)) hlog_nonneg)
    exact hdeg1.trans hdeg2
  let parK (i : Ksub) (t : Fin 2) : Fin (sz i.1) :=
    e_core i.1 ⟨P ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t,
      (hK_core _ (mem_filter.mp i.2).2).2.2 t⟩
  let endJ (i : Jsub) (t : Fin m) (t2 : Fin 2) : Fin (sz i.1) :=
    if t2 = 0 then e_core i.1 ⟨b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t 0,
      hJ_end0_mem ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t⟩
    else e_core i.1 ⟨b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t 11,
      hJ_end11_mem ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t⟩
  have hendJ_inj : ∀ i : Jsub,
      Function.Injective (fun q : Fin m × Fin 2 => endJ i q.1 q.2) := by
    intro i ⟨t1, r1⟩ ⟨t2, r2⟩ hq
    fin_cases r1 <;> fin_cases r2
    · have h1 : b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t1 0 =
          b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t2 0 := by simpa [endJ] using hq
      have h := (hbp_m ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩).1 (a₁ := (t1, 0)) (a₂ := (t2, 0)) h1
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 rfl
    · have h1 : b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t1 0 =
          b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t2 11 := by simpa [endJ] using hq
      have h := (hbp_m ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩).1 (a₁ := (t1, 0)) (a₂ := (t2, 11)) h1
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      omega
    · have h1 : b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t1 11 =
          b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t2 0 := by simpa [endJ] using hq
      have h := (hbp_m ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩).1 (a₁ := (t1, 11)) (a₂ := (t2, 0)) h1
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      omega
    · have h1 : b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t1 11 =
          b ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩ t2 11 := by simpa [endJ] using hq
      have h := (hbp_m ⟨i.1.1 + 2, (mem_filter.mp i.2).2⟩).1 (a₁ := (t1, 11)) (a₂ := (t2, 11)) h1
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 rfl
  have hF_edge_eq : ∀ i : Fin r,
      (F_lo i).edgeFinset.card +
        (if i ∈ Jsub then 11 * m else if i ∈ Ksub then 2 else 0) = i.1 + 1 := by
    intro i
    have hkS : i.1 + 2 ∈ Set.Icc 2 n := ⟨by omega, by have := i.2; dsimp [r] at this; omega⟩
    have hTedge : (T (i.1 + 2)).edgeFinset.card = i.1 + 1 := by
      have ht := (hT _ hkS).1.card_edgeFinset
      rw [Fintype.card_fin] at ht
      omega
    have hmap : (F_lo i).edgeFinset.card = ((T (i.1 + 2)).induce (C (i.1 + 2))).edgeFinset.card := by
      convert map_emb_edgeFinset_card ((T (i.1 + 2)).induce (C (i.1 + 2))) (e_core i).toEmbedding
    rw [hmap]
    by_cases hiJ : i ∈ Jsub
    · have hJ : i.1 + 2 ∈ J := (mem_filter.mp hiJ).2
      rw [if_pos hiJ]
      have h1 := (hJ_core (i.1 + 2) hJ).2
      omega
    · rw [if_neg hiJ]
      by_cases hiK : i ∈ Ksub
      · have hK : i.1 + 2 ∈ K := (mem_filter.mp hiK).2
        rw [if_pos hiK]
        have h1 := (hK_core (i.1 + 2) hK).2.1
        omega
      · rw [if_neg hiK, add_zero]
        have hnotJ : i.1 + 2 ∉ J := fun h => hiJ (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hnotK : i.1 + 2 ∉ K := fun h => hiK (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hCuniv := hC_other (i.1 + 2) hnotJ hnotK
        have h1 : ((T (i.1 + 2)).induce (C (i.1 + 2))).edgeFinset.card + (∅ : Finset (Sym2 (Fin (i.1 + 2)))).card =
            (T (i.1 + 2)).edgeFinset.card := by
          convert induce_edgeFinset_card_add_removed (T (i.1 + 2)) (C (i.1 + 2)) ∅ (by
            intro e
            simp only [Finset.notMem_empty, false_iff, not_and, not_exists]
            intro _ v _ hnc
            exact hnc (by rw [hCuniv]; trivial))
        simp only [Finset.card_empty, add_zero] at h1
        omega
  have hsum_edges : (∑ i : Fin r, (F_lo i).edgeFinset.card) + (2 * K.card + 11 * J.card * m) =
      H₀.edgeFinset.card := by
    have h1 := Finset.sum_congr (s₁ := (univ : Finset (Fin r))) rfl fun i _ => hF_edge_eq i
    rw [Finset.sum_add_distrib] at h1
    have hrem_sum : (∑ i : Fin r, if i ∈ Jsub then 11 * m else if i ∈ Ksub then 2 else 0) =
        2 * K.card + 11 * J.card * m := by
      have hsplit : ∀ i : Fin r,
          (if i ∈ Jsub then 11 * m else if i ∈ Ksub then 2 else 0) =
          (if i ∈ Jsub then 11 * m else 0) + (if i ∈ Ksub then 2 else 0) := by
        intro i
        by_cases hiJ : i ∈ Jsub
        · have hnotK : i ∉ Ksub := Finset.disjoint_left.mp hJsub_disj hiJ
          simp [hiJ, hnotK]
        · simp [hiJ]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, hJsub_card, hKsub_card]
      ring
    rw [hrem_sum] at h1
    rw [hH0_edges]
    exact h1
  have hsum_le : (∑ i : Fin r, (F_lo i).edgeFinset.card) ≤ H₀.edgeFinset.card := by omega
  have hrem_nat : H₀.edgeFinset.card - ∑ i : Fin r, (F_lo i).edgeFinset.card =
      2 * K.card + 11 * J.card * m := by omega
  have hrem_approx :
      |((H₀.edgeFinset.card - ∑ i : Fin r, (F_lo i).edgeFinset.card : ℕ) : ℝ) -
        p * (n : ℝ) ^ 2 / 2| ≤ η * (n : ℝ) ^ 2 := by
    rw [hrem_nat]; exact hrem_cal
  obtain ⟨f_lo, hG_le, hG_disj, hpK_mult, hpK_qr, hHY_qr, hJ_U, hJ_eJ, hJ_pair⟩ :=
    hSmalln H₀ r sz F_lo Jsub Ksub parK m endJ
      (fun u => by convert hH0_deg u)
      (fun u v huv => by convert hH0_cod u v huv)
      hr_le hsz_bounds
      (fun i => ⟨(hF_props i).1, by convert (hF_props i).2⟩)
      hJsub_disj hsz_JK hm_le hendJ_inj
      (by convert hsum_le)
      (by convert hrem_approx)
  exact pack_from_H2 T J K bp L P rfl hn4000 hn_pos hp0 hp1 hε hδ_p2_16 hδ_2000 hδ_p2 hδ_p22
    h22_le_εpn hJsub hJcard_ge hKsub hKcard hm_le heJ_cal f_big hbig_disj H₀ rfl C
    (fun _ => rfl) hC_other (fun k hk => (hK_core k hk).2.2) hJ_end0_mem hJ_end11_mem
    sz e_core F_lo (fun _ => rfl) Jsub Ksub rfl rfl
    (fun i => (mem_filter.mp i.2).2) (fun i => (mem_filter.mp i.2).2)
    hJsub_card hKsub_card hsz_JK (by convert hsum_edges)
    parK (fun _ _ => rfl) endJ (fun i t => by simp [endJ, b]) (fun i t => by simp [endJ, b])
    f_lo hG_le hG_disj
    (fun x => by dsimp only at hpK_mult; convert hpK_mult x)
    (fun X hX1 hX2 => by dsimp only at hpK_qr; convert hpK_qr X hX1 hX2)
    (fun X Y hY hX2 hY2 => by dsimp only at hHY_qr; convert hHY_qr X Y hY hX2 hY2)
    (fun X hX2 => by dsimp only at hJ_U; convert hJ_U X hX2)
    (fun x Y hY1 hxY => by dsimp only at hJ_eJ; convert hJ_eJ x Y hY1 hxY)
    (fun x y hxy => by dsimp only at hJ_pair; convert hJ_pair x y hxy)

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1_H1_R1

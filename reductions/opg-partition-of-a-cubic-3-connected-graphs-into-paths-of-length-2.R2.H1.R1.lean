import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2

/-!
Structural reduction of `opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1`
(the unbalanced 2-factor branch of Kelmans's / Akiyama-Kano's P₃-partition conjecture for
3-connected cubic graphs on `3k` vertices).

We establish three structural eliminations before splitting on triangle existence:
1. Parity (`2 ∣ k`): by the Handshaking Lemma, `3 * (3 * k) = 2 * |E(G)|`, so `k` is even.
2. Base-case elimination (`4 ≤ k`, i.e., `|V| ≥ 12`): `3 < |V|` excludes `k = 0, 1`, and we prove
   that every 6-vertex cubic graph (`k = 2`) is `balanced` (either two disjoint triangles or `K_{3,3}`
   with a Hamiltonian 6-cycle), contradicting `¬ balanced G`.
3. Triple-cycle surgery (`HasTripledCycleFactor G`): generalizing `R2`'s 2-cycle pairing to allow
   1-, 2-, and 3-cycle blocks of total order divisible by 3 (in particular `(1, 1, 1)` and `(2, 2, 2)`
   mod 3 triples joined by two edges incident to adjacent vertices on the middle cycle), every such
   graph admits a spanning family of traceable blocks of order `≡ 0 (mod 3)`, hence a P₃-partition
   and the required Hall center set.

The remaining unbalanced, non-tripled graphs with `4 ≤ k` and `2 ∣ k` split into:
- `H1`: triangle-free (`G.CliqueFree 3`),
- `H2`: triangle-containing (`∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a`).
-/

namespace OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2_H1_R1

open OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2

private def slots : Fin 3 ≃ Unit ⊕ Fin 2 where
  toFun i := if i = 1 then Sum.inl () else Sum.inr (if i = 0 then 0 else 1)
  invFun := Sum.elim (fun _ => 1) (fun i => if i = 0 then 0 else 2)
  left_inv i := by fin_cases i <;> decide
  right_inv i := by
    rcases i with (_ | i)
    · simp
    · fin_cases i <;> decide

open scoped Classical in
/-- Local copy of `R2`'s `available`, definitionally equal to it. -/
private noncomputable def available {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (center : Fin k → V) (S : Finset (Fin k)) : Finset V :=
  Finset.univ.filter fun v => v ∉ Set.range center ∧ ∃ i ∈ S, G.Adj (center i) v

/-- Local copy of `R2`'s `balanced`, definitionally equal to it. -/
private def balanced {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (len : Fin n → ℕ) (e : (Σ i, Fin (len i)) ≃ V),
    (∀ i, 3 ≤ len i) ∧
    (∀ (i : Fin n) (x y : Fin (len i)), y.val = (x.val + 1) % len i →
      G.Adj (e ⟨i, x⟩) (e ⟨i, y⟩)) ∧
    (Finset.univ.filter fun i => len i % 3 = 1).card =
      (Finset.univ.filter fun i => len i % 3 = 2).card

/-- A spanning 2-factor grouped into 1-, 2-, or 3-cycle blocks whose total orders are divisible by 3.
Each block `i` has cycle lengths `a i ≥ 3`, `b i` (`0` or `≥ 3`), and `c i` (`0` or `≥ 3`) with
`3 ∣ a i + b i + c i`, an edge from the last vertex of `a i` to vertex `0` of `b i` when `b i > 0`,
and an edge from the last vertex of `b i` to vertex `0` of `c i` when `c i > 0`. -/
private def HasTripledCycleFactor {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (a b c : Fin n → ℕ) (e : (Σ i, (Fin (a i) ⊕ Fin (b i)) ⊕ Fin (c i)) ≃ V),
    (∀ i, 3 ≤ a i ∧ (b i = 0 ∨ 3 ≤ b i) ∧ (c i = 0 ∨ (3 ≤ b i ∧ 3 ≤ c i)) ∧
      3 ∣ a i + b i + c i) ∧
    (∀ (i : Fin n) (x y : Fin (a i)), y.val = (x.val + 1) % a i →
      G.Adj (e ⟨i, Sum.inl (Sum.inl x)⟩) (e ⟨i, Sum.inl (Sum.inl y)⟩)) ∧
    (∀ (i : Fin n) (x y : Fin (b i)), y.val = (x.val + 1) % b i →
      G.Adj (e ⟨i, Sum.inl (Sum.inr x)⟩) (e ⟨i, Sum.inl (Sum.inr y)⟩)) ∧
    (∀ (i : Fin n) (x y : Fin (c i)), y.val = (x.val + 1) % c i →
      G.Adj (e ⟨i, Sum.inr x⟩) (e ⟨i, Sum.inr y⟩)) ∧
    (∀ (i : Fin n) (x : Fin (a i)) (y : Fin (b i)),
      x.val + 1 = a i → y.val = 0 →
      G.Adj (e ⟨i, Sum.inl (Sum.inl x)⟩) (e ⟨i, Sum.inl (Sum.inr y)⟩)) ∧
    (∀ (i : Fin n) (x : Fin (b i)) (y : Fin (c i)),
      x.val + 1 = b i → y.val = 0 →
      G.Adj (e ⟨i, Sum.inl (Sum.inr x)⟩) (e ⟨i, Sum.inr y⟩))

/-- Forward direction of Hall's characterization: any P₃-partition supplies a center set meeting
the doubled outside-neighborhood expansion condition. -/
private theorem hall_of_factor {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hpart : HasP3Partition G k) :
    ∃ center : Fin k → V, Function.Injective center ∧
      ∀ S : Finset (Fin k), 2 * S.card ≤ (available G center S).card := by
  classical
  rcases hpart with ⟨e, he⟩
  let c : Fin k → V := fun i => e (i, 1)
  let leaves : Fin k × Fin 2 → V := fun p => e (p.1, slots.symm (Sum.inr p.2))
  have hleaves : Function.Injective leaves := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hh := e.injective h
    have h₁ : i = j := congrArg Prod.fst hh
    have h₂ : a = b := Sum.inr.inj (slots.symm.injective (congrArg Prod.snd hh))
    exact Prod.ext h₁ h₂
  refine ⟨c, fun i j h => congrArg Prod.fst (e.injective h), ?_⟩
  intro S
  have hsub : ((S ×ˢ (Finset.univ : Finset (Fin 2))).image leaves) ⊆ available G c S := by
    intro v hv
    obtain ⟨⟨i, a⟩, hi, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, i, (Finset.mem_product.mp hi).1, ?_⟩
    · rintro ⟨j, hj⟩
      have h := congrArg (fun p : Fin k × Fin 3 => slots p.2) (e.injective hj)
      change slots 1 = slots (slots.symm (Sum.inr a)) at h
      rw [slots.apply_symm_apply] at h
      change Sum.inl () = Sum.inr a at h
      cases h
    · fin_cases a
      · exact (he i).1.symm
      · exact (he i).2
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hleaves, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, Nat.mul_comm] at hle

/-- A spanning family of vertex-disjoint paths whose orders are divisible by 3 gives a P₃-partition
by grouping consecutive triples along each path. -/
private theorem factor_of_trace_blocks {V I : Type} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (k : ℕ) (hcard : Fintype.card V = 3 * k)
    (len : I → ℕ) (e : (Σ i, Fin (len i)) ≃ V) (hdiv : ∀ i, 3 ∣ len i)
    (hadj : ∀ (i : I) (x y : Fin (len i)), y.val = x.val + 1 →
      G.Adj (e ⟨i, x⟩) (e ⟨i, y⟩)) :
    HasP3Partition G k := by
  classical
  let nk (i : I) := len i / 3
  have hs (i : I) : nk i * 3 = len i := Nat.div_mul_cancel (hdiv i)
  let blockEquiv (i : I) : Fin (nk i) × Fin 3 ≃ Fin (len i) :=
    finProdFinEquiv.trans (finCongr (hs i))
  let sep : (Σ i, Fin (nk i)) × Fin 3 ≃ (Σ i, Fin (nk i) × Fin 3) :=
    ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun p => (⟨p.1, p.2.1⟩, p.2.2),
      by intro p; cases p; rfl, by intro p; cases p; rfl⟩
  let grouped := sep.trans ((Equiv.sigmaCongrRight blockEquiv).trans e)
  have hc : Fintype.card (Σ i, Fin (nk i)) = k := by
    have heq := Fintype.card_congr grouped
    rw [Fintype.card_prod, Fintype.card_fin, hcard, Nat.mul_comm 3 k] at heq
    omega
  let index : Fin k ≃ (Σ i, Fin (nk i)) :=
    (finCongr hc.symm).trans (Fintype.equivFin _).symm
  let factor := (Equiv.prodCongr index (Equiv.refl (Fin 3))).trans grouped
  refine ⟨factor, fun j => ?_⟩
  let p := index j
  change G.Adj (e ⟨p.1, blockEquiv p.1 (p.2, 0)⟩) (e ⟨p.1, blockEquiv p.1 (p.2, 1)⟩) ∧
    G.Adj (e ⟨p.1, blockEquiv p.1 (p.2, 1)⟩) (e ⟨p.1, blockEquiv p.1 (p.2, 2)⟩)
  constructor <;> apply hadj <;> simp [blockEquiv, finProdFinEquiv] <;> omega

/-- Every graph admitting a tripled cycle factor has a P₃-partition, and hence satisfies the Hall
center-set condition. -/
private theorem solve_tripled {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hcard : Fintype.card V = 3 * k) (ht : HasTripledCycleFactor G) :
    ∃ c : Fin k → V, Function.Injective c ∧
      ∀ S : Finset (Fin k), 2 * S.card ≤ (available G c S).card := by
  classical
  obtain ⟨n, a, b, c, e, hlen, ha, hb, hc, hjab, hjbc⟩ := ht
  let sep (i : Fin n) : Fin (a i + b i + c i) ≃ (Fin (a i) ⊕ Fin (b i)) ⊕ Fin (c i) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let ee : (Σ i : Fin n, Fin (a i + b i + c i)) ≃ V := (Equiv.sigmaCongrRight sep).trans e
  have hpart : HasP3Partition G k := by
    refine factor_of_trace_blocks G k hcard (fun i => a i + b i + c i) ee (fun i => (hlen i).2.2.2) ?_
    intro i x y hxy
    obtain ⟨u, rfl⟩ := (sep i).symm.surjective x
    obtain ⟨v, rfl⟩ := (sep i).symm.surjective y
    change G.Adj (e ⟨i, sep i ((sep i).symm u)⟩) (e ⟨i, sep i ((sep i).symm v)⟩)
    simp only [Equiv.apply_symm_apply]
    rcases u with (u | u) <;> rcases v with (v | v)
    · rcases u with (u | u) <;> rcases v with (v | v)
      · have hv : v.val = u.val + 1 := by simpa [sep] using hxy
        exact ha i u v (by rw [hv, Nat.mod_eq_of_lt (hv ▸ v.isLt)])
      · have hv : a i + v.val = u.val + 1 := by simpa [sep] using hxy
        exact hjab i u v (by have := u.isLt; omega) (by have := u.isLt; omega)
      · have hv : v.val = a i + u.val + 1 := by simpa [sep] using hxy
        exact False.elim (by have := v.isLt; omega)
      · have hv : a i + v.val = a i + u.val + 1 := by simpa [sep] using hxy
        have hv' : v.val = u.val + 1 := by omega
        exact hb i u v (by rw [hv', Nat.mod_eq_of_lt (hv' ▸ v.isLt)])
    · rcases u with (u | u)
      · have hv : a i + b i + v.val = u.val + 1 := by simpa [sep] using hxy
        have hb3 : 3 ≤ b i := by
          rcases (hlen i).2.2.1 with hc0 | ⟨hb3, _⟩
          · exact False.elim (by have := v.isLt; omega)
          · exact hb3
        exact False.elim (by have := u.isLt; omega)
      · have hv : a i + b i + v.val = a i + u.val + 1 := by simpa [sep] using hxy
        exact hjbc i u v (by have := u.isLt; omega) (by have := u.isLt; omega)
    · rcases v with (v | v)
      · have hv : v.val = a i + b i + u.val + 1 := by simpa [sep] using hxy
        exact False.elim (by have := v.isLt; omega)
      · have hv : a i + v.val = a i + b i + u.val + 1 := by simpa [sep] using hxy
        exact False.elim (by have := v.isLt; omega)
    · have hv : a i + b i + v.val = a i + b i + u.val + 1 := by simpa [sep] using hxy
      have hv' : v.val = u.val + 1 := by omega
      exact hc i u v (by rw [hv', Nat.mod_eq_of_lt (hv' ▸ v.isLt)])
  exact hall_of_factor G k hpart

/-- Handshaking Lemma: a cubic graph on `3k` vertices must have `2 ∣ k`. -/
private lemma two_dvd_k {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hcard : Fintype.card V = 3 * k) (hreg : G.IsRegularOfDegree 3) : 2 ∣ k := by
  classical
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hreg_sum : ∑ v : V, G.degree v = Fintype.card V * 3 := by
    simp [hreg.degree_eq]
  rw [hreg_sum, hcard] at hsum
  omega

/-- Every 6-vertex cubic graph is `balanced`: if it contains a triangle, the complementary three
vertices also form a triangle (giving a `(3, 3)` 2-factor); if it is triangle-free, it is
isomorphic to `K_{3,3}` and admits a Hamiltonian 6-cycle. -/
private lemma cubic_six_balanced {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 6) (hreg : G.IsRegularOfDegree 3) : balanced G := by
  classical
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hbc_ne : b ≠ c := G.ne_of_adj hbc
    have hca_ne : c ≠ a := G.ne_of_adj hca
    let T : Finset V := {a, b, c}
    have hT_card : T.card = 3 := by
      simp [T, hab_ne, hbc_ne, hca_ne.symm]
    let U : Finset V := Finset.univ \ T
    have hU_card : U.card = 3 := by
      simp [U, Finset.card_sdiff, hcard, hT_card]
    obtain ⟨d, e, f, hde, hdf, hef, hU_eq⟩ := Finset.card_eq_three.mp hU_card
    have hmem_T_U : ∀ x ∈ T, x ∉ U := fun x hx hxu => (Finset.mem_sdiff.mp hxu).2 hx
    have hdisj : Disjoint T U := Finset.disjoint_sdiff
    have hdeg_in_U : ∀ x ∈ T, (G.neighborFinset x ∩ U).card = 1 := by
      intro x hx
      have hdegx : (G.neighborFinset x).card = 3 := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg x
      have hsplit : (G.neighborFinset x ∩ T).card + (G.neighborFinset x ∩ U).card = 3 := by
        have hunion : (G.neighborFinset x ∩ T) ∪ (G.neighborFinset x ∩ U) = G.neighborFinset x := by
          ext y
          simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          tauto
        have hd : Disjoint (G.neighborFinset x ∩ T) (G.neighborFinset x ∩ U) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
        rw [← Finset.card_union_of_disjoint hd, hunion, hdegx]
      have hT_nb : (G.neighborFinset x ∩ T).card = 2 := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb | hxc
        · rw [hxa]
          have : G.neighborFinset a ∩ T = {b, c} := by
            ext y
            simp only [T, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hay, rfl | rfl | rfl⟩
              · exact False.elim (G.loopless.irrefl _ hay)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨hab, Or.inr (Or.inl rfl)⟩
              · exact ⟨hca.symm, Or.inr (Or.inr rfl)⟩
          rw [this, Finset.card_pair hbc_ne]
        · rw [hxb]
          have : G.neighborFinset b ∩ T = {a, c} := by
            ext y
            simp only [T, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hby, rfl | rfl | rfl⟩
              · exact Or.inl rfl
              · exact False.elim (G.loopless.irrefl _ hby)
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨hab.symm, Or.inl rfl⟩
              · exact ⟨hbc, Or.inr (Or.inr rfl)⟩
          rw [this, Finset.card_pair hca_ne.symm]
        · rw [hxc]
          have : G.neighborFinset c ∩ T = {a, b} := by
            ext y
            simp only [T, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hcy, rfl | rfl | rfl⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (G.loopless.irrefl _ hcy)
            · rintro (rfl | rfl)
              · exact ⟨hca, Or.inl rfl⟩
              · exact ⟨hbc.symm, Or.inr (Or.inl rfl)⟩
          rw [this, Finset.card_pair hab_ne]
      omega
    -- Double-count edges between T and U to show ∑_{y ∈ U} |N(y) ∩ T| = 3.
    have hsum_UT : ∑ y ∈ U, (G.neighborFinset y ∩ T).card = 3 := by
      have h1 : ∑ x ∈ T, (G.neighborFinset x ∩ U).card = 3 := by
        calc ∑ x ∈ T, (G.neighborFinset x ∩ U).card
            = ∑ _x ∈ T, 1 := Finset.sum_congr rfl (fun x hx => hdeg_in_U x hx)
          _ = T.card := by simp
          _ = 3 := hT_card
      have hdouble : ∑ y ∈ U, (G.neighborFinset y ∩ T).card =
          ∑ x ∈ T, (G.neighborFinset x ∩ U).card := by
        have hLHS : ∑ y ∈ U, (G.neighborFinset y ∩ T).card =
            ∑ y ∈ U, ∑ x ∈ T, if G.Adj y x then 1 else 0 := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
        have hRHS : ∑ x ∈ T, (G.neighborFinset x ∩ U).card =
            ∑ x ∈ T, ∑ y ∈ U, if G.Adj x y then 1 else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
        rw [hLHS, hRHS, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        by_cases h : G.Adj x y
        · simp [h, h.symm]
        · have h' : ¬ G.Adj y x := fun hyx => h hyx.symm
          simp [h, h']
      omega
    have hsum_UU : ∑ y ∈ U, (G.neighborFinset y ∩ U).card = 6 := by
      have htot : ∑ y ∈ U, ((G.neighborFinset y ∩ T).card + (G.neighborFinset y ∩ U).card) = 9 := by
        have h3 : ∀ y ∈ U, (G.neighborFinset y ∩ T).card + (G.neighborFinset y ∩ U).card = 3 := by
          intro y _
          have hunion : (G.neighborFinset y ∩ T) ∪ (G.neighborFinset y ∩ U) = G.neighborFinset y := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ,
              true_and]
            tauto
          have hd : Disjoint (G.neighborFinset y ∩ T) (G.neighborFinset y ∩ U) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
          rw [← Finset.card_union_of_disjoint hd, hunion, SimpleGraph.card_neighborFinset_eq_degree,
            hreg y]
        calc ∑ y ∈ U, ((G.neighborFinset y ∩ T).card + (G.neighborFinset y ∩ U).card)
            = ∑ _y ∈ U, 3 := Finset.sum_congr rfl h3
          _ = U.card * 3 := by simp
          _ = 9 := by rw [hU_card]
      rw [Finset.sum_add_distrib] at htot
      omega
    have hle2 : ∀ y ∈ U, (G.neighborFinset y ∩ U).card ≤ 2 := by
      intro y hy
      have hsub : G.neighborFinset y ∩ U ⊆ U.erase y := by
        intro z hz
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hz.1).symm, hz.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hy, hU_card] at hle
      exact hle
    have heq2 : ∀ y ∈ U, (G.neighborFinset y ∩ U).card = 2 := by
      intro y hy
      by_contra hne
      have hlt : (G.neighborFinset y ∩ U).card < 2 := lt_of_le_of_ne (hle2 y hy) hne
      have hrest : ∑ z ∈ U.erase y, (G.neighborFinset z ∩ U).card ≤ 2 * (U.erase y).card := by
        calc ∑ z ∈ U.erase y, (G.neighborFinset z ∩ U).card
            ≤ ∑ _z ∈ U.erase y, 2 := Finset.sum_le_sum (fun z hz => hle2 z (Finset.mem_of_mem_erase hz))
          _ = 2 * (U.erase y).card := by simp [mul_comm]
      have hadd := Finset.add_sum_erase U (fun z => (G.neighborFinset z ∩ U).card) hy
      rw [Finset.card_erase_of_mem hy, hU_card] at hrest
      omega
    have hU_adj : ∀ y ∈ U, ∀ z ∈ U, y ≠ z → G.Adj y z := by
      intro y hy z hz hyz
      have hsub : G.neighborFinset y ∩ U ⊆ U.erase y := by
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
      have hcard_eq : (G.neighborFinset y ∩ U).card = (U.erase y).card := by
        rw [heq2 y hy, Finset.card_erase_of_mem hy, hU_card]
      have hset_eq : G.neighborFinset y ∩ U = U.erase y := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hz' : z ∈ G.neighborFinset y ∩ U := by
        rw [hset_eq]; exact Finset.mem_erase.mpr ⟨hyz.symm, hz⟩
      exact (SimpleGraph.mem_neighborFinset G y z).mp (Finset.mem_inter.mp hz').1
    have hd_mem : d ∈ U := by rw [hU_eq]; simp
    have he_mem : e ∈ U := by rw [hU_eq]; simp
    have hf_mem : f ∈ U := by rw [hU_eq]; simp
    have hde_adj : G.Adj d e := hU_adj d hd_mem e he_mem hde
    have hef_adj : G.Adj e f := hU_adj e he_mem f hf_mem hef
    have hfd_adj : G.Adj f d := hU_adj f hf_mem d hd_mem hdf.symm
    -- Construct the `(3, 3)` 2-factor equivalence `(Σ i : Fin 2, Fin 3) ≃ V`.
    let f2 : (Σ _i : Fin 2, Fin 3) → V := fun p =>
      match p.1.val, p.2.val with
      | 0, 0 => a
      | 0, 1 => b
      | 0, _ => c
      | _, 0 => d
      | _, 1 => e
      | _, _ => f
    have hf2_inj : Function.Injective f2 := by
      intro p q hpq
      have hTU : ∀ x ∈ T, ∀ y ∈ U, x ≠ y := fun x hx y hy hxy => hmem_T_U x hx (hxy ▸ hy)
      have haT : a ∈ T := by simp [T]
      have hbT : b ∈ T := by simp [T]
      have hcT : c ∈ T := by simp [T]
      rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
      fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y
      all_goals
        dsimp only [f2] at hpq ⊢
        try rfl
        try exact False.elim (hab_ne hpq)
        try exact False.elim (hab_ne hpq.symm)
        try exact False.elim (hbc_ne hpq)
        try exact False.elim (hbc_ne hpq.symm)
        try exact False.elim (hca_ne hpq)
        try exact False.elim (hca_ne hpq.symm)
        try exact False.elim (hde hpq)
        try exact False.elim (hde hpq.symm)
        try exact False.elim (hdf hpq)
        try exact False.elim (hdf hpq.symm)
        try exact False.elim (hef hpq)
        try exact False.elim (hef hpq.symm)
        try exact False.elim (hTU a haT d hd_mem hpq)
        try exact False.elim (hTU a haT d hd_mem hpq.symm)
        try exact False.elim (hTU a haT e he_mem hpq)
        try exact False.elim (hTU a haT e he_mem hpq.symm)
        try exact False.elim (hTU a haT f hf_mem hpq)
        try exact False.elim (hTU a haT f hf_mem hpq.symm)
        try exact False.elim (hTU b hbT d hd_mem hpq)
        try exact False.elim (hTU b hbT d hd_mem hpq.symm)
        try exact False.elim (hTU b hbT e he_mem hpq)
        try exact False.elim (hTU b hbT e he_mem hpq.symm)
        try exact False.elim (hTU b hbT f hf_mem hpq)
        try exact False.elim (hTU b hbT f hf_mem hpq.symm)
        try exact False.elim (hTU c hcT d hd_mem hpq)
        try exact False.elim (hTU c hcT d hd_mem hpq.symm)
        try exact False.elim (hTU c hcT e he_mem hpq)
        try exact False.elim (hTU c hcT e he_mem hpq.symm)
        try exact False.elim (hTU c hcT f hf_mem hpq)
        try exact False.elim (hTU c hcT f hf_mem hpq.symm)
    have hcard_eq : Fintype.card (Σ _i : Fin 2, Fin 3) = Fintype.card V := by
      simp [hcard]
    let eqv := Equiv.ofBijective f2 ((Fintype.bijective_iff_injective_and_card f2).mpr ⟨hf2_inj, hcard_eq⟩)
    refine ⟨2, fun _ => 3, eqv, fun _ => le_rfl, ?_, by decide⟩
    intro i x y hxy
    fin_cases i <;> fin_cases x <;> fin_cases y
    all_goals
      dsimp only at hxy
      first
        | omega
        | (simp only [eqv, Equiv.ofBijective_apply, f2];
           first | exact hab | exact hbc | exact hca | exact hde_adj | exact hef_adj | exact hfd_adj)
  · -- Triangle-free 6-vertex cubic graph is K_{3,3}, admitting a Hamiltonian 6-cycle.
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0⟩ := hne
    have hnb_card : (G.neighborFinset v0).card = 3 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg v0
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hnb_eq⟩ := Finset.card_eq_three.mp hnb_card
    have hu0_adj : G.Adj v0 u0 := (SimpleGraph.mem_neighborFinset G v0 u0).mp (by rw [hnb_eq]; simp)
    have hu1_adj : G.Adj v0 u1 := (SimpleGraph.mem_neighborFinset G v0 u1).mp (by rw [hnb_eq]; simp)
    have hu2_adj : G.Adj v0 u2 := (SimpleGraph.mem_neighborFinset G v0 u2).mp (by rw [hnb_eq]; simp)
    have hU_ind : ∀ x ∈ G.neighborFinset v0, ∀ y ∈ G.neighborFinset v0, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact htri ⟨v0, x, y, (SimpleGraph.mem_neighborFinset G v0 x).mp hx, hxy,
        ((SimpleGraph.mem_neighborFinset G v0 y).mp hy).symm⟩
    let B : Finset V := Finset.univ \ G.neighborFinset v0
    have hB_card : B.card = 3 := by
      simp [B, Finset.card_sdiff, hcard, hnb_card]
    have hv0_B : v0 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => G.loopless.irrefl v0 ((SimpleGraph.mem_neighborFinset G v0 v0).mp h)⟩
    have hB_erase_card : (B.erase v0).card = 2 := by
      rw [Finset.card_erase_of_mem hv0_B, hB_card]
    obtain ⟨v1, v2, hv12, hBe_eq⟩ := Finset.card_eq_two.mp hB_erase_card
    have hv1_B : v1 ∈ B := Finset.mem_of_mem_erase (by rw [hBe_eq]; simp)
    have hv2_B : v2 ∈ B := Finset.mem_of_mem_erase (by rw [hBe_eq]; simp)
    have hv01 : v0 ≠ v1 := (Finset.mem_erase.mp (by rw [hBe_eq]; simp)).1.symm
    have hv02 : v0 ≠ v2 := (Finset.mem_erase.mp (by rw [hBe_eq]; simp)).1.symm
    have hB_eq : B = {v0, v1, v2} := by
      rw [← Finset.insert_erase hv0_B, hBe_eq]
    -- Every neighbor `u` of `v0` has all 3 of its neighbors inside `B = {v0, v1, v2}`.
    have hall_adj : ∀ u ∈ G.neighborFinset v0, ∀ v ∈ B, G.Adj u v := by
      intro u hu v hv
      have hsub : G.neighborFinset u ⊆ B := by
        intro w hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hw_nb
        exact hU_ind u hu w hw_nb ((SimpleGraph.mem_neighborFinset G u w).mp hw)
      have hce : (G.neighborFinset u).card = B.card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u, hB_card]
      have heq : G.neighborFinset u = B := Finset.eq_of_subset_of_card_le hsub (le_of_eq hce.symm)
      exact (SimpleGraph.mem_neighborFinset G u v).mp (heq ▸ hv)
    have hu0_mem : u0 ∈ G.neighborFinset v0 := by rw [hnb_eq]; simp
    have hu1_mem : u1 ∈ G.neighborFinset v0 := by rw [hnb_eq]; simp
    have hu2_mem : u2 ∈ G.neighborFinset v0 := by rw [hnb_eq]; simp
    -- Hamiltonian 6-cycle: v0 - u0 - v1 - u1 - v2 - u2 - v0.
    let f6 : (Σ _i : Fin 1, Fin 6) → V := fun p =>
      match p.2.val with
      | 0 => v0
      | 1 => u0
      | 2 => v1
      | 3 => u1
      | 4 => v2
      | _ => u2
    have hf6_inj : Function.Injective f6 := by
      intro p q hpq
      have hBA : ∀ x ∈ B, ∀ y ∈ G.neighborFinset v0, x ≠ y :=
        fun x hx y hy hxy => (Finset.mem_sdiff.mp hx).2 (hxy ▸ hy)
      rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
      fin_cases i; fin_cases j; fin_cases x <;> fin_cases y
      all_goals
        dsimp only [f6] at hpq ⊢
        try rfl
        try exact False.elim (hv01 hpq)
        try exact False.elim (hv01 hpq.symm)
        try exact False.elim (hv02 hpq)
        try exact False.elim (hv02 hpq.symm)
        try exact False.elim (hv12 hpq)
        try exact False.elim (hv12 hpq.symm)
        try exact False.elim (hu01 hpq)
        try exact False.elim (hu01 hpq.symm)
        try exact False.elim (hu02 hpq)
        try exact False.elim (hu02 hpq.symm)
        try exact False.elim (hu12 hpq)
        try exact False.elim (hu12 hpq.symm)
        try exact False.elim (hBA v0 hv0_B u0 hu0_mem hpq)
        try exact False.elim (hBA v0 hv0_B u0 hu0_mem hpq.symm)
        try exact False.elim (hBA v0 hv0_B u1 hu1_mem hpq)
        try exact False.elim (hBA v0 hv0_B u1 hu1_mem hpq.symm)
        try exact False.elim (hBA v0 hv0_B u2 hu2_mem hpq)
        try exact False.elim (hBA v0 hv0_B u2 hu2_mem hpq.symm)
        try exact False.elim (hBA v1 hv1_B u0 hu0_mem hpq)
        try exact False.elim (hBA v1 hv1_B u0 hu0_mem hpq.symm)
        try exact False.elim (hBA v1 hv1_B u1 hu1_mem hpq)
        try exact False.elim (hBA v1 hv1_B u1 hu1_mem hpq.symm)
        try exact False.elim (hBA v1 hv1_B u2 hu2_mem hpq)
        try exact False.elim (hBA v1 hv1_B u2 hu2_mem hpq.symm)
        try exact False.elim (hBA v2 hv2_B u0 hu0_mem hpq)
        try exact False.elim (hBA v2 hv2_B u0 hu0_mem hpq.symm)
        try exact False.elim (hBA v2 hv2_B u1 hu1_mem hpq)
        try exact False.elim (hBA v2 hv2_B u1 hu1_mem hpq.symm)
        try exact False.elim (hBA v2 hv2_B u2 hu2_mem hpq)
        try exact False.elim (hBA v2 hv2_B u2 hu2_mem hpq.symm)
    have hcard_eq : Fintype.card (Σ _i : Fin 1, Fin 6) = Fintype.card V := by
      simp [hcard]
    let eqv := Equiv.ofBijective f6 ((Fintype.bijective_iff_injective_and_card f6).mpr ⟨hf6_inj, hcard_eq⟩)
    refine ⟨1, fun _ => 6, eqv, fun _ => by dsimp; omega, ?_, by decide⟩
    intro i x y hxy
    fin_cases i; fin_cases x <;> fin_cases y
    all_goals
      dsimp only at hxy
      first
        | omega
        | (simp only [eqv, Equiv.ofBijective_apply, f6];
           first
             | exact hu0_adj
             | exact hall_adj u0 hu0_mem v1 hv1_B
             | exact (hall_adj u1 hu1_mem v1 hv1_B).symm
             | exact hall_adj u1 hu1_mem v2 hv2_B
             | exact (hall_adj u2 hu2_mem v2 hv2_B).symm
             | exact hall_adj u2 hu2_mem v0 hv0_B)

/-- Triangle-free branch: every unbalanced, non-tripled, triangle-free 3-connected cubic graph on
`3k` vertices (`4 ≤ k`, `2 ∣ k`) has a center set with doubled outside-neighborhood expansion. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → 4 ≤ k → 2 ∣ k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    ¬ balanced G → ¬ HasTripledCycleFactor G → G.CliqueFree 3 →
    ∃ c : Fin k → V, Function.Injective c ∧
      ∀ S : Finset (Fin k), 2 * S.card ≤ (available G c S).card

/-- Triangle-containing branch: every unbalanced, non-tripled 3-connected cubic graph on `3k`
vertices (`4 ≤ k`, `2 ∣ k`) that contains a triangle has a center set with doubled
outside-neighborhood expansion. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → 4 ≤ k → 2 ∣ k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    ¬ balanced G → ¬ HasTripledCycleFactor G →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ c : Fin k → V, Function.Injective c ∧
      ∀ S : Finset (Fin k), 2 * S.card ≤ (available G c S).card

theorem main : H1 → H2 → OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2.H1 := by
  intro h1 h2 V _ G _ k hcard hreg hconn hnbal
  have h2k : 2 ∣ k := two_dvd_k G hcard hreg
  have hk_ge4 : 4 ≤ k := by
    have hgt3 : 3 < Fintype.card V := by
      have := hconn.1
      rwa [Nat.card_eq_fintype_card] at this
    have hk_ne2 : k ≠ 2 := by
      intro hk2
      subst hk2
      exact hnbal (cubic_six_balanced G (by omega) hreg)
    omega
  by_cases ht : HasTripledCycleFactor G
  · exact solve_tripled G k hcard ht
  · by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
    · exact h2 V G k hcard hk_ge4 h2k hreg hconn hnbal ht htri
    · refine h1 V G k hcard hk_ge4 h2k hreg hconn hnbal ht ?_
      classical
      intro s hs
      obtain ⟨hclique, hscard⟩ := hs
      obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hscard
      rw [hs_eq] at hclique
      exact htri ⟨a, b, c,
        hclique (by simp) (by simp) hab,
        hclique (by simp) (by simp) hbc,
        hclique (by simp) (by simp) hac.symm⟩

end OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R2_H1_R1

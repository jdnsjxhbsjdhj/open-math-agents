import FormalConjectures.ErdosProblems.«917»

-- Reduction Erdos917.erdos_917.parts.ii.R3 of Erdős Problem 917 — ii
-- Credit: @Ethant35

/-!
# A local triangle test for the six-critical edge bound
Author: Ethan

Counterexamples above one quarter give many ordered triangles (x,y,z)
with d(x)+d(y) above the order of the graph by a linear margin. First
fix one proper six-colouring and one five-colouring after each deletion.
Keep one cell of the six colour coordinates: three from the proper
colouring and three from evaluating each deleted-edge colouring at the
opposite vertex. Then prune thin fibres, keeping linearly many extensions
for every pair in every position. The result is the configuration in H1.
No prescribed global partition or density between the three parts is needed.

H2 is the explicit lower estimate obtained from two odd cycles and a
Hajós sum for the odd orders. For a proof of this finite bound, see
@MBimrose and the authors credited in
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos917.erdos_917.parts.ii.R2.H2.lean
at the invocation of the lemma lower with parameter two.
-/

namespace OMA.R_Erdos917_erdos_917_parts_ii_R3

open Filter Finset SimpleGraph Erdos917
open scoped Asymptotics

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsKCritical G 6 →
    ∀ (c : Fin n → Fin 6) (w : Fin n → Fin n → Fin n → Fin 5),
      (∀ x y, G.Adj x y → c x ≠ c y) →
      (∀ a b x y, G.Adj a b → G.Adj x y → s(x,y) ≠ s(a,b) → w a b x ≠ w a b y) →
    ∀ T : Finset ((Fin n × Fin n) × Fin n), T.Nonempty →
      (∀ t ∈ T, G.Adj t.1.1 t.1.2 ∧ G.Adj t.1.1 t.2 ∧ G.Adj t.1.2 t.2) →
      (∀ t ∈ T, ∀ u ∈ T,
        (c t.1.1, c t.1.2, c t.2, w t.1.1 t.1.2 t.2, w t.1.1 t.2 t.1.2, w t.1.2 t.2 t.1.1) =
        (c u.1.1, c u.1.2, c u.2, w u.1.1 u.1.2 u.2, w u.1.1 u.2 u.1.2, w u.1.2 u.2 u.1.1)) →
      (∀ t ∈ T,
        δ * n ≤ (T.filter (fun u => u.1 = t.1)).card ∧
        δ * n ≤ (T.filter (fun u => (u.1.1, u.2) = (t.1.1, t.2))).card ∧
        δ * n ≤ (T.filter (fun u => (u.1.2, u.2) = (t.1.2, t.2))).card) →
      ∃ t ∈ T, (G.degree t.1.1 : ℝ) + G.degree t.1.2 ≤ (1 + δ) * n

def H2 : Prop :=
  ∀ n : ℕ, 40 ≤ n →
    (n : ℝ)^2 - 10 * n - 72 ≤ 4 * (f 6 n : ℝ)

section Trimming

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
lemma trim_one (p : α → β) {U T : Finset α} (hu : U ⊆ T)
    (t : α) (ht : t ∈ T) (hnt : ∀ a ∈ U, p a ≠ p t) :
    (U.image p).card + 1 ≤ (T.image p).card := by
  apply Nat.succ_le_of_lt
  apply card_lt_card
  refine ⟨image_mono p hu, ?_⟩
  intro hh
  obtain ⟨a, ha, he⟩ := mem_image.mp (hh (mem_image_of_mem p ht))
  exact hnt a ha he

lemma fiber_large (f g h : α → β) (U : Finset α) {r : ℝ} (hr : 0 ≤ r)
    (hmax : ∀ S ⊆ U, (S.card : ℝ) -
        r * ((S.image f).card + (S.image g).card + (S.image h).card : ℝ) ≤
      (U.card : ℝ) - r * ((U.image f).card + (U.image g).card + (U.image h).card : ℝ))
    (t : α) (ht : t ∈ U) :
    r ≤ (U.filter (fun u => f u = f t)).card := by
  let P := U.filter (fun u => f u = f t)
  let S := U \ P
  have hsub : S ⊆ U := sdiff_subset
  have hl : ∀ a ∈ S, f a ≠ f t := by
    intro a ha he
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, he⟩)
  have hc : (S.card : ℝ) + P.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show P ⊆ U from filter_subset _ _)
  have hf : ((S.image f).card : ℝ) + 1 ≤ (U.image f).card := by
    exact_mod_cast trim_one f hsub t ht hl
  have hg : ((S.image g).card : ℝ) ≤ (U.image g).card := by exact_mod_cast card_le_card (image_mono (f := g) hsub)
  have hh : ((S.image h).card : ℝ) ≤ (U.image h).card := by exact_mod_cast card_le_card (image_mono (f := h) hsub)
  change r ≤ (P.card : ℝ)
  linarith only [hc, hmax S hsub, mul_le_mul_of_nonneg_left hf hr,
    mul_le_mul_of_nonneg_left hg hr, mul_le_mul_of_nonneg_left hh hr]

lemma trim_three [Fintype β] (f g h : α → β) (T : Finset α) {r : ℝ} (hr : 0 ≤ r)
    (hT : 3 * r * Fintype.card β < (T.card : ℝ)) :
    ∃ U ⊆ T, U.Nonempty ∧ ∀ t ∈ U,
      r ≤ (U.filter (fun u => f u = f t)).card ∧
      r ≤ (U.filter (fun u => g u = g t)).card ∧
      r ≤ (U.filter (fun u => h u = h t)).card := by
  let Φ := fun S : Finset α => (S.card : ℝ) -
    r * ((S.image f).card + (S.image g).card + (S.image h).card : ℝ)
  obtain ⟨U, hU, hmax⟩ := exists_max_image T.powerset Φ
    ⟨T, mem_powerset.mpr (Subset.refl _)⟩
  have hu := mem_powerset.mp hU
  have hm : ∀ S ⊆ U, Φ S ≤ Φ U :=
    fun S hs => hmax _ (mem_powerset.mpr (hs.trans hu))
  have hp : 0 < Φ T := by
    have hb (p : α → β) : ((T.image p).card : ℝ) ≤ Fintype.card β := by
      exact_mod_cast card_le_univ (T.image p)
    unfold Φ
    linarith [mul_le_mul_of_nonneg_left (hb f) hr,
      mul_le_mul_of_nonneg_left (hb g) hr, mul_le_mul_of_nonneg_left (hb h) hr]
  have hune : U.Nonempty := by
    have hpos := hp.trans_le (hmax _ (mem_powerset.mpr (Subset.refl _)))
    by_contra! he
    simp [he, Φ] at hpos
  refine ⟨U, hu, hune, fun t ht => ⟨fiber_large f g h U hr hm t ht, ?_, ?_⟩⟩
  · apply fiber_large g f h U hr _ t ht
    intro S hs
    have := hm S hs
    unfold Φ at this
    linarith
  · apply fiber_large h f g U hr _ t ht
    intro S hs
    have := hm S hs
    unfold Φ at this
    linarith

omit [DecidableEq α] in
lemma big_cell {γ : Type} [Fintype γ] [DecidableEq γ] (T : Finset α)
    (col : α → γ) (a : ℝ) (ha : Fintype.card γ * a < (T.card : ℝ)) :
    ∃ b : γ, a < ((T.filter (fun t => col t = b)).card : ℝ) := by
  by_contra! h
  have hsum := sum_le_sum (s := (univ : Finset γ)) (fun b _ => h b)
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter T univ col, sum_const, card_univ,
    nsmul_eq_mul] at hsum
  simp only [mem_univ, filter_true] at hsum
  exact (not_lt.mpr hsum) ha

end Trimming

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma directed_sum (g : Fin n → ℝ) :
    (∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2), g p.1) =
      ∑ x, (G.degree x : ℝ) * g x := by
  rw [sum_filter, ← univ_product_univ, sum_product]
  apply sum_congr rfl
  intro x _
  have he : (univ.filter (fun y => G.Adj x y)) = G.neighborFinset x := by
    ext y
    simp
  simp only [← sum_filter, sum_const, he, card_neighborFinset_eq_degree, nsmul_eq_mul]

lemma directed_sum_swap (g : Fin n → ℝ) :
    (∑ p ∈ (univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2), g p.2) =
      ∑ x, (G.degree x : ℝ) * g x := by
  rw [← directed_sum G g]
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.symm⟩
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.symm⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

lemma degree_total : (∑ x, (G.degree x : ℝ)) = 2 * G.edgeSet.ncard := by
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [he]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges


/-- Surplus in the degree sum of an edge is paid for by its common neighbours. -/
lemma common_bound (x y : Fin n) :
    G.degree x + G.degree y ≤ n + (G.neighborFinset x ∩ G.neighborFinset y).card := by
  have h := card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)
  rw [Fintype.card_fin] at h
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_union_add_card_inter]
  exact Nat.add_le_add_right h _

lemma many_triangles {ε : ℝ} (he : 0 < ε) (hn : 0 < n)
    (hG : (1/4 + ε) * (n : ℝ)^2 < G.edgeSet.ncard) :
    ∃ T : Finset ((Fin n × Fin n) × Fin n), ε * (n : ℝ)^3 < T.card ∧
      ∀ t ∈ T, G.Adj t.1.1 t.1.2 ∧ G.Adj t.1.1 t.2 ∧ G.Adj t.1.2 t.2 ∧
        (1+ε) * n < (G.degree t.1.1 : ℝ) + G.degree t.1.2 := by
  classical
  let E := (univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2)
  let T := (univ : Finset ((Fin n × Fin n) × Fin n)).filter (fun t =>
    G.Adj t.1.1 t.1.2 ∧ G.Adj t.1.1 t.2 ∧ G.Adj t.1.2 t.2 ∧
      (1+ε) * n < (G.degree t.1.1 : ℝ) + G.degree t.1.2)
  let d := fun x => (G.degree x : ℝ)
  have hcount : (E.card : ℝ) = ∑ x, d x := by
    simpa [E, d] using directed_sum G (fun _ => 1)
  have hlocal (p : Fin n × Fin n) (hp : p ∈ E) :
      d p.1 + d p.2 ≤ (1+ε) * n + (T.filter (fun t => t.1 = p)).card := by
    by_cases h : (1+ε) * n < d p.1 + d p.2
    · have hs : (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card ≤
          (T.filter (fun t => t.1 = p)).card := by
        apply card_le_card_of_injOn (fun z => (p,z))
        · intro z hz
          obtain ⟨hx,hy⟩ := mem_inter.mp hz
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2,
            (G.mem_neighborFinset _ _).mp hx, (G.mem_neighborFinset _ _).mp hy, h⟩, rfl⟩
        · exact fun _ _ _ _ hxy => congrArg Prod.snd hxy
      have hle : d p.1 + d p.2 ≤ (n : ℝ) + (T.filter (fun t => t.1 = p)).card := by
        unfold d
        exact_mod_cast (common_bound G p.1 p.2).trans (Nat.add_le_add_left hs _)
      linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)]
    · exact (le_of_not_gt h).trans (le_add_of_nonneg_right (by positivity))
  have hsum := sum_le_sum hlocal
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← Nat.cast_sum E (fun p => (T.filter (fun t => t.1 = p)).card),
    sum_card_fiberwise_eq_card_filter T E Prod.fst] at hsum
  have heq : T.filter (fun t => t.1 ∈ E) = T := by
    apply filter_true_of_mem
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.1⟩
  rw [heq, directed_sum G d, directed_sum_swap G d] at hsum
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1 : ℝ)) d
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sq, ← hcount] at hcs
  have hx : ((1/2 : ℝ) + 2 * ε) * (n : ℝ)^2 < E.card := by
    rw [hcount, show (∑ x, d x) = 2 * (G.edgeSet.ncard : ℝ) from degree_total G]
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < E.card := lt_trans (by positivity) hx
  have hy : (n : ℝ)^2 < 3 * E.card := by
    linarith [mul_pos he (sq_pos_of_pos hn')]
  have hts : ε * (n : ℝ)^3 < T.card := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    change (∑ x, d x * d x) + (∑ x, d x * d x) ≤ _ at hsum
    linarith only [hcs, mul_le_mul_of_nonneg_left hsum hn'.le,
      mul_lt_mul_of_pos_right hx hpos,
      mul_lt_mul_of_pos_left hy (show 0 < ε * (n : ℝ)^2 by positivity)]
  exact ⟨T, hts, fun t ht => (mem_filter.mp ht).2⟩


lemma deletion_palette (hG : IsKCritical G 6) :
    ∃ w : Fin n → Fin n → Fin n → Fin 5, ∀ a b x y,
      G.Adj a b → G.Adj x y → s(x,y) ≠ s(a,b) → w a b x ≠ w a b y := by
  have hw (a b : Fin n) : ∃ w : Fin n → Fin 5, ∀ x y,
      G.Adj a b → G.Adj x y → s(x,y) ≠ s(a,b) → w x ≠ w y := by
    by_cases hab : G.Adj a b
    · have hlt := hG.2 s(a,b) ((G.mem_edgeSet).mpr hab)
      unfold IsCriticalEdge IsCriticalEdges at hlt
      rw [hG.1.1, show (↑(6 : ℕ) : ℕ∞) = ↑(5 : ℕ) + 1 by norm_num,
        ENat.lt_natCast_add_one_iff] at hlt
      obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hlt
      exact ⟨c, fun _ _ _ hxy he => c.valid (deleteEdges_adj.mpr ⟨hxy, he⟩)⟩
    · exact ⟨fun _ => 0, fun _ _ h _ _ => (hab h).elim⟩
  choose w h using hw
  exact ⟨w, h⟩

lemma local_upper (h1 : H1) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), IsKCritical G 6 →
      (G.edgeSet.ncard : ℝ) ≤ (1/4 + ε) * (n : ℝ)^2 := by
  classical
  let δ := ε / 100000
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := h1 δ hd
  refine ⟨N+1, ?_⟩
  intro m hm H hH
  by_contra! h
  obtain ⟨T, hsize, ht⟩ := many_triangles H he (by omega) h
  obtain ⟨w, hw⟩ := deletion_palette H hH
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hH.1.1.le
  let label := fun t : (Fin m × Fin m) × Fin m =>
    (c t.1.1, c t.1.2, c t.2, w t.1.1 t.1.2 t.2, w t.1.1 t.2 t.1.2, w t.1.2 t.2 t.1.1)
  have hbig : (↑(Fintype.card (Fin 6 × Fin 6 × Fin 6 × Fin 5 × Fin 5 × Fin 5)) : ℝ) *
      (3 * (δ * m) * Fintype.card (Fin m × Fin m)) < T.card := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    unfold δ
    linarith [mul_nonneg he.le (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3)]
  obtain ⟨val, hv⟩ := big_cell T label _ hbig
  obtain ⟨U, hu, hu', hmin⟩ := trim_three Prod.fst
    (fun t : (Fin m × Fin m) × Fin m => (t.1.1,t.2))
    (fun t : (Fin m × Fin m) × Fin m => (t.1.2,t.2))
    _ (by positivity : 0 ≤ δ * (m : ℝ)) hv
  have hpart : U ⊆ T := hu.trans (filter_subset _ _)
  have hadj : ∀ t ∈ U, H.Adj t.1.1 t.1.2 ∧ H.Adj t.1.1 t.2 ∧ H.Adj t.1.2 t.2 := by
    intro t htu
    obtain ⟨hxy, hxz, hyz, _⟩ := ht t (hpart htu)
    exact ⟨hxy, hxz, hyz⟩
  have hmono : ∀ t ∈ U, ∀ u ∈ U, label t = label u :=
    fun _ ht' _ hu' => (mem_filter.mp (hu ht')).2.trans (mem_filter.mp (hu hu')).2.symm
  obtain ⟨t, htu, hsmall⟩ := hN m (by omega) H hH c w (fun _ _ hxy => c.valid hxy)
    hw U hu' hadj hmono hmin
  have hheavy := (ht t (hpart htu)).2.2.2
  exact (not_lt.mpr (hsmall.trans (mul_le_mul_of_nonneg_right
    (by unfold δ; linarith : 1 + δ ≤ 1 + ε) (Nat.cast_nonneg m)))) hheavy

end Graph


lemma max_upper (h1 : H1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (f 6 n : ℝ) ≤ (1/4 + ε) * (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := local_upper h1 he
  filter_upwards [eventually_ge_atTop N] with n hn
  let S := {m : ℕ | ∃ G : SimpleGraph (Fin n), IsKCritical G 6 ∧ G.edgeSet.ncard = m}
  change (sSup S : ℕ) ≤ (1/4 + ε) * (n : ℝ)^2
  by_cases h : S.Nonempty
  · have hbd : BddAbove S := by
      refine ⟨Nat.card (Sym2 (Fin n)), ?_⟩
      rintro m ⟨G, _, rfl⟩
      exact Set.ncard_le_card _
    obtain ⟨G, hG, heq⟩ := Nat.sSup_mem h hbd
    rw [← heq]
    exact hN n hn G hG
  · rw [Set.not_nonempty_iff_eq_empty.mp h, csSup_empty]
    change (↑(0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    positivity

theorem main : H1 → H2 → type_of% @Erdos917.erdos_917.parts.ii := by
  intro h1 h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (82 / c)
  filter_upwards [eventually_ge_atTop 40, eventually_ge_atTop M,
    max_upper h1 (show 0 < c / 4 by positivity)] with n hn hnM hu
  have hnl : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hcn : 82 < (n : ℝ) * c :=
    (div_lt_iff₀ hc).mp (hM.trans_le (Nat.cast_le.mpr hnM))
  have hl := h2 n hn
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^2 / 4), abs_le]
  constructor <;> linarith [mul_lt_mul_of_pos_left hcn (show (0 : ℝ) < n by linarith)]

end OMA.R_Erdos917_erdos_917_parts_ii_R3

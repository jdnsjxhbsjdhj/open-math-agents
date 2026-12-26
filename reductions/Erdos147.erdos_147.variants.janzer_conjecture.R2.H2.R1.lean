import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R2

/-! A cycle of disjoint ordered matchings gives a regular graph of odd degree. -/

open SimpleGraph Finset Filter Asymptotics
open scoped Classical

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1
open OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2

theorem bool_degree (b : Bool) : (⊤ : SimpleGraph Bool).degree b = 1 := by
  have hn : (⊤ : SimpleGraph Bool).neighborFinset b = {(!b)} := by
    ext c
    rw [mem_neighborFinset, mem_singleton, top_adj]
    cases b <;> cases c <;> decide
  rw [← card_neighborFinset_eq_degree, hn, card_singleton]

-- Prune by a different degree threshold at each vertex. An aggregate
-- estimate suffices, even if some vertices initially have no neighbors.
theorem cycle_of_total {E : Type} [Fintype E] (S : Finset E) (Q R : E → E → Prop)
    (hQ : ∀ ⦃x y⦄, Q x y → Q y x) (hirr : ∀ x, ¬ Q x x)
    (hR : ∀ ⦃x y⦄, R x y → R y x) (b : E → ℝ)
    (hb : ∀ x ∈ S, 0 < b x)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, ((S.filter fun z => Q x z ∧ R y z).card : ℝ) ≤ b x)
    (D : ℝ) (hD : 0 < D)
    (htot : 2 * ∑ x ∈ S, D * b x < ∑ x ∈ S, ((S.filter (Q x)).card : ℝ))
    (k : ℕ) (hsmall : (S.card : ℝ) * (4 * ((k + 2 : ℕ) : ℝ) ^ 3 * D⁻¹) ^ (k + 2) < 1) :
    let L := ((k + 1) + (k + 1)) + 2
    ∃ f : Fin L → E, (∀ i, f i ∈ S) ∧
      (∀ i j, (cycleGraph L).Adj i j → Q (f i) (f j)) ∧
      ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  intro L
  obtain ⟨T, hTS, hne, hdeg⟩ :=
    exists_degree_core S Q (fun x => D * b x) hQ hirr htot
  let A : SimpleGraph T :=
    { Adj := fun x y => Q x.val y.val
      symm.symm := fun _ _ h => hQ h
      loopless.irrefl := fun x h => hirr x.val h }
  have hn : Nonempty T := hne.to_subtype
  have counts (x : T) (P : E → Prop) :
      ((A.neighborFinset x).filter fun z => P z.val).card =
        (T.filter fun z => Q x.val z ∧ P z).card := by
    rw [← card_map (Function.Embedding.subtype (fun z => z ∈ T))]
    congr 1
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      obtain ⟨ha, hp⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨y.property, (mem_neighborFinset A x y).mp ha, hp⟩
    · intro hz
      obtain ⟨ht, ha, hp⟩ := mem_filter.mp hz
      let y : T := ⟨z, ht⟩
      exact mem_map.mpr ⟨y, mem_filter.mpr ⟨(mem_neighborFinset A x y).mpr ha, hp⟩, rfl⟩
  have low (x : T) : D * b x.val ≤ (A.degree x : ℝ) := by
    have e : A.degree x = (T.filter (Q x.val)).card := by
      simpa [card_neighborFinset_eq_degree] using counts x (fun _ => True)
    rw [e]
    exact hdeg x.val x.property
  have pos (x : T) : 0 < A.degree x := by
    exact_mod_cast (mul_pos hD (hb _ (hTS x.property))).trans_le (low x)
  let C (u w : T) := R u.val w.val
  have loc (u v : T) : (((A.neighborFinset v).filter (C u)).card : ℝ) ≤ D⁻¹ * A.degree v := by
    rw [show ((A.neighborFinset v).filter (C u)).card =
      (T.filter fun z => Q v.val z ∧ R u.val z).card from counts v (R u.val)]
    have hm := card_le_card (filter_subset_filter (fun z => Q v.val z ∧ R u.val z) hTS)
    refine (Nat.cast_le.mpr hm).trans ((hcap _ (hTS v.property) _ (hTS u.property)).trans ?_)
    exact (le_inv_mul_iff₀ hD).mpr (low v)
  have hc : (Fintype.card T : ℝ) ≤ S.card := by
    rw [Fintype.card_coe]
    exact Nat.cast_le.mpr (card_le_card hTS)
  obtain ⟨f, hf⟩ := conflict_free_cycle_of_ratio A pos C (fun {_ _} h => hR h)
    D⁻¹ (by positivity) loc k ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_lt hsmall)
  exact ⟨fun i => (f i).val, fun i => hTS (f i).property, fun _ _ h => f.map_adj h, hf⟩

-- Each position contributes t matching edges. The two layers of the
-- Cartesian product use the two complete bipartite graphs between positions.
theorem prism_copy {L t : ℕ} {V : Type} (G : SimpleGraph V)
    (x : Fin L → (Fin t × Bool) → V)
    (hi : ∀ w, Function.Injective (x w))
    (hp : ∀ w i, G.Adj (x w (i, false)) (x w (i, true)))
    (hs : ∀ u v, (cycleGraph L).Adj u v → ∀ i j b, G.Adj (x u (i,b)) (x v (j,b)))
    (disj : ∀ i j, i ≠ j → ¬ (Set.range (x i) ∩ Set.range (x j)).Nonempty) :
    (SimpleGraph.comap (Prod.fst : Fin L × Fin t → Fin L) (cycleGraph L)).boxProd
      (⊤ : SimpleGraph Bool) ⊑ G := by
  refine ⟨⟨⟨fun v => x v.1.1 (v.1.2,v.2), ?_⟩, ?_⟩⟩
  · rintro ⟨⟨i,u⟩,b⟩ ⟨⟨j,v⟩,c⟩ h
    rcases boxProd_adj.mp h with ⟨hij,hbc⟩ | ⟨hbc,hij⟩
    · change b = c at hbc
      subst c
      exact hs i j hij u v b
    · change (i,u) = (j,v) at hij
      cases hij
      change b ≠ c at hbc
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact hp _ _
      · exact (hp _ _).symm
      · exact (hbc rfl).elim
  · rintro ⟨⟨i,u⟩,b⟩ ⟨⟨j,v⟩,c⟩ h
    change x i (u,b) = x j (v,c) at h
    have e : i = j := by
      by_contra ne
      exact disj i j ne ⟨_, ⟨(u,b),h⟩, ⟨(v,c),rfl⟩⟩
    subst j
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hi _ h)
    rfl

theorem product_witness {U : Type} [Fintype U] [Nonempty U] (B : SimpleGraph U)
    (d : ℕ) (hB : B.IsRegularOfDegree d) (g : ℕ → ℝ)
    (hb : (fun n : ℕ => (extremalNumber n (B.boxProd (⊤ : SimpleGraph Bool)) : ℝ))
      =O[atTop] g) :
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree (d + 1) ∧
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] g := by
  obtain ⟨P,hP⟩ : ∃ P : SimpleGraph (U × Bool),
      P = B.boxProd (⊤ : SimpleGraph Bool) := ⟨_,rfl⟩
  rw [← hP] at hb
  refine regular_witness_on_fin P _ ?_ g hb
  intro v
  subst P
  rw [degree_boxProd, hB v.1, bool_degree]

theorem prism_witness (L t : ℕ) (hl : 3 ≤ L) (ht : 0 < t) (g : ℕ → ℝ)
    (hb : (fun n : ℕ => (extremalNumber n
      ((SimpleGraph.comap (Prod.fst : Fin L × Fin t → Fin L) (cycleGraph L)).boxProd
        (⊤ : SimpleGraph Bool)) : ℝ)) =O[atTop] g) :
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree (2 * t + 1) ∧
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] g := by
  obtain ⟨B,hB⟩ : ∃ B : SimpleGraph (Fin L × Fin t),
      B = SimpleGraph.comap (Prod.fst : Fin L × Fin t → Fin L) (cycleGraph L) := ⟨_, rfl⟩
  rw [← hB] at hb
  have hne : Nonempty (Fin L × Fin t) := ⟨(⟨0, by omega⟩, ⟨0, ht⟩)⟩
  refine product_witness B _ ?_ g hb
  intro v
  subst B
  calc
    _ = (cycleGraph L).degree v.1 * t := by
      convert degree_independentBlowup (cycleGraph L) t v using 2
      all_goals (try (congr 1; exact Subsingleton.elim _ _))
    _ = _ := by rw [cycle_degree_const hl]

theorem threshold {U : Type} (P : SimpleGraph U) {C a : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hf : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), N ≤ Fintype.card V →
      (∀ v, C * (Fintype.card V : ℝ) ^ a < (G.degree v : ℝ)) → P ⊑ G) :
    (fun n : ℕ => (extremalNumber n P : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (a + 1) := by
  apply extremal_of_degree_threshold P ha (show 0 ≤ C + (N : ℝ) by positivity)
  intro V _ _ G hd
  have hm : N ≤ Fintype.card V := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have hp : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    have hv : (G.degree v : ℝ) < Fintype.card V := by exact_mod_cast G.degree_lt_card_verts v
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_rpow hp ha) (show 0 ≤ C + (N : ℝ) by positivity)
    exact_mod_cast (show (N : ℝ) ≤ Fintype.card V by linarith [hd v])
  apply hf V G hm
  intro v
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg N))
    (by positivity)).trans_lt (hd v)

-- Choose a single walk length that absorbs polynomially many states.
def H1 : Prop := ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ k N : ℕ, ∀ m : ℕ, N ≤ m →
    ((m ^ d : ℕ) : ℝ) * (4 * ((k + 2 : ℕ) : ℝ) ^ 3 * ((m : ℝ) ^ δ)⁻¹) ^ (k + 2) < 1

-- S is a family of ordered matchings. A selects compatible pairs.
-- For each x, b x bounds the number of partners meeting any one matching.
-- Only the sum of these bounds is compared with the total pair count.
def H2 : Prop := ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    ε ≤ 2 / (((2 * t + 1 : ℕ) : ℝ) * (((2 * t + 1 : ℕ) : ℝ) + 1)) →
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ v, C * (Fintype.card V : ℝ) ^ (1 - 2 / ((2 * t + 1 : ℕ) : ℝ) + ε) <
      (G.degree v : ℝ)) →
    ∃ (S : Finset ((Fin t × Bool) → V)) (A : SimpleGraph ((Fin t × Bool) → V))
      (b : ((Fin t × Bool) → V) → ℝ),
      (∀ x ∈ S, Function.Injective x) ∧
      (∀ x ∈ S, ∀ i, G.Adj (x (i, false)) (x (i, true))) ∧
      (∀ x ∈ S, ∀ y ∈ S, A.Adj x y → ∀ i j c, G.Adj (x (i,c)) (y (j,c))) ∧
      (∀ x ∈ S, 0 < b x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ((S.filter fun z => A.Adj x z ∧
        (Set.range y ∩ Set.range z).Nonempty).card : ℝ) ≤ b x) ∧
      2 * ∑ x ∈ S, (Fintype.card V : ℝ) ^ δ * b x <
        ∑ x ∈ S, ((S.filter (A.Adj x)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2.H2 := by
  intro scales core t ht ε hε he
  obtain ⟨δ,C,hδ,hC,hcore⟩ := core t ht ε hε he
  obtain ⟨k,N,hN⟩ := scales (2*t) δ hδ
  let L := ((k + 1) + (k + 1)) + 2
  have hl : 3 ≤ L := by unfold L; omega
  refine prism_witness L t hl (by omega) _ ?_
  let B := SimpleGraph.comap (Prod.fst : Fin L × Fin t → Fin L) (cycleGraph L)
  let P := B.boxProd (⊤ : SimpleGraph Bool)
  let a := 1 - 2 / ((2*t+1 : ℕ) : ℝ) + ε
  have ha : 0 ≤ a := by
    have hr : (2 : ℝ) ≤ ((2*t+1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2*t+1 by omega)
    have h := (div_le_one (by positivity : (0 : ℝ) < ((2*t+1 : ℕ) : ℝ))).2 hr
    unfold a
    linarith
  rw [show 2 - 2 / ((2*t+1 : ℕ) : ℝ) + ε = a + 1 by unfold a; ring]
  refine threshold P (N := N) ha hC ?_
  intro V _ _ G hm hd
  obtain ⟨S,A,b,hi,hp,hs,hb,hcap,htot⟩ := hcore V G hd
  have hc : S.card ≤ Fintype.card V ^ (2 * t) := by
    refine (card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm t 2]
  have hmpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  let R (y z : (Fin t × Bool) → V) := (Set.range y ∩ Set.range z).Nonempty
  have hr : ∀ ⦃y z⦄, R y z → R z y := by
    rintro y z ⟨v,hv,hw⟩
    exact ⟨v,hw,hv⟩
  obtain ⟨x,hx,hq,hdj⟩ := cycle_of_total S A.Adj R (fun {_ _} h => h.symm)
    (fun _ h => A.irrefl h) hr b hb hcap ((Fintype.card V : ℝ) ^ δ)
    (by positivity) htot k
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_lt (hN _ hm))
  exact prism_copy G x (fun i => hi _ (hx i)) (fun i => hp _ (hx i))
    (fun i j h => hs _ (hx i) _ (hx j) (hq i j h)) hdj

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R2_H2_R1

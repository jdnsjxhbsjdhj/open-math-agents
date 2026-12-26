import OMAReductions.R_Erdos1083_erdos_1083_R1

/-!
# Distinct distances via interpolation and sampling on the product graph

Based on Section 2 of OpenAI, *The higher-dimensional Erdős distinct-distances
conjecture* (September 2026), especially Propositions 2.3 and 2.6.

Write A = n^(2/d). The two geometric inputs concern homogeneous interpolation
in the directions of selected edges and the propagation of vanishing from
a sample of pair flats. The latter is stated as a cardinality inequality.
It has no small-distance assumption. We construct the required ordinary
polynomial separators directly from the radii in the distance set.

The sampling input only asks for good coverage *outside* the sample.
This allows one to add poorly covered vertices to an initial random sample.
We prove the passage from collisions to a dense product graph, the pruning
bound, and the absorption of constants into n^ε.
-/

namespace OMA.R_Erdos1083_erdos_1083_R1_H2_R3

open Finset Filter
open scoped EuclideanGeometry Classical

/-- Finite sampling with alteration. Select independently with probability
1/(2C), then add every vertex with at most t selected neighbors. Each neighbor
count has mean μ > 2t and variance at most μ, so the failure probability is
at most 4/μ < 1/(2C). The expected final size is strictly below |W|/C. -/
def H1 : Prop :=
  ∀ (α : Type) (W : Finset α) (R : α → α → Prop) (C : ℕ) (t : ℝ),
    W.Nonempty → 0 < C → 4 * (C : ℝ) ≤ t →
    (∀ v ∈ W, 4 * (C : ℝ) * t < ((W.filter (R v)).card : ℝ)) →
    ∃ U : Finset α, U ⊆ W ∧ C * U.card < W.card ∧
      ∀ v ∈ W, v ∉ U → t < ((U.filter (R v)).card : ℝ)

/-- Direction selection. In the few-distance regime a positive fraction of
the ordered edges can be kept symmetrically, with homogeneous separators for
the displacements at each vertex (Proposition 2.3). -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset (ℝ^d), P.card = n →
      (distinctDistances P : ℝ) < (n : ℝ) ^ (2 / (d : ℝ) - ε) →
      ∃ E : Finset ((ℝ^d) × (ℝ^d)), E ⊆ P.offDiag ∧ n ^ 2 ≤ k * E.card ∧
        (∀ x y : ℝ^d, (x, y) ∈ E → (y, x) ∈ E) ∧
        ∀ x y : ℝ^d, (x, y) ∈ E →
          ∃ f : MvPolynomial (Fin d) ℝ, f.IsHomogeneous ⌊(n : ℝ) ^ (2 / (d : ℝ))⌋₊ ∧
            MvPolynomial.eval (y - x).ofLp f ≠ 0 ∧
            ∀ z : ℝ^d, (x, z) ∈ E → z ≠ y → MvPolynomial.eval (z - x).ofLp f = 0

/-- Deterministic incidence input for d ≥ 4. The vertices are point pairs.
If every unsampled pair has more than C n²/A equal-length neighbors in U,
then U has positive density in W. In the pair-flat model the local
concentration bound (Lemma 2.5) propagates vanishing on U to all of W.
The global rank lower bound (2.9) then forces the asserted size of U. -/
def H3 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset (ℝ^d), P.card = n →
    (∀ x ∈ P, ∃ f : MvPolynomial (Fin d) ℝ,
      (f.totalDegree : ℝ) ≤ 2 * (n : ℝ) ^ (2 / (d : ℝ)) ∧
      MvPolynomial.eval x.ofLp f ≠ 0 ∧
      ∀ y ∈ P, y ≠ x → MvPolynomial.eval y.ofLp f = 0) →
    ∀ E : Finset ((ℝ^d) × (ℝ^d)), E ⊆ P.offDiag →
    (∀ x y : ℝ^d, (x, y) ∈ E →
      ∃ f : MvPolynomial (Fin d) ℝ, f.IsHomogeneous ⌊(n : ℝ) ^ (2 / (d : ℝ))⌋₊ ∧
        MvPolynomial.eval (y - x).ofLp f ≠ 0 ∧
        ∀ z : ℝ^d, (x, z) ∈ E → z ≠ y → MvPolynomial.eval (z - x).ofLp f = 0) →
    ∀ W ⊆ P ×ˢ P, ∀ U ⊆ W,
      (∀ v ∈ W, v ∉ U →
        (C : ℝ) * (n : ℝ) ^ 2 / (n : ℝ) ^ (2 / (d : ℝ)) <
          ((U.filter fun w => (v.1, w.1) ∈ E ∧ (v.2, w.2) ∈ E ∧
            dist v.1 w.1 = dist v.2 w.2).card : ℝ)) →
      W.card ≤ C * U.card

open MvPolynomial in
/-- A product over the distinct positive radii isolates a prescribed point. -/
lemma point_separator (d : ℕ) (P : Finset (ℝ^d)) (x : ℝ^d) (hx : x ∈ P) :
    ∃ f : MvPolynomial (Fin d) ℝ, f.totalDegree ≤ 2 * distinctDistances P ∧
      eval x.ofLp f ≠ 0 ∧ ∀ y ∈ P, y ≠ x → eval y.ofLp f = 0 := by
  let q : MvPolynomial (Fin d) ℝ := ∑ i : Fin d, (X i - C (x.ofLp i)) ^ 2
  have hq : q.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_pow _ _).trans ?_
    have h := totalDegree_sub (X i) (C (x.ofLp i))
    rw [totalDegree_X, totalDegree_C] at h
    omega
  have heval (y : ℝ^d) : eval y.ofLp q = dist y x ^ 2 := by
    simp [q, EuclideanSpace.dist_sq_eq, Real.dist_eq]
  refine ⟨∏ r ∈ distanceSet P, (q - C (r ^ 2)), ?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ distanceSet P, 2 := by
        apply sum_le_sum
        intro r _
        exact (totalDegree_sub _ _).trans (max_le hq (by rw [totalDegree_C]; decide))
      _ = 2 * distinctDistances P := by simp [distinctDistances, mul_comm]
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro r hr
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hr
    have hne : dist a b ≠ 0 := dist_ne_zero.mpr (mem_offDiag.mp hab).2.2
    simp [heval, hne]
  · intro y hy hyx
    rw [map_prod]
    have hr : dist y x ∈ distanceSet P :=
      mem_image.mpr ⟨(y, x), mem_offDiag.mpr ⟨hy, hx, hyx⟩, rfl⟩
    exact prod_eq_zero hr (by simp [heval])

/-- Delete a low degree vertex and charge the two orientations of its
incident edges to it. The bound on all induced subgraphs permits iteration. -/
lemma pruning {α : Type} (R : α → α → Prop) (hs : ∀ ⦃v w : α⦄, R v w → R w v)
    (B : ℝ) (V : Finset α)
    (hdeg : ∀ W ⊆ V, W.Nonempty → ∃ v ∈ W, ((W.filter (R v)).card : ℝ) ≤ B) :
    (((V ×ˢ V).filter fun e => R e.1 e.2).card : ℝ) ≤ 2 * V.card * B := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hV
    · simp
    obtain ⟨v, hv, hd⟩ := hdeg V (Subset.refl _) hV
    let W := V.erase v
    let N := V.filter (R v)
    have hW : W ⊂ V := erase_ssubset hv
    have hi := ih W hW (fun S hS => hdeg S (hS.trans hW.1))
    have hsub : ((V ×ˢ V).filter fun e => R e.1 e.2) ⊆
        ((W ×ˢ W).filter fun e => R e.1 e.2) ∪ (({v} ×ˢ N) ∪ (N ×ˢ {v})) := by
      rintro ⟨a,b⟩ hab
      obtain ⟨hab', hr⟩ := mem_filter.mp hab
      obtain ⟨ha, hb⟩ := mem_product.mp hab'
      change R a b at hr
      by_cases hav : a = v
      · subst a
        exact mem_union_right _ (mem_union_left _ (mem_product.mpr
          ⟨mem_singleton_self _, mem_filter.mpr ⟨hb, hr⟩⟩))
      by_cases hbv : b = v
      · subst b
        exact mem_union_right _ (mem_union_right _ (mem_product.mpr
          ⟨mem_filter.mpr ⟨ha, hs hr⟩, mem_singleton_self _⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_erase.mpr ⟨hav, ha⟩, mem_erase.mpr ⟨hbv, hb⟩⟩, hr⟩)
    have hcount := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    simp only [card_product, card_singleton, one_mul, mul_one] at hcount
    have hsize : (V.card : ℝ) = W.card + 1 := by exact_mod_cast (card_erase_add_one hv).symm
    change (N.card : ℝ) ≤ B at hd
    rw [hsize]
    have hreal : (((V ×ˢ V).filter fun e => R e.1 e.2).card : ℝ) ≤
        (((W ×ˢ W).filter fun e => R e.1 e.2).card : ℝ) + (N.card + (N.card : ℝ)) := by
      exact_mod_cast hcount
    linarith

/-- If every neighborhood-covering sample must be large, the entire graph
has few ordered edges. -/
lemma sample_bound (hsample : H1) {α : Type} (R : α → α → Prop) (hs : ∀ ⦃v w : α⦄, R v w → R w v)
    (V : Finset α) (C : ℕ) (hC : 0 < C) (t : ℝ) (ht : 4 * (C : ℝ) ≤ t)
    (hcover : ∀ W ⊆ V, ∀ U ⊆ W,
      (∀ v ∈ W, v ∉ U → t < ((U.filter (R v)).card : ℝ)) → W.card ≤ C * U.card) :
    (((V ×ˢ V).filter fun e => R e.1 e.2).card : ℝ) ≤
      2 * V.card * (4 * (C : ℝ) * t) := by
  apply pruning R hs
  intro W hW hne
  by_contra! h
  obtain ⟨U, hu, hsmall, hgood⟩ := hsample α W R C t hne hC ht h
  exact (not_lt_of_ge (hcover W hW U hu hgood)) hsmall

/-- Equal distances on selected edges give edges on P × P by
((a,b),(c,d)) ↦ ((a,c),(b,d)). Cauchy–Schwarz counts these collisions. -/
lemma collisions {X : Type} [MetricSpace X] (P : Finset X) (E : Finset (X × X))
    (hE : E ⊆ P.offDiag) (R : X × X → X × X → Prop)
    (hR : ∀ v w, R v w ↔ (v.1, w.1) ∈ E ∧ (v.2, w.2) ∈ E ∧
      dist v.1 w.1 = dist v.2 w.2) :
    E.card ^ 2 ≤ distinctDistances P *
      (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun e => R e.1 e.2).card := by
  let f : X × X → ℝ := fun e => dist e.1 e.2
  let T := (E ×ˢ E).filter fun z => f z.1 = f z.2
  have hf : Set.MapsTo f E (distanceSet P) := fun _ ha => mem_image_of_mem _ (hE ha)
  have ht : Set.MapsTo (fun z : (X × X) × (X × X) => f z.1) T (distanceSet P) :=
    fun _ hz => hf (mem_product.mp (mem_filter.mp hz).1).1
  have hsum : T.card = ∑ r ∈ distanceSet P, (E.filter fun a => f a = r).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise ht]
    apply sum_congr rfl
    intro r _
    rw [sq, ← card_product]
    congr 1
    ext z
    simp only [T, mem_filter, mem_product]
    grind
  calc
    E.card ^ 2 ≤ distinctDistances P * T.card := by
      rw [hsum, card_eq_sum_card_fiberwise hf]
      simpa [distinctDistances] using sum_mul_sq_le_sq_mul_sq (R := ℕ) (distanceSet P)
        (fun _ => 1) (fun r => (E.filter fun a => f a = r).card)
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply card_le_card_of_injOn (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hz
        obtain ⟨hz', heq⟩ := mem_filter.mp hz
        obtain ⟨hab, hcd⟩ := mem_product.mp hz'
        obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (hE hab)
        obtain ⟨hc,hd,_⟩ := mem_offDiag.mp (hE hcd)
        exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_product.mpr ⟨ha,hc⟩, mem_product.mpr ⟨hb,hd⟩⟩, (hR _ _).mpr ⟨hab,hcd,heq⟩⟩
      · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ _ ⟨⟨a',b'⟩,⟨c',d'⟩⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        tauto

/-- Cancel the fourth power coming from the two copies of the dense edge set. -/
lemma cancel_fourth (n A D k C e : ℝ) (hn : 0 < n) (hA : 0 < A)
    (hdense : n ^ 2 ≤ k * e)
    (hcoll : e ^ 2 ≤ D * (2 * (n * n) * (4 * C * (C * n ^ 2 / A)))) :
    A ≤ 8 * C ^ 2 * k ^ 2 * D := by
  apply le_of_mul_le_mul_right _ (show 0 < n ^ 4 / A by positivity)
  calc
    A * (n ^ 4 / A) = (n ^ 2) ^ 2 := by field_simp
    _ ≤ (k * e) ^ 2 := pow_le_pow_left₀ (sq_nonneg n) hdense _
    _ = k ^ 2 * e ^ 2 := mul_pow _ _ _
    _ ≤ k ^ 2 * (D * (2 * (n * n) * (4 * C * (C * n ^ 2 / A)))) :=
      mul_le_mul_of_nonneg_left hcoll (sq_nonneg k)
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1083_erdos_1083_R1.H2 := by
  intro hsample hselect hinc d hd ε hε
  let : NeZero d := ⟨by omega⟩
  obtain ⟨k, hk, hsel⟩ := hselect d hd ε hε
  obtain ⟨C, hC, hi⟩ := hinc d hd
  have grow : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [hsel, hi, eventually_ge_atTop 4,
    grow.eventually_ge_atTop (8 * (C : ℝ) ^ 2 * (k : ℝ) ^ 2)] with n hseln hin hn hbig
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (ℝ^d) n
  have hne : {m : ℕ | ∃ P : Finset (ℝ^d), P.card = n ∧ distinctDistances P = m}.Nonempty :=
    ⟨distinctDistances S, S, hS, rfl⟩
  obtain ⟨P, hP, hmin⟩ := Nat.sInf_mem hne
  change distinctDistances P = minimalDistinctDistances (ℝ^d) n at hmin
  rw [← hmin]
  by_contra! hbad
  obtain ⟨E, hE, hdense, hsym, hdir⟩ := hseln P hP hbad
  let A := (n : ℝ) ^ (2 / (d : ℝ))
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hA : 0 < A := Real.rpow_pos_of_pos hn0 _
  have hAn : A ≤ n := by
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.rpow_le_self_of_one_le hn1 ((div_le_iff₀ (by linarith : (0 : ℝ) < d)).mpr
      (by linarith))
  have hDA : (distinctDistances P : ℝ) ≤ A :=
    hbad.le.trans (Real.rpow_le_rpow_of_exponent_le hn1 (sub_le_self _ hε.le))
  have hsep : ∀ x ∈ P, ∃ f : MvPolynomial (Fin d) ℝ,
      (f.totalDegree : ℝ) ≤ 2 * A ∧ MvPolynomial.eval x.ofLp f ≠ 0 ∧
      ∀ y ∈ P, y ≠ x → MvPolynomial.eval y.ofLp f = 0 := by
    intro x hx
    obtain ⟨f, hf, hx', hy⟩ := point_separator d P x hx
    refine ⟨f, ?_, hx', hy⟩
    exact le_trans (by exact_mod_cast hf : (f.totalDegree : ℝ) ≤ 2 * (distinctDistances P : ℝ))
      (by gcongr)
  let R := fun v w : (ℝ^d) × (ℝ^d) =>
    (v.1, w.1) ∈ E ∧ (v.2, w.2) ∈ E ∧ dist v.1 w.1 = dist v.2 w.2
  have hs : ∀ ⦃v w⦄, R v w → R w v := by
    rintro v w ⟨h₁,h₂,h₃⟩
    exact ⟨hsym _ _ h₁, hsym _ _ h₂, by rw [dist_comm, h₃, dist_comm]⟩
  let t := (C : ℝ) * (n : ℝ) ^ 2 / A
  have ht : 4 * (C : ℝ) ≤ t := by
    apply (le_div_iff₀ hA).mpr
    calc
      _ = (C : ℝ) * (4 * A) := by ring
      _ ≤ (C : ℝ) * ((n : ℝ) * n) := by gcongr
      _ = _ := by rw [sq]
  have hupper := sample_bound hsample R hs (P ×ˢ P) C hC t ht (by
    intro W hW U hU hu
    apply hin P hP hsep E hE hdir W hW U hU
    intro v hv hv'
    convert hu v hv hv' using 1
    congr 2
    ext w
    simp only [mem_filter, R])
  rw [card_product, hP, Nat.cast_mul] at hupper
  have hlower := collisions P E hE R (fun _ _ => Iff.rfl)
  have henergy : (E.card : ℝ) ^ 2 ≤ (distinctDistances P : ℝ) *
      (2 * ((n : ℝ) * n) * (4 * (C : ℝ) * t)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg _))
    exact_mod_cast hlower
  have hbound := cancel_fourth n A (distinctDistances P) k C E.card hn0 hA
    (by exact_mod_cast hdense) henergy
  rw [Real.rpow_sub hn0] at hbad
  have hlt := (lt_div_iff₀ (Real.rpow_pos_of_pos hn0 ε)).mp hbad
  exact (not_lt_of_ge (hbound.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg _)))) hlt

end OMA.R_Erdos1083_erdos_1083_R1_H2_R3

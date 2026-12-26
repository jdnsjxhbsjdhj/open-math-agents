import OMAReductions.R_arxiv_1809_08324_R1_H1_R1_H2_R1

-- Step arxiv-1809.08324.R1.H1.R1.H2.R1.H1
-- Credit: @sturdy4days
-- Source: Paul Seymour and Sophie Spirkl, Short directed cycles in bipartite digraphs,
-- https://arxiv.org/html/1809.08324v2, Theorem 7.1 and Lemmas 4.1 and 5.1.

/-!
# Directed cycles of length at most six when the two fractions sum to more than one half

Thin the rows to constant sizes and choose the names of the parts so
that every vertex of B sends arcs to more than a quarter of A. The
weighted count of Lemma 5.1 produces a center in B that more than half
of A can reach in one or three steps.

The local counts below apply to the two-step graph through a subset of A.
Two expansions give the factors 5/2 and 7/4. The second factor gives a
vertex of A with many incoming arcs. From there, the first factor forces
large distance layers, and the four-cycle theorem from R1 applies to
the subgraph spanned by the first four layers.
-/

namespace StrictGirth
open Finset
open scoped Classical

variable {A B : Type}

/-- The directed bipartite relation has no alternating closed walks
of lengths two, four or six. -/
private structure Safe (R : A → Finset B) (S : B → Finset A) : Prop where
  no2 : ∀ {u v}, v ∈ R u → u ∈ S v → False
  no4 : ∀ {u v w z}, v ∈ R u → w ∈ S v → z ∈ R w → u ∈ S z → False
  no6 : ∀ {u v w z x y}, v ∈ R u → w ∈ S v → z ∈ R w → x ∈ S z →
          y ∈ R x → u ∈ S y → False

private noncomputable def front (R : A → Finset B) (S : B → Finset A) (u : A) : Finset B :=
  R u ∪ ((R u).biUnion S).biUnion R

private noncomputable def past [Fintype A] (R : A → Finset B) (S : B → Finset A) (v : B) : Finset A :=
  univ.filter fun u => v ∈ front R S u

namespace GirthWeights

private theorem exchange (U : Finset A) (V : Finset B) (F : A → Finset B)
    (inside : ∀ x ∈ U, F x ⊆ V) (w : B → ℕ) :
    (∑ x ∈ U, ∑ y ∈ F x, w y) =
      ∑ y ∈ V, (U.filter fun x => y ∈ F x).card * w y := by
  calc
    _ = ∑ x ∈ U, ∑ y ∈ V, if y ∈ F x then w y else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter]
      have he : V.filter (fun y => y ∈ F x) = F x := by
        ext y
        exact mem_filter.trans ⟨And.right, fun hy => ⟨inside x hx hy, hy⟩⟩
      rw [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]

private theorem tally (U : Finset A) (V : Finset B) (F : A → Finset B)
    (inside : ∀ x ∈ U, F x ⊆ V) :
    (∑ x ∈ U, (F x).card) = ∑ y ∈ V, (U.filter fun x => y ∈ F x).card := by
  simpa using exchange U V F inside (fun _ => 1)

/-- The local count in Seymour–Spirkl, Lemma 5.1. For each vertex reached
in two steps, every incoming edge from the first layer forbids a reverse
edge. Since its outdegree equals the size of the first layer, at least
that many edges must go to the third layer. -/
private theorem growth [Fintype A] {R : A → Finset B} {S : B → Finset A}
    {a b : ℕ} (h : Safe R S) (da : ∀ v, (S v).card = a)
    (db : ∀ u, (R u).card = b) (u : A) :
    let d := fun v => (univ.filter fun x => v ∈ R x).card
    a * b + (∑ v ∈ R u, d v) ≤ ∑ v ∈ front R S u, d v := by
  let d := fun v => (univ.filter fun x => v ∈ R x).card
  let L := (R u).biUnion S
  let T := front R S u \ R u
  have first : R u ⊆ front R S u := subset_union_left
  have inside : ∀ x ∈ L, R x \ R u ⊆ T := by
    intro x hx v hv
    obtain ⟨hr, hn⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x,hx,hr⟩)), hn⟩
  have hmass : a * b ≤ ∑ v ∈ T, d v := by
    calc
      _ = ∑ v ∈ R u, (S v).card := by simp [da, db, mul_comm]
      _ = ∑ x ∈ L, ((R u).filter fun v => x ∈ S v).card :=
        tally _ _ S fun v hv _ hx => mem_biUnion.mpr ⟨v,hv,hx⟩
      _ ≤ ∑ x ∈ L, (R x \ R u).card := by
        refine sum_le_sum fun x _ => ?_
        have hs : (R u).filter (fun v => x ∈ S v) ⊆ R u \ R x := by
          intro v hv
          obtain ⟨hv, hx⟩ := mem_filter.mp hv
          exact mem_sdiff.mpr ⟨hv, fun he => h.no2 he hx⟩
        exact (card_le_card hs).trans (card_sdiff_le_card_sdiff_iff.mpr (by rw [db, db]))
      _ = ∑ v ∈ T, (L.filter fun x => v ∈ R x \ R u).card :=
        tally L T (fun x => R x \ R u) inside
      _ ≤ _ := by
        refine sum_le_sum fun v _ => card_le_card ?_
        intro x hx
        exact mem_filter.mpr ⟨mem_univ x, (mem_sdiff.mp (mem_filter.mp hx).2).1⟩
  exact (Nat.add_le_add_right hmass _).trans_eq (sum_sdiff first)

end GirthWeights

private theorem weighted [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {R : A → Finset B} {S : B → Finset A} {a b : ℕ}
    (h : Safe R S) (da : ∀ v, (S v).card = a) (db : ∀ u, (R u).card = b)
    (pb : 0 < b)
    (half : Fintype.card A * Fintype.card B < 2 * (a * Fintype.card B + b * Fintype.card A)) :
    ∃ v : B, Fintype.card A < 2 * (past R S v).card := by
  let d := fun v => (univ.filter fun x => v ∈ R x).card
  let m := Fintype.card A
  let n := Fintype.card B
  let c := ∑ v, d v ^ 2
  have allR : ∀ u ∈ univ, R u ⊆ univ := fun _ _ => subset_univ _
  have total : (∑ v, d v) = m * b := by
    have ht := GirthWeights.tally univ univ R allR
    simpa [d, db, m] using ht.symm
  have sqbound : (m * b)^2 ≤ n * c := by
    have ht := sq_sum_le_card_mul_sum_sq (s := univ) (f := d)
    rw [total, card_univ] at ht
    exact ht
  by_contra! contra
  have weak : 2 * (m * (a * b) + c) ≤ m * (m * b) := by
    calc
      _ = 2 * ∑ u, (a * b + ∑ v ∈ R u, d v) := by
        rw [sum_add_distrib, GirthWeights.exchange univ univ R allR d]
        simp [m, c, d, sq]
      _ ≤ 2 * ∑ u, ∑ v ∈ front R S u, d v :=
        Nat.mul_le_mul_left 2 (sum_le_sum fun u _ => GirthWeights.growth h da db u)
      _ = 2 * ∑ v, (past R S v).card * d v := by
        rw [GirthWeights.exchange univ univ (front R S) (fun _ _ => subset_univ _) d]
        rfl
      _ ≤ m * ∑ v, d v := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun v _ => ?_
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (contra v)
      _ = _ := by rw [total]
  have pos : 0 < m * b := Nat.mul_pos Fintype.card_pos pb
  exact (lt_irrefl (m * n * (m * b))) <| calc
    _ < 2 * (a * n + b * m) * (m * b) := Nat.mul_lt_mul_of_pos_right half pos
    _ = 2 * (n * (m * (a * b)) + (m * b)^2) := by ring
    _ ≤ 2 * (n * (m * (a * b)) + n * c) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left sqbound _)
    _ = n * (2 * (m * (a * b) + c)) := by ring
    _ ≤ n * (m * (m * b)) := Nat.mul_le_mul_left n weak
    _ = m * n * (m * b) := by ring

/-- Some vertex has at least as many incoming as outgoing arcs inside L. -/
private theorem gap_balance (D : B → Finset B) {L : Finset B} (hn : L.Nonempty) :
    ∃ x ∈ L, (L ∩ D x).card ≤ (L.filter fun y => x ∈ D y).card := by
  by_contra! hs
  have lt := sum_lt_sum_of_nonempty hn hs
  have eq : (∑ x ∈ L, ∑ y ∈ L, if x ∈ D y then (1 : ℕ) else 0) =
      ∑ y ∈ L, ∑ x ∈ L, if x ∈ D y then (1 : ℕ) else 0 :=
    sum_comm
  simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter] at eq
  exact (ne_of_lt lt) eq

/-- Inside an oriented relation, a set of vertices of outdegree at least b
and all their successors occupy at least b plus half the set size. -/
private theorem gap_expand {D : B → Finset B} {b : ℕ}
    (orient : ∀ {x y}, y ∈ D x → x ∈ D y → False)
    {L W : Finset B} (hn : L.Nonempty) (sub : L ⊆ W)
    (step : ∀ x ∈ L, D x ⊆ W) (deg : ∀ x ∈ L, b ≤ (D x).card) :
    2 * b + L.card ≤ 2 * W.card := by
  obtain ⟨x,hx,hbal⟩ := gap_balance D hn
  let I := L.filter fun y => x ∈ D y
  have dj : Disjoint I (D x) :=
    disjoint_left.mpr fun _ e f => orient f (mem_filter.mp e).2
  have iW : I ⊆ W := (filter_subset _ _).trans sub
  have inc := card_le_card (union_subset iW (step x hx))
  rw [card_union_of_disjoint dj] at inc
  have out := card_le_card (union_subset sub (step x hx))
  have cnt := card_union_add_card_inter L (D x)
  change (L ∩ D x).card ≤ I.card at hbal
  have d := deg x hx
  omega

private theorem gap {R : A → Finset B} {S : B → Finset A} {b : ℕ}
    (h : Safe R S) (db : ∀ u, (R u).card = b) (pb : 0 < b)
    {P : Finset A} {Q : Finset B} (ne : Q.Nonempty)
    (full : ∀ u ∈ P, R u ⊆ Q) (touch : ∀ q ∈ Q, ∃ u ∈ P, u ∈ S q) :
    5 * b ≤ 2 * Q.card ∧
    ∀ u ∈ P, 7 * b ≤ 4 * (Q.filter fun q => u ∉ S q).card := by
  let D (x : B) := (S x ∩ P).biUnion R
  have dQ : ∀ x, D x ⊆ Q := by
    intro x y e
    obtain ⟨u,f,g⟩ := mem_biUnion.mp e
    exact full u (mem_inter.mp f).2 g
  have deg : ∀ x ∈ Q, b ≤ (D x).card := by
    intro x hx
    obtain ⟨u,hu,e⟩ := touch x hx
    rw [← db u]
    exact card_le_card fun _ f => mem_biUnion.mpr ⟨u,mem_inter.mpr ⟨e,hu⟩,f⟩
  have orient : ∀ {x y}, y ∈ D x → x ∈ D y → False := by
    intro x y xy yx
    obtain ⟨u,e,f⟩ := mem_biUnion.mp xy
    obtain ⟨v,g,k⟩ := mem_biUnion.mp yx
    exact h.no4 f (mem_inter.mp g).1 k (mem_inter.mp e).1
  have tri : ∀ {x y z}, y ∈ D x → z ∈ D y → x ∈ D z → False := by
    intro x y z xy yz zx
    obtain ⟨u,e,f⟩ := mem_biUnion.mp xy
    obtain ⟨v,g,k⟩ := mem_biUnion.mp yz
    obtain ⟨w,l,m⟩ := mem_biUnion.mp zx
    exact h.no6 f (mem_inter.mp g).1 k (mem_inter.mp l).1 m (mem_inter.mp e).1
  constructor
  · obtain ⟨x,hx,hbal⟩ := gap_balance D ne
    rw [inter_eq_right.mpr (dQ x)] at hbal
    have dx := deg x hx
    let W := Q.filter fun y => x ∉ D y
    have sub : D x ⊆ W :=
      fun y xy => mem_filter.mpr ⟨dQ x xy,orient xy⟩
    have step : ∀ y ∈ D x, D y ⊆ W :=
      fun y xy _ yz => mem_filter.mpr ⟨dQ y yz,tri xy yz⟩
    have size := gap_expand orient (card_pos.mp (pb.trans_le dx)) sub step
      (fun y hy => deg y (dQ x hy))
    have tot : (Q.filter fun y => x ∈ D y).card + W.card = Q.card :=
      card_filter_add_card_filter_not ..
    omega
  · intro u hu
    let Z := R u ∪ (R u).biUnion D
    let W := Q.filter fun q => u ∉ S q
    have JZ : R u ⊆ Z := subset_union_left
    have neJ : (R u).Nonempty := card_pos.mp ((db u).symm ▸ pb)
    have Jdeg := fun (y : B) (hy : y ∈ R u) => deg y (full u hu hy)
    have first := gap_expand orient neJ JZ
      (fun y hy _ yz => mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨y,hy,yz⟩))) Jdeg
    have jump : ∀ {x y}, u ∈ S x → y ∈ R u → y ∈ D x :=
      fun e f => mem_biUnion.mpr ⟨u,mem_inter.mpr ⟨e,hu⟩,f⟩
    have sub : Z ⊆ W := by
      intro z hz
      rcases mem_union.mp hz with e | e
      · exact mem_filter.mpr ⟨full u hu e,h.no2 e⟩
      obtain ⟨y,hy,yz⟩ := mem_biUnion.mp e
      exact mem_filter.mpr ⟨dQ y yz,fun k => orient yz (jump k hy)⟩
    have step : ∀ z ∈ Z, D z ⊆ W := by
      intro z hz w zw
      refine mem_filter.mpr ⟨dQ z zw,fun k => ?_⟩
      rcases mem_union.mp hz with e | e
      · exact orient zw (jump k e)
      obtain ⟨y,hy,yz⟩ := mem_biUnion.mp e
      exact tri yz zw (jump k hy)
    have second := gap_expand orient (neJ.mono JZ) sub step
      (fun z hz => deg z (mem_filter.mp (sub hz)).1)
    rw [db u] at first
    change 7 * b ≤ 4 * W.card
    omega

-- Restrict the bipartite relation to the two finite subtypes. Cardinalities
-- of filtered rows become the corresponding intersection sizes.
private theorem local_count {X : Type} (P N : Finset X) :
    (univ.filter fun x : P => x.val ∈ N).card = (N ∩ P).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_inter.mpr ⟨(mem_filter.mp hx).2, x.property⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro x hx
    obtain ⟨hx', hx''⟩ := mem_inter.mp hx
    exact ⟨⟨x,hx''⟩, mem_filter.mpr ⟨mem_univ _, hx'⟩, rfl⟩

private theorem local_cycle {R : A → Finset B} {S : B → Finset A}
    (h : Safe R S) {P : Finset A} {Q : Finset B} (np : P.Nonempty) (nq : Q.Nonempty)
    (a b : ℝ) (ap : 0 < a) (bp : 0 < b) (sum : 1 < 2 * a + b)
    (back : ∀ v ∈ Q, a * P.card ≤ ((S v ∩ P).card : ℝ))
    (fwd : ∀ u ∈ P, b * Q.card ≤ ((R u ∩ Q).card : ℝ)) : False := by
  let : Nonempty ↥P := ⟨⟨np.choose,np.choose_spec⟩⟩
  let : Nonempty ↥Q := ⟨⟨nq.choose,nq.choose_spec⟩⟩
  obtain ⟨u,v,w,z,uv,vw,wz,zu⟩ := OMA.R_arxiv_1809_08324_R1.four
    (fun u : P => fun v : Q => v.val ∈ R u.val)
    (fun v : Q => fun u : P => u.val ∈ S v.val) a b ap bp sum
    (fun u => by rw [Fintype.card_coe, local_count]; exact fwd _ u.property)
    (fun v => by rw [Fintype.card_coe, local_count]; exact back _ v.property)
  exact h.no4 uv vw wz zu

-- On the strict branch integrality gives one extra incidence in
-- three times every reverse degree. Keep this margin through division.
private theorem local_four {R : A → Finset B} {S : B → Finset A}
    (h : Safe R S) {P : Finset A} {Q : Finset B} (np : P.Nonempty) (nq : Q.Nonempty)
    (hs : (∀ v ∈ Q, P.card < 3 * (S v ∩ P).card) ∧
          (∀ u ∈ P, Q.card ≤ 3 * (R u ∩ Q).card) ∨
          (∀ v ∈ Q, 2 * P.card ≤ 5 * (S v ∩ P).card) ∧
          (∀ u ∈ P, Q.card ≤ 4 * (R u ∩ Q).card)) : False := by
  rcases hs with ⟨back,fwd⟩ | ⟨back,fwd⟩
  · have pos : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr np
    let a : ℝ := (P.card + 1 : ℝ) / (3 * P.card)
    have strict : 1/3 < a := by
      dsimp [a]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have eq : 3 * (a * P.card) = (P.card : ℝ) + 1 := by
      dsimp [a]
      field_simp
    refine local_cycle h np nq a (1/3) (by linarith) (by norm_num) (by linarith) ?_ ?_
    · intro v hv
      have bound : (P.card : ℝ) + 1 ≤ 3 * (S v ∩ P).card := by
        exact_mod_cast Nat.succ_le_of_lt (back v hv)
      linarith
    · intro u hu
      have bound : (Q.card : ℝ) ≤ 3 * (R u ∩ Q).card := by exact_mod_cast fwd u hu
      linarith
  · refine local_cycle h np nq (2/5) (1/4) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · intro v hv
      have bound : (2 : ℝ) * P.card ≤ 5 * (S v ∩ P).card := by exact_mod_cast back v hv
      linarith
    · intro u hu
      have bound : (Q.card : ℝ) ≤ 4 * (R u ∩ Q).card := by exact_mod_cast fwd u hu
      linarith

private theorem safeSwap {R : A → Finset B} {S : B → Finset A} (h : Safe R S) :
    Safe S R where
  no2 e f := h.no2 f e
  no4 e f g k := h.no4 f g k e
  no6 e f g k l m := h.no6 f g k l m e

private theorem front_steps {R : A → Finset B} {S : B → Finset A} {u : A} {v : B}
    (m : v ∈ front R S u) : v ∈ R u ∨ ∃ w ∈ R u, ∃ x ∈ S w, v ∈ R x := by
  rcases mem_union.mp m with r | r
  · exact Or.inl r
  obtain ⟨x,hx,f⟩ := mem_biUnion.mp r
  obtain ⟨w,e,g⟩ := mem_biUnion.mp hx
  exact Or.inr ⟨w,e,x,g,f⟩

private theorem front_pi {R : A → Finset B} {S : B → Finset A}
    [Fintype A] (h : Safe R S) (v : B) :
    (front S R v).card + (past R S v).card ≤ Fintype.card A := by
  have d : Disjoint (front S R v) (past R S v) := by
    refine disjoint_left.mpr ?_
    intro u hu m
    have hv : v ∈ front R S u := (mem_filter.mp m).2
    rcases front_steps hu with e | ⟨x,e,y,f,g⟩ <;>
      rcases front_steps hv with k | ⟨w,k,z,l,j⟩
    · exact h.no2 k e
    · exact h.no4 k l j e
    · exact h.no4 f g k e
    · exact h.no6 k l j e f g
  rw [← card_union_of_disjoint d]
  exact card_le_univ _

private theorem front_avoid {R : A → Finset B} {S : B → Finset A}
    (h : Safe R S) (u : A) (Q : Finset B) (incoming : ∀ v ∈ Q, u ∈ S v) :
    Disjoint (front R S u ∪ ((front R S u).biUnion S).biUnion R) Q := by
  refine disjoint_left.mpr ?_
  intro v hv q
  have t := incoming v q
  rcases mem_union.mp hv with m | m
  · rcases front_steps m with e | ⟨w,e,x,f,g⟩
    · exact h.no2 e t
    · exact h.no4 e f g t
  obtain ⟨x,hx,k⟩ := mem_biUnion.mp m
  obtain ⟨w,hw,l⟩ := mem_biUnion.mp hx
  rcases front_steps hw with e | ⟨r,e,y,f,g⟩
  · exact h.no4 e l k t
  · exact h.no6 e f g l k t

private theorem positive_out {R : A → Finset B} {b : ℕ}
    (db : ∀ u, (R u).card = b) {P : Finset A} (ne : P.Nonempty) :
    b ≤ (P.biUnion R).card := by
  obtain ⟨u,m⟩ := ne
  rw [← db u]
  exact card_le_card (fun _ e => mem_biUnion.mpr ⟨u,m,e⟩)

private theorem incoming_step {S : B → Finset A} {a : ℕ}
    (da : ∀ v, (S v).card = a) {P : Finset A} {Q : Finset B}
    (small : (P ∪ Q.biUnion S).card < P.card + a) :
    ∀ q ∈ Q, ∃ u ∈ P, u ∈ S q := by
  intro q hq
  by_contra! none
  have dj : Disjoint P (S q) := disjoint_left.mpr none
  have sub : P ∪ S q ⊆ P ∪ Q.biUnion S :=
    union_subset_union_right (fun _ m => mem_biUnion.mpr ⟨q,hq,m⟩)
  have t := card_le_card sub
  rw [card_union_of_disjoint dj,da q] at t
  omega

private theorem expand_part {R : A → Finset B} {S : B → Finset A} {a b : ℕ}
    (h : Safe R S) (da : ∀ v, (S v).card = a) (db : ∀ u, (R u).card = b)
    (pb : 0 < b) {P : Finset A} {Q : Finset B} (ne : Q.Nonempty)
    (full : ∀ u ∈ P, R u ⊆ Q) (small : 2 * Q.card < 5 * b) :
    P.card + a ≤ (P ∪ Q.biUnion S).card := by
  by_contra! lim
  exact (not_le.mpr small) (gap h db pb ne full (incoming_step da lim)).1

/-- Count the arcs that leave Q but do not finish in P in two ways.
The equality of the row length and the size of P is essential here. -/
private theorem first_count {S : B → Finset A} {a b : ℕ}
    (da : ∀ v, (S v).card = a) {P : Finset A} {Q : Finset B}
    (cp : P.card = a) (C : Finset A) (hc : Q.biUnion S \ P ⊆ C)
    (dj : Disjoint C P) (charge : ∀ u ∈ P, 7 * b ≤ 4 * (Q.filter fun q => u ∉ S q).card) :
    7 * a * b ≤ 4 * ∑ u ∈ C, (Q.filter fun q => u ∈ S q).card := by
  have rows (q : B) (hq : q ∈ Q) :
      (P.filter fun u => u ∉ S q).card = (C.filter fun u => u ∈ S q).card := by
    have e : (C.filter fun u => u ∈ S q) = S q \ P := by
      ext u
      rw [mem_filter,mem_sdiff]
      exact ⟨fun k => ⟨k.2,disjoint_left.mp dj k.1⟩, fun k =>
        ⟨hc (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,hq,k.1⟩,k.2⟩),k.1⟩⟩
    rw [e,show (P.filter fun u => u ∉ S q) = P \ S q by ext; simp]
    have r := card_sdiff_add_card P (S q)
    have s := card_sdiff_add_card (S q) P
    rw [union_comm] at r
    rw [cp] at s
    rw [da] at r
    omega
  have total : (∑ u ∈ P, (Q.filter fun q => u ∉ S q).card) =
      ∑ u ∈ C, (Q.filter fun q => u ∈ S q).card := by
    simp only [card_filter]
    rw [sum_comm,sum_comm (s := C)]
    apply sum_congr rfl
    intro q hq
    simpa only [card_filter] using rows q hq
  have h := sum_le_sum (s := P) charge
  rw [sum_const, smul_eq_mul, cp,← mul_sum,total] at h
  exact (show 7*a*b = a*(7*b) by ring).trans_le h

private theorem first_center [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {R : A → Finset B} {S : B → Finset A} {a b : ℕ}
    (h : Safe R S) (da : ∀ v, (S v).card = a) (db : ∀ u, (R u).card = b)
    (pa : 0 < a) (pb : 0 < b) (quarter : Fintype.card A < 4 * a)
    (half : Fintype.card A * Fintype.card B < 2 * (a * Fintype.card B + b * Fintype.card A)) :
    ∃ u : A, ∃ I : Finset B, (∀ v ∈ I, u ∈ S v) ∧
      7 * a * Fintype.card B < 4 * Fintype.card A * I.card := by
  obtain ⟨v,hv⟩ := weighted h da db pb half
  let P := S v
  let Q := P.biUnion R
  let C := Q.biUnion S \ P
  have cp : P.card = a := da v
  have pc : P ∪ C = front S R v := by
    change P ∪ (Q.biUnion S \ P) = P ∪ Q.biUnion S
    ext u
    simp only [mem_union,mem_sdiff]
    tauto
  have dj : Disjoint C P := sdiff_disjoint
  have cap := front_pi h v
  rw [← pc,card_union_of_disjoint dj.symm, cp] at cap
  have csmall : 2 * (a + C.card) < Fintype.card A := by omega
  have qp : Q.Nonempty := card_pos.mp (pb.trans_le
    (positive_out db (card_pos.mp (show 0 < P.card by omega))))
  have small : (P ∪ Q.biUnion S).card < P.card + a := by
    change (front S R v).card < P.card + a
    rw [← pc,card_union_of_disjoint dj.symm]
    omega
  have full : ∀ u ∈ P, R u ⊆ Q := fun u hu _ e => mem_biUnion.mpr ⟨u,hu,e⟩
  have cost := (gap h db pb qp full (incoming_step da small)).2
  have lb := first_count da cp C (Subset.refl _) dj cost
  by_contra! none
  have bound (u : A) (_hu : u ∈ C) :
      4 * Fintype.card A * (Q.filter fun q => u ∈ S q).card ≤ 7 * a * Fintype.card B :=
    none u _ (fun _ m => (mem_filter.mp m).2)
  have hi := sum_le_sum (s := C) bound
  rw [← mul_sum,sum_const,smul_eq_mul] at hi
  have hn : 0 < Fintype.card B := Fintype.card_pos
  have t : C.card * Fintype.card B < b * Fintype.card A := by
    have m := Nat.mul_lt_mul_of_pos_right csmall hn
    nlinarith only [half,m]
  have left := Nat.mul_le_mul_left (Fintype.card A) lb
  have right := Nat.mul_lt_mul_of_pos_left t (show 0 < 7*a by omega)
  nlinarith only [left,right,hi]

private theorem radius {m n a b z d : ℕ} (pm : 0 < m) (sixth : n < 6 * b)
    (half : m * n < 2 * (a * n + b * m)) (inc : 7 * a * n < 4 * m * d)
    (cap : z + d ≤ n) :
    2 * z < 5 * b ∧ (7 * a ≤ 2 * m → 3 * z < 7 * b) := by
  have bill : 4 * m * z + 7 * a * n < 4 * m * n := by
    nlinarith only [inc,Nat.mul_le_mul_left (4*m) cap]
  constructor
  · by_contra! high
    nlinarith only [bill,half,Nat.mul_lt_mul_of_pos_left sixth pm,Nat.mul_le_mul_left (2*m) high]
  · intro low
    by_contra! high
    nlinarith only [bill,half,Nat.mul_le_mul_right n low,Nat.mul_le_mul_left (4*m) high]

/-- The first three odd layers avoid the in-neighbors of the second center.
Consequently each of layers four and six has at least a vertices. -/
private theorem second_center [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {R : A → Finset B} {S : B → Finset A} {a b : ℕ}
    (h : Safe R S) (da : ∀ v, (S v).card = a) (db : ∀ u, (R u).card = b)
    (pa : 0 < a) (pb : 0 < b) (quarter : Fintype.card A < 4 * a)
    (sixth : Fintype.card B < 6 * b)
    (half : Fintype.card A * Fintype.card B < 2 * (a * Fintype.card B + b * Fintype.card A))
    (u : A) (I : Finset B) (incoming : ∀ v ∈ I, u ∈ S v)
    (inc : 7 * a * Fintype.card B < 4 * Fintype.card A * I.card) : False := by
  let J := R u
  let L := J.biUnion S
  let K := front R S u
  let T := K.biUnion S
  let Z := K ∪ T.biUnion R
  have cj : J.card = b := db u
  have nj : J.Nonempty := card_pos.mp (cj.symm ▸ pb)
  have jl : ∀ v ∈ J, S v ⊆ L := fun v m _ k => mem_biUnion.mpr ⟨v,m,k⟩
  have jk : J ⊆ K := subset_union_left
  have lk : ∀ x ∈ L, R x ⊆ K :=
    fun x m _ k => mem_union_right _ (mem_biUnion.mpr ⟨x,m,k⟩)
  have lt : L ⊆ T := fun _ m => by
    obtain ⟨v,p,q⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨v,jk p,q⟩
  have kt : ∀ v ∈ K, S v ⊆ T := fun v m _ e => mem_biUnion.mpr ⟨v,m,e⟩
  have kz : K ⊆ Z := subset_union_left
  have tz : ∀ x ∈ T, R x ⊆ Z :=
    fun x m _ e => mem_union_right _ (mem_biUnion.mpr ⟨x,m,e⟩)
  have cap : Z.card + I.card ≤ Fintype.card B := by
    have dj : Disjoint Z I := front_avoid h u I incoming
    rw [← card_union_of_disjoint dj]
    exact card_le_univ _
  obtain ⟨zlim,better⟩ := radius Fintype.card_pos sixth half inc cap
  have nK := nj.mono jk
  have ksmall : 2 * K.card < 5 * b := by have := card_le_card kz; omega
  have lc : a ≤ L.card := positive_out da nj
  have low : L.card + a ≤ T.card := by
    have := expand_part h da db pb nK lk ksmall
    rwa [union_eq_right.mpr lt] at this
  have high : T.card + a ≤ Fintype.card A :=
    (expand_part h da db pb (nK.mono kz) tz zlim).trans (card_le_univ _)
  have lsmall : 2 * L.card < 5 * a := by omega
  have nL : L.Nonempty := card_pos.mp (pa.trans_le lc)
  have kc : 2 * b ≤ K.card := by
    have step := expand_part (safeSwap h) db da pa nL jl lsmall
    change J.card + b ≤ K.card at step
    omega
  have base (x : A) (m : x ∈ T) : b + K.card ≤ Z.card + (R x ∩ K).card := by
    have ub := card_le_card (union_subset (tz x m) kz)
    have c := card_union_add_card_inter (R x) K
    rw [db x] at c
    omega
  have closed (v : B) (m : v ∈ K) : (S v ∩ T).card = a := by
    rw [inter_eq_left.mpr (kt v m),da]
  refine local_four h (nL.mono lt) nK ?_
  by_cases little : 7 * a ≤ 2 * Fintype.card A
  · have sharp := better little
    left
    constructor
    · intro v m
      rw [closed v m]
      omega
    · intro x m
      have := base x m
      omega
  · right
    constructor
    · intro v m
      rw [closed v m]
      omega
    · intro x m
      have := base x m
      omega

/-- Trim the rows to a common size without changing any selected edge. -/
private theorem trim [Fintype B] (r : A → B → Prop) [∀ u, DecidablePred (r u)] (β : ℝ)
    (hr : ∀ u, β * Fintype.card B ≤ (univ.filter (r u)).card) :
    ∃ b : ℕ, ∃ R : A → Finset B, β * Fintype.card B ≤ b ∧
      (∀ u, (R u).card = b) ∧ (∀ {u v}, v ∈ R u → r u v) := by
  let b : ℕ := ⌈β * Fintype.card B⌉₊
  have rows : ∀ u, ∃ T ⊆ univ.filter (r u), T.card = b :=
    fun u => exists_subset_card_eq (Nat.ceil_le.mpr (hr u))
  choose R sub size using rows
  exact ⟨b, R, Nat.le_ceil _, size, fun {u _} m => (mem_filter.mp (sub u m)).2⟩

private theorem thresholds {α β : ℝ} {a b m n : ℕ}
    (fifth : 1/5 < α) (third : α < 1/3) (high : 1/2 < α + β)
    (pm : 0 < m) (pn : 0 < n) (ha : α * m ≤ a) (hb : β * n ≤ b) :
    m < 6 * a ∧ n < 6 * b ∧ m * n < 2 * (a * n + b * m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast pm
  have hn : (0 : ℝ) < n := by exact_mod_cast pn
  have lowA := mul_lt_mul_of_pos_right (show 1/6 < α by linarith) hm
  have lowB := mul_lt_mul_of_pos_right (show 1/6 < β by linarith) hn
  have qa : (m : ℝ) < 6 * a := by linarith only [lowA,ha]
  have qb : (n : ℝ) < 6 * b := by linarith only [lowB,hb]
  have qc : (m : ℝ) * n < 2 * (a * (n : ℝ) + b * (m : ℝ)) := by
    linarith only [mul_lt_mul_of_pos_right high (mul_pos hm hn),
      mul_le_mul_of_nonneg_right ha hn.le, mul_le_mul_of_nonneg_right hb hm.le]
  exact ⟨by exact_mod_cast qa, by exact_mod_cast qb, by exact_mod_cast qc⟩

private theorem regular [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {R : A → Finset B} {S : B → Finset A} {a b : ℕ}
    (da : ∀ v, (S v).card = a) (db : ∀ u, (R u).card = b)
    (asix : Fintype.card A < 6 * a) (bsix : Fintype.card B < 6 * b)
    (half : Fintype.card A * Fintype.card B < 2 * (a * Fintype.card B + b * Fintype.card A))
    (h : Safe R S) : False := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  by_cases qa : Fintype.card A < 4 * a
  · obtain ⟨u,I,hi,inc⟩ := first_center h da db pa pb qa half
    exact second_center h da db pa pb qa bsix half u I hi inc
  · have qb : Fintype.card B < 4 * b := by
      by_contra! lb
      nlinarith only [half, Nat.mul_le_mul_right (Fintype.card B) (not_lt.mp qa),
        Nat.mul_le_mul_right (Fintype.card A) lb]
    rw [mul_comm (Fintype.card A), add_comm] at half
    obtain ⟨v,I,hi,inc⟩ := first_center (safeSwap h) db da pb pa qb half
    exact second_center (safeSwap h) db da pb pa qb asix half v I hi inc

end StrictGirth

open StrictGirth in
theorem OMA.solution : OMA.R_arxiv_1809_08324_R1_H1_R1_H2_R1.H1 := by
  intro α β fifth third _ _ _ _ high A B _ _ _ _ r s _ _ hr hs
  obtain ⟨a, S, ha, da, es⟩ := trim s α hs
  obtain ⟨b, R, hb, db, er⟩ := trim r β hr
  obtain ⟨asix, bsix, half⟩ :=
    thresholds fifth third high Fintype.card_pos Fintype.card_pos ha hb
  apply Classical.byContradiction
  intro no
  refine regular da db asix bsix half ?_
  constructor
  · intro u v p q
    exact no ⟨1, by decide, by decide, fun _ => u, fun _ => v, rfl, fun _ _ => ⟨er p, es q⟩⟩
  · intro u v w z p q e f
    apply no
    refine ⟨2, by decide, by decide, fun i => if i = 1 then w else u,
      fun i => if i = 1 then z else v, by simp, ?_⟩
    intro i hi
    interval_cases i <;> simp [er p, es q, er e, es f]
  · intro u v w z x y p q e f g k
    apply no
    refine ⟨3, by decide, by decide, fun i => if i = 1 then w else if i = 2 then x else u,
      fun i => if i = 1 then z else if i = 2 then y else v, by simp, ?_⟩
    intro i hi
    interval_cases i <;> simp [er p, es q, er e, es f, er g, es k]

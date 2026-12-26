import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374095
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373618
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/365026
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-
A degree-four center in the order-ten Ramsey calculation.

An empty right row has the four left vertices as its neighbors. Choose
it as center. On the thirteen vertices X outside its closed neighborhood
no independent set has size six. Each of the four neighbors meets X
in a maximal independent set. These four sets cover X. Record both the
single-neighbor conditions and their joint realization on the same X.

As in the related degree-four calculation in PR 373618, extend the graph
on X to a maximal triangle-free upper bound. Its maximum degree is four
or five. Deleting a vertex of maximum degree and its neighbors leaves
seven or eight vertices. Generate these graphs up to relabeling and
test sorted lists of maximal independent sets, allowing repeated rows.

This mask requires more than the single-neighbor tests. A tree for an
upper bound may split on membership in an independent support. Edges
inside that support can be dropped. Every descent takes the tightened
bound to an earlier table entry by a permutation. For certain entries
we also test every single-edge deletion. This leaves the possibility
of equality with the bound, handled separately on 22 exact graphs.

On an exact graph enumerate the maximal independent supports. Pick
an uncovered vertex of X and try every support containing it. The next
neighbor can be any as yet unlisted neighbor covering that vertex. We
may also branch on an arbitrary remaining neighbor. At each leaf we
either have a ten-label placement or have exhausted the four neighbors
while some vertex is still uncovered. All finite tests reduce in Lean.
-/

open Finset SimpleGraph
open scoped Classical

namespace Four

def Fit (G : SimpleGraph (Fin 13)) (m : ℕ) : Prop :=
  ∀ i j, G.Adj i j → m.testBit (i.val*13+j.val) = true

def Hit (G : SimpleGraph (Fin 13)) (R : Finset (Fin 13)) : Prop :=
  ∃ f : Fin 10 ↪ (Fin 13 ⊕ Bool), ∀ i j, i < j →
    (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
    ¬(match f i, f j with
        | .inl a, .inl c => G.Adj a c
        | .inl a, .inr t => t = true ∧ a ∈ R
        | .inr t, .inl a => t = true ∧ a ∈ R
        | .inr t, .inr u => t ≠ u)

abbrev World := Fin 13 ⊕ Option (Fin 4)

def link (G : SimpleGraph (Fin 13)) (R : Fin 4 → Finset (Fin 13)) : World → World → Prop
  | .inl i, .inl j => G.Adj i j
  | .inl i, .inr (some a) | .inr (some a), .inl i => i ∈ R a
  | .inr none, .inr (some _) | .inr (some _), .inr none => True
  | _, _ => False

def BigHit (G : SimpleGraph (Fin 13)) (R : Fin 4 → Finset (Fin 13)) : Prop :=
  ∃ f : Fin 10 ↪ World, ∀ i j, i < j →
    (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬link G R (f i) (f j)

def Joint (G : SimpleGraph (Fin 13)) : Prop :=
  ∃ R : Fin 4 → Finset (Fin 13),
    (∀ a i, i ∈ R a ↔ ∀ j ∈ R a, ¬G.Adj i j) ∧
    (∀ a, 3 ≤ (R a).card ∧ (R a).card ≤ 5) ∧
    (∀ i, ∃ a, i ∈ R a) ∧ ¬BigHit G R

def Bad (G : SimpleGraph (Fin 13)) : Prop :=
  (∀ T : Finset (Fin 13), G.IsIndepSet (T : Set (Fin 13)) → T.card ≤ 5) ∧
  (∀ x : Fin 13, ∃ R : Finset (Fin 13), x ∈ R ∧ R.card ≤ 5 ∧
    G.IsIndepSet (R : Set (Fin 13)) ∧ ¬Hit G R) ∧ Joint G

def Kill (m : ℕ) : Prop := ∀ G : SimpleGraph (Fin 13), Bad G → Fit G m → False

def ExactKill (m : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin 13), Bad G → (∀ i j : Fin 13, G.Adj i j ↔ m.testBit (i.val*13+j.val) = true) → False

def exceptions : List ℕ :=
  [0x9c0a122848b81230903482521250c0392244912066,
   0xca08a24848b80a30903282621250c0392244912066,
   0x8e0a822848b80a30903482621250c0392244912066,
   0x940a502848ac1290483482541250c0390244912066,
   0xd008704818ac1281483284541204c0191244912166,
   0x830a602430380622503284621304c2191244312066,
   0xc608c84830b80a22503484621284c2191244312066,
   0xc408584430340642503444541284c2191244312066,
   0x980a122848b41248903044541244c0992244912066,
   0xe02822848b40a48903444641244c0992244912066,
   0x8e0a822848b40a48903444641244c0992244912066,
   0x8a0a022848b40248903044641244c0992244912066,
   0xf00819411a1130e0183144521284c1191245912266,
   0xe00819411a1120e0183144521284c1191245912266,
   0xe20889411a1128e0183144621284c1191245912266,
   0x812b1021191120e0183144521304c1191246912266,
   0xe0086440ca20c2e04832444a1244c4190a44d12066,
   0xc20908432120c2e0283144621284c2190a44512066,
   0xc808244890a242e08832444a1224c4191244512066,
   0xf00819409a113049138061991288c1991145892326,
   0x5081124219225241238061911228981b3124c92136,
   0x8248090c208824860b80a1a11288921b4525292236]

end Four

open Finset SimpleGraph

namespace Four

/-- A placement on the center and just one neighbor also works with
the other three neighbors available. -/
private lemma one19 {G : SimpleGraph (Fin 13)} {R : Fin 4 → Finset (Fin 13)}
    (a : Fin 4) (h : Hit G (R a)) : BigHit G R := by
  obtain ⟨f, hf⟩ := h
  let g : (Fin 13 ⊕ Bool) → World :=
    Sum.elim Sum.inl (fun t => .inr (if t then some a else none))
  have inj : Function.Injective g := by
    rintro (i | (_ | _)) (j | (_ | _)) h <;> simp_all only [g, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Bool.false_eq_true, if_false, if_true]
  refine ⟨f.trans ⟨g, inj⟩, ?_⟩
  intro i j lt bits
  have no := hf i j lt bits
  change ¬link G R (g (f i)) (g (f j))
  generalize f i = u at no ⊢
  generalize f j = w at no ⊢
  rcases u with b | (_ | _) <;> rcases w with c | (_ | _) <;>
    simp [link, g] at no ⊢ <;> exact no

/-- Outside the closed neighborhood of a vertex of degree four there are
thirteen vertices. The four neighbors give a cover by maximal independent
sets there. A placement using these four rows and the center lifts back to
the original graph. -/
private lemma exterior19 {V : Type} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V) [DecidableRel P.Adj] (n : Fintype.card V = 18)
    (ht : P.CliqueFree 3)
    (cm : ∀ u v, u ≠ v → ¬P.Adj u v → ∃ w, P.Adj u w ∧ P.Adj v w)
    (ha : ∀ S : Finset V, P.IsIndepSet (S : Set V) → S.card ≤ 6)
    (hd : ∀ y, 4 ≤ P.degree y ∧ P.degree y ≤ 6)
    (v : V) (dv : P.degree v = 4)
    (no : ¬∃ f : Fin 10 ↪ V, ∀ i j, i < j →
      (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬P.Adj (f i) (f j)) :
    ∃ G Q : SimpleGraph (Fin 13), Bad G ∧ G ≤ Q ∧
      Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q := by
  let X := univ \ insert v (P.neighborFinset v)
  have size : X.card = 13 := by
    unfold X
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem
      (P.notMem_neighborFinset_self v), card_neighborFinset_eq_degree, dv, card_univ, n]
  let e := (equivFinOfCardEq size).symm
  let b : Fin 13 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  have outside (i : Fin 13) : b i ≠ v ∧ ¬P.Adj v (b i) := by
    have h : b i ∈ X := (e i).property
    simpa [X] using h
  have notIn (T : Finset (Fin 13)) : v ∉ T.map b := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact (outside i).1 hi
  let G := P.comap b
  have cf : G.CliqueFree 3 :=
    CliqueFree.comap (SimpleGraph.Embedding.comap b P).isContained ht
  obtain ⟨Q, hle, hq⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) G cf
  refine ⟨G, Q, ?_, hle, hq⟩
  constructor
  · intro T hi
    have hs : P.IsIndepSet (↑(insert v (T.map b)) : Set V) := by
      intro i h1 j h2 ne
      simp only [mem_coe, mem_insert, mem_map] at h1 h2
      rcases h1 with rfl | ⟨a, ha', rfl⟩ <;> rcases h2 with rfl | ⟨c, hc, rfl⟩
      · exact (ne rfl).elim
      · exact (outside c).2
      · exact fun h => (outside a).2 h.symm
      · exact hi ha' hc (fun h => ne (congrArg b h))
    have h := ha _ hs
    rw [card_insert_of_notMem (notIn T), card_map] at h
    omega
  let N := P.neighborFinset v
  let q := (equivFinOfCardEq ((P.card_neighborFinset_eq_degree v).trans dv)).symm
  let s : Fin 4 ↪ V := q.toEmbedding.trans (Function.Embedding.subtype (· ∈ N))
  have vs (a) : P.Adj v (s a) := (P.mem_neighborFinset _ _).mp (q a).property
  have diff (i a) : b i ≠ s a := fun h => (outside i).2 (h.symm ▸ vs a)
  have neg {u z w} (h : P.Adj u z) (h' : P.Adj u w) : ¬P.Adj z w :=
    fun t => P.isIndepSet_neighborSet_of_triangleFree ht u h h' t.ne t
  let R (a : Fin 4) := univ.filter (fun i : Fin 13 => P.Adj (s a) (b i))
  have memR (a i) : i ∈ R a ↔ P.Adj (s a) (b i) := by simp [R]
  have ext (a) (z : V) (hz : P.Adj (s a) z) (hne : z ≠ v) : ∃ i ∈ R a, b i = z := by
    have na : ¬P.Adj v z := neg (vs a).symm hz
    have h : z ∈ X := by simp [X, hne, na]
    obtain ⟨i, hi⟩ := e.surjective ⟨z, h⟩
    have hb : b i = z := congrArg Subtype.val hi
    exact ⟨i, (memR a i).mpr (hb.symm ▸ hz), hb⟩
  have mx (a i) : i ∈ R a ↔ ∀ j ∈ R a, ¬G.Adj i j := by
    constructor
    · exact fun hi j hj => neg ((memR a i).mp hi) ((memR a j).mp hj)
    · intro miss
      by_contra hi
      obtain ⟨z, sz, iz⟩ := cm (s a) (b i) (diff i a).symm (mt (memR a i).mpr hi)
      have ne : z ≠ v := fun h => (outside i).2 (h ▸ iz.symm)
      obtain ⟨j, hj, rfl⟩ := ext a z sz ne
      exact miss j hj iz
  have bounds (a) : 3 ≤ (R a).card ∧ (R a).card ≤ 5 := by
    have eq : P.neighborFinset (s a) = insert v ((R a).map b) := by
      ext z
      rw [mem_neighborFinset, mem_insert, mem_map]
      constructor
      · intro hz
        by_cases h : z = v
        · exact Or.inl h
        · exact Or.inr (ext a z hz h)
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact (vs a).symm
        · exact (memR a i).mp hi
    have ds := hd (s a)
    rw [← card_neighborFinset_eq_degree, eq, card_insert_of_notMem (notIn _), card_map] at ds
    omega
  have cover (i) : ∃ a, i ∈ R a := by
    obtain ⟨z, hz, iz⟩ := cm v (b i) (outside i).1.symm (outside i).2
    obtain ⟨a, h⟩ := q.surjective ⟨z, (P.mem_neighborFinset _ _).mpr hz⟩
    have eq : s a = z := congrArg Subtype.val h
    exact ⟨a, (memR a i).mpr (eq.symm ▸ iz.symm)⟩
  have avoid : ¬BigHit G R := by
    rintro ⟨f, hf⟩
    let g : World → V := Sum.elim b (fun o => o.elim v s)
    have inj : Function.Injective g := by
      rintro (i | (_ | a)) (j | (_ | c)) h
      · exact congrArg Sum.inl (b.injective h)
      · exact ((outside i).1 h).elim
      · exact (diff i c h).elim
      · exact ((outside j).1 h.symm).elim
      · rfl
      · exact ((vs c).ne h).elim
      · exact (diff j a h.symm).elim
      · exact ((vs a).ne h.symm).elim
      · exact congrArg (fun k : Fin 4 => (Sum.inr (some k) : World)) (s.injective h)
    have back (u w) (h : P.Adj (g u) (g w)) : link G R u w := by
      rcases u with i | (_ | a) <;> rcases w with j | (_ | c)
      · exact h
      · exact ((outside i).2 h.symm).elim
      · exact (memR c i).mpr h.symm
      · exact ((outside j).2 h).elim
      · exact (h.ne rfl).elim
      · trivial
      · exact (memR a j).mpr h
      · trivial
      · exact (neg (vs a) (vs c) h).elim
    exact no ⟨f.trans ⟨g, inj⟩, fun i j lt bits h => hf i j lt bits (back (f i) (f j) h)⟩
  refine ⟨?_, ⟨R, mx, bounds, cover, avoid⟩⟩
  intro x
  obtain ⟨a, hx⟩ := cover x
  exact ⟨R a, hx, (bounds a).2, fun i hi j hj _ => (mx a i).mp hi j hj,
    fun hit => avoid (one19 a hit)⟩

/-- An empty right row has exactly the four left vertices as neighbors. -/
lemma conclude (classified : ∀ Q G : SimpleGraph (Fin 13),
    Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q → Bad G → G ≤ Q → False) :
  ∀ a b k : ℕ, a = 4 → b ∈ ({5,6} : Finset ℕ) → a+b+k = 18 →
  let V := Fin a ⊕ Fin b ⊕ Fin k
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let L : Fin a → V := Sum.inl
  let R : Fin b → V := fun i => .inr (.inl i)
  let Z : Fin k → V := fun i => .inr (.inr i)
  let F := fun v => Finset.univ.filter (fun j => G.Adj v (Z j))
  let key := fun v => ∑ j ∈ F v, (2:ℕ)^j.val
  ((∀ i j, ¬G.Adj (L i) (L j)) ∧ (∀ i j, ¬G.Adj (R i) (R j)) ∧
  (∀ i j, G.Adj (L i) (R j) ↔ Disjoint (F (L i)) (F (R j))) ∧
  Monotone (fun i => key (L i)) ∧ Monotone (fun i => key (R i)) ∧
  (∃ i, F (L i) = ∅) ∧ (∃ j, F (R j) = ∅)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 6) →
  (∀ v w, G.degree v = 4 → G.Adj v w → G.degree w ≤ b) →
  ∃ f : Fin 10 ↪ V, ∀ i j, i < j →
    (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j) := by
  intro a b k ha _ size V G _ L R Z F key hs ht cm alpha _ hd _
  obtain ⟨_, rr, cross, _, _, _, ⟨y, hy⟩⟩ := hs
  have n : Fintype.card V = 18 := by
    simp only [V, Fintype.card_sum, Fintype.card_fin, ← Nat.add_assoc, size]
  have all (i) : G.Adj (R y) (L i) := ((cross i y).mpr (by simp [hy])).symm
  have noneZ (j) : ¬G.Adj (R y) (Z j) := by
    intro h
    have hj : j ∈ F (R y) := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [hy] at hj
    exact notMem_empty j hj
  have dv : G.degree (R y) = 4 := by
    let p : Fin a ↪ V := ⟨L, fun _ _ h => Sum.inl.inj h⟩
    have eq : G.neighborFinset (R y) = univ.map p := by
      ext v
      rw [mem_neighborFinset, mem_map]
      constructor
      · intro e
        rcases v with i | (j | t)
        · exact ⟨i, mem_univ i, rfl⟩
        · exact (rr y j e).elim
        · exact (noneZ t e).elim
      · rintro ⟨i, _, rfl⟩
        exact all i
    rw [← card_neighborFinset_eq_degree, eq, card_map, card_univ, Fintype.card_fin, ha]
  by_contra no
  obtain ⟨P, Q, bad, hle, hm⟩ := exterior19 G n ht cm alpha hd (R y) dv no
  exact classified Q P hm bad hle

end Four

open Finset SimpleGraph
open scoped Classical
namespace Four

private theorem push {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin 13 ↪ Fin n)
    {S : Finset (Fin 13)} (hs : (G.comap f).IsIndepSet (S : Set (Fin 13))) :
    G.IsIndepSet (↑(S.map f)) := by
  intro i hi j hj ne
  obtain ⟨i,ha,rfl⟩ := mem_map.mp hi
  obtain ⟨j,hb,rfl⟩ := mem_map.mp hj
  exact hs ha hb (fun he => ne (congrArg f he))

private lemma joint_perm (G : SimpleGraph (Fin 13)) (h : Joint G) (p : Fin 13 ≃ Fin 13) :
    Joint (G.comap p) := by
  obtain ⟨R,hm,hs,hc,hn⟩ := h
  let T := fun a => (R a).map p.symm.toEmbedding
  have ht (a : Fin 4) (j : Fin 13) : j ∈ T a ↔ p j ∈ R a := by simp [T]
  refine ⟨T, ?_, fun a => by simpa [T] using hs a, ?_, ?_⟩
  · intro a i
    rw [ht,hm]
    constructor
    · intro hi j hj
      exact hi (p j) ((ht a j).mp hj)
    · intro hi j hj
      obtain ⟨k,rfl⟩ := p.surjective j
      exact hi k ((ht a k).mpr hj)
  · intro i
    obtain ⟨a,ha⟩ := hc (p i)
    exact ⟨a,(ht a i).mpr ha⟩
  · rintro ⟨f,hf⟩
    let e := Equiv.sumCongr p (Equiv.refl (Option (Fin 4)))
    apply hn
    refine ⟨f.trans e.toEmbedding, ?_⟩
    intro i j lt bit
    have no := hf i j lt bit
    change ¬link G R (e (f i)) (e (f j))
    generalize f i = u at no ⊢
    generalize f j = w at no ⊢
    rcases u with u | (_ | u) <;> rcases w with w | (_ | w) <;>
      simpa only [e, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        link, comap_adj, ht] using no

theorem bad_perm (G : SimpleGraph (Fin 13)) (h : Bad G) (p : Fin 13 ≃ Fin 13) :
    Bad (G.comap p) := by
  constructor
  · intro A ha
    simpa only [card_map] using h.1 _ (push G p.toEmbedding ha)
  refine ⟨?_,joint_perm G h.2.2 p⟩
  intro i
  obtain ⟨R,hi,hr,hs,hno⟩ := h.2.1 (p i)
  let T := R.map p.symm.toEmbedding
  have ht (j : Fin 13) : j ∈ T ↔ p j ∈ R := by
    simp [T]
  refine ⟨T,(ht _).mpr hi, by simpa [T] using hr, ?_, ?_⟩
  · intro a ha b hb ne
    exact hs ((ht a).mp ha) ((ht b).mp hb) (p.injective.ne ne)
  · rintro ⟨f,hf⟩
    let e := Equiv.sumCongr p (Equiv.refl Bool)
    apply hno
    refine ⟨f.trans e.toEmbedding, ?_⟩
    intro a b le bit
    have no := hf a b le bit
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    generalize f a = u at no ⊢
    generalize f b = w at no ⊢
    rcases u with u | u <;> rcases w with w | w <;>
      simp only [e, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        comap_adj, ht] at no ⊢ <;> exact no

end Four

open Finset SimpleGraph

namespace Four

private def supportData : List (ℕ × List ℕ) :=
  [(0x9c0a122848b81230903482521250c0392244912066,[102,114,240,326,1124,1248,1292,1348,1417,1472,2130,2193,2256,2370,2441,2496,2569,2577,2578,4617,4620,4625,4646,4658,5129,5132,5156]),
   (0xca08a24848b80a30903282621250c0392244912066,[102,114,240,550,1124,1248,1292,1348,1417,1472,2193,2224,2569,2577,2610,3209,3232,4178,4361,4364,4422,4614,4617,4620,4625,4626]),
   (0x8e0a822848b80a30903482621250c0392244912066,[102,326,550,1124,1248,1348,1417,1472,2162,2185,2193,2288,2569,2577,2610,4358,4614,4617,4620,4625,4626,5385,5388]),
   (0x940a502848ac1290483482541250c0390244912066,[114,240,358,1248,1289,1292,1380,2130,2313,2316,2374,2566,2569,2572,2577,2578,4134,4146,4272,4614,4620,4626,4745,4753,5132,5156,5257,5280]),
   (0xd008704818ac1281483284541204c0191244912166,[306,332,358,1161,1169,1200,1224,1248,1328,1352,1376,2310,2316,2322,2566,2569,2572,2577,2578,3081,3089,3336,3344,4146,4172,4198,4272,4296,4320,4614,4620,4626,4745,4753]),
   (0x830a602430380622503284621304c2191244312066,[102,401,1122,1169,1200,1248,1553,1586,2313,2316,2321,2569,2572,2577,2598,2610,4166,4428,4489,4552,4614,4617,4620,5186,5249,5312,5633,5634]),
   (0xc608c84830b80a22503484621284c2191244312066,[332,456,562,1074,1200,1248,1425,1472,2124,2150,2569,2572,2598,3073,3170,4364,4489,4497,4614,4617,4620,4625,4626]),
   (0xc408584430340642503444541284c2191244312066,[102,200,1074,1122,1169,1200,1248,1553,1554,2313,2316,2569,2630,2636,3585,3650,4134,4146,4364,4388,4489,4497,4528,4614,4617,4620,4625,4626]),
   (0x980a122848b41248903044541244c0992244912066,[294,306,432,1161,1224,1248,1316,1409,1440,2185,2248,2322,2449,2569,2577,2578,2626,2632,4146,4198,4617,4625,4626,4678,4684,5129,5196,5220]),
   (0xe02822848b40a48903444641244c0992244912066,[102,294,306,401,432,582,588,1100,1124,1161,1224,1248,1316,1409,1440,2098,2146,2185,2193,2224,2248,2272,2626,2632,4358,4369,4370,4614,4620,5129,5132,5377,5380,6665,6673,6674]),
   (0x8e0a822848b40a48903444641244c0992244912066,[102,294,306,401,432,582,588,1100,1124,1161,1224,1248,1316,1409,1440,2098,2146,2185,2193,2224,2248,2272,2569,2577,2578,2626,2632,4358,4369,4370,4614,4617,4620,4625,4626,5129,5132,5377,5380]),
   (0x8a0a022848b40248903044641244c0992244912066,[102,294,1124,1161,1224,1248,1316,1409,1440,2146,2185,2248,2272,2354,2449,2480,2569,2577,2578,2626,2632,4358,4369,4370,4617,4625,4626,4678,4684,5129,5196,5377,5380]),
   (0xf00819411a1130e0183144521284c1191245912266,[562,614,774,786,1169,1200,1297,1584,1808,2124,2248,2316,2628,2820,3209,3337,3840,4146,4172,4198,4233,4241,4272,4296,4320]),
   (0xe00819411a1120e0183144521284c1191245912266,[562,614,774,786,1169,1200,1297,1584,1808,2124,2248,2316,2628,2820,3209,3337,3840,4146,4172,4198,4233,4241,4272,4296,4320,4358,4361,4364,4369,4370]),
   (0xe20889411a1128e0183144621284c1191245912266,[562,614,774,786,1169,1200,1289,1297,1584,1808,2124,2248,2272,2660,3209,3232,3616,4166,4172,4233,4241,4296,4358,4361,4364,4369,4370]),
   (0x812b1021191120e0183144521304c1191246912266,[562,614,774,786,1169,1200,1297,1584,1808,2118,2124,2185,2193,2248,2310,2313,2316,2321,2322,4172,4296,4320,4364,4708,4868,5257,5280,5385,5664,5888]),
   (0xe0086440ca20c2e04832444a1244c4190a44d12066,[657,688,736,1100,1289,1292,1673,1736,2086,2098,2310,2321,2322,2577,2608,3329,3332,3585,4146,4172,4198,4233,4241,4272,4296,4320,4358,4361,4364,4369,4370]),
   (0xc20908432120c2e0283144621284c2190a44512066,[688,736,1074,1297,1298,1553,1584,2124,2150,2185,2248,2272,2313,2316,3110,3329,3334,4166,4172,4358,4361,4364,4369,4370,4745,4753,4808]),
   (0xc808244890a242e08832444a1224c4191244512066,[649,712,736,1090,1161,1224,1289,2086,2098,2224,2310,2596,2689,2720,3217,3345,3346,4146,4198,4358,4361,4364,4369,4370,4617,4684,4708]),
   (0xf00819409a113049138061991288c1991145892326,[390,624,806,818,1105,1616,1808,2188,2436,2820,3145,3209,3456,3648,3840,4134,4146,4169,4177,4208,4230,4233,4236]),
   (0x5081124219225241238061911228981b3124c92136,[310,390,649,1136,1328,1609,1632,2185,2322,2434,2440,3145,3152,3336,3344,4150,4208,4230,4644,4673,4704,4737,4740,6162,6209,6224,6273,6274]),
   (0x8248090c208824860b80a1a11288921b4525292236,[368,566,646,816,1078,1136,1158,2185,2377,2400,2596,2692,2696,2824,2848,3108,3137,3168,3201,3204,4233,4425,4432,4626,4738,4744,4872,4880,5138,5185,5200,5249,5250])]

-- A support is represented by a thirteen-bit mask.
def supportList (m : ℕ) : List ℕ :=
  match (supportData.lookup m) with
  | some t => t
  | none => []

-- The selected indices are recorded by s. The mask u records these
-- indices and all their neighbors, so none may be selected again.
private def seekSupport (m : ℕ) (L : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, s, u => (u % 8192 != 8191) || L.contains s
  | n+1, s, u =>
      seekSupport m L n s u &&
      (u.testBit n || seekSupport m L n (s ||| 2^n) ((u ||| 2^n) ||| (m >>> (13*n))))

private lemma seek_sound (m : ℕ) (L : List ℕ) (G : SimpleGraph (Fin 13))
    (eq : ∀ i j : Fin 13, G.Adj i j ↔ m.testBit (i.val*13+j.val) = true)
    (S : Finset (Fin 13)) (hs : ∀ i, i ∈ S ↔ ∀ j ∈ S, ¬G.Adj i j)
    (n s u : ℕ) (hn : n ≤ 13)
    (qs : ∀ j : Fin 13, s.testBit j.val = true ↔ j ∈ S ∧ n ≤ j.val)
    (qu : ∀ j : Fin 13, u.testBit j.val = true ↔ (j ∈ S ∧ n ≤ j.val) ∨
      ∃ i ∈ S, n ≤ i.val ∧ G.Adj i j)
    (ok : seekSupport m L n s u = true) :
    ∃ z ∈ L, ∀ i : Fin 13, i ∈ S ↔ z.testBit i.val = true := by
  induction n generalizing s u with
  | zero =>
    have whole : u % 8192 = 8191 := by
      change u % 2^13 = 2^13 - 1
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 13
      · have present : u.testBit j = true := by
          let v : Fin 13 := ⟨j,hj⟩
          apply (qu v).mpr
          by_cases hm : v ∈ S
          · exact .inl ⟨hm,Nat.zero_le _⟩
          · rw [hs] at hm
            push Not at hm
            obtain ⟨a,ha,hg⟩ := hm
            exact .inr ⟨a,ha,Nat.zero_le _,hg.symm⟩
        simp [hj,present]
      · simp [hj]
    simp only [seekSupport,whole,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] at ok
    exact ⟨s,ok,fun i => (by simpa using (qs i).symm)⟩
  | succ n ih =>
    let x : Fin 13 := ⟨n,hn⟩
    have same (i : Fin 13) : n ≤ i.val ↔ n+1 ≤ i.val ∨ x = i := by
      rw [Fin.ext_iff]
      change n ≤ i.val ↔ n+1 ≤ i.val ∨ n = i.val
      omega
    rw [seekSupport,Bool.and_eq_true] at ok
    by_cases hx : x ∈ S
    · have off : u.testBit n ≠ true := by
        intro b
        rcases (qu x).mp b with h | ⟨i,hi,_,adj⟩
        · have : n + 1 ≤ n := h.2
          omega
        · exact (hs _).mp hi x hx adj
      have yes := ok.2
      rw [Bool.or_eq_true] at yes
      refine ih _ _ (by omega) ?_ ?_ (yes.resolve_left off)
      · intro j
        rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
          decide_eq_true_eq,qs,same]
        change (_ ∨ x.val = j.val) ↔ _
        rw [← Fin.ext_iff]
        grind
      · intro j
        rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_two_pow,
          Nat.testBit_shiftRight,Bool.or_eq_true,Bool.or_eq_true,
          decide_eq_true_eq,qu,Nat.mul_comm 13 n]
        change ((_ ∨ x.val = j.val) ∨ m.testBit (x.val*13+j.val) = true) ↔ _
        rw [← Fin.ext_iff,← eq x j]
        simp only [same]
        grind
    · apply ih s u (by omega) _ _ ok.1
      · intro j
        rw [qs,same]
        grind
      · intro j
        rw [qu]
        simp only [same]
        grind

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private lemma support_rows {m : ℕ} (hm : m ∈ exceptions) :
    seekSupport m (supportList m) 13 0 0 = true := by
  have h : exceptions.all (fun t => seekSupport t (supportList t) 13 0 0) = true := by
    decide +kernel
  exact List.all_eq_true.mp h m hm

theorem support_complete (m : ℕ) (hm : m ∈ exceptions) (G : SimpleGraph (Fin 13))
    (eq : ∀ i j : Fin 13, G.Adj i j ↔ m.testBit (i.val*13+j.val) = true)
    (S : Finset (Fin 13)) (hs : ∀ i, i ∈ S ↔ ∀ j ∈ S, ¬G.Adj i j)
    (sz : 3 ≤ S.card ∧ S.card ≤ 5) :
    ∃ z ∈ supportList m, ∀ i : Fin 13, i ∈ S ↔ z.testBit i.val = true := by
  obtain ⟨_,_⟩ := sz
  apply seek_sound m _ G eq S hs 13 0 0 le_rfl _ _ (support_rows hm)
  · intro j
    simp [Nat.not_le.mpr j.isLt]
  · intro j
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro (⟨_,h⟩ | ⟨i,_,h,_⟩) <;> omega

end Four

open SimpleGraph

namespace Four

private def jointDigit (z i : ℕ) := z / 18^i % 18

private def jointVertex (x : ℕ) : World :=
  if h : x < 13 then .inl ⟨x,h⟩
  else if x = 13 then .inr none
  else if h' : x-14 < 4 then .inr (some ⟨x-14,h'⟩) else .inr none

private def jointNumber : World → ℕ
  | .inl i => i.val
  | .inr none => 13
  | .inr (some a) => 14+a.val

private lemma jointNumber_ok {x : ℕ} (h : x < 18) : jointNumber (jointVertex x) = x := by
  unfold jointVertex
  split
  · rfl
  split
  · next e => exact e.symm
  split <;> simp only [jointNumber] <;> omega

/-- A support omitted from the list can meet any exterior vertex. -/
private def jointEdge (m : ℕ) (rs : List ℕ) : World → World → Bool
  | .inl i, .inl j => m.testBit (i.val*13+j.val)
  | .inl i, .inr (some a) | .inr (some a), .inl i =>
      if a.val < rs.length then (rs.getD a.val 0).testBit i.val else true
  | .inr none, .inr (some _) | .inr (some _), .inr none => true
  | _, _ => false

private def jointAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && jointAll f n

private lemma jointAll_ok {f : ℕ → Bool} {n : ℕ} (ok : jointAll f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [jointAll, Bool.and_eq_true] at ok
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact ok.1
    · exact ih ok.2 i lt

/-- Decode one base-18 digit per label, least significant first. Each
unordered pair checks distinctness, and a zero mask bit also checks absence
of an edge. -/
def jointTest (m : ℕ) (rs : List ℕ) (z : ℕ) : Bool :=
  jointAll (fun j => jointAll (fun i =>
    let u := jointDigit z i
    let v := jointDigit z j
    (u != v) && ((72057645653176374 : ℕ).testBit (i*10+j) ||
      !jointEdge m rs (jointVertex u) (jointVertex v))) j) 10

lemma jointTest_ok (m : ℕ) (G : SimpleGraph (Fin 13))
    (eq : ∀ i j : Fin 13, G.Adj i j ↔ m.testBit (i.val*13+j.val) = true)
    (R : Fin 4 → Finset (Fin 13)) (rs : List ℕ) (p : Equiv.Perm (Fin 4))
    (agree : ∀ a : Fin 4, a.val < rs.length → ∀ i : Fin 13,
      i ∈ R (p a) ↔ (rs.getD a.val 0).testBit i.val = true)
    (z : ℕ) (ok : jointTest m rs z = true) : BigHit G R := by
  let e : World ≃ World := Equiv.sumCongr (Equiv.refl _) (Equiv.optionCongr p)
  have cross (a : Fin 4) (i : Fin 13) (h : i ∈ R (p a)) :
      (if a.val < rs.length then (rs.getD a.val 0).testBit i.val else true) = true := by
    split
    · next ha => exact (agree a ha i).mp h
    · rfl
  have upper : ∀ u v, link G R (e u) (e v) → jointEdge m rs u v = true := by
    rintro (i | (_ | a)) (j | (_ | b)) h
    · exact (eq i j).mp h
    · exact False.elim h
    · exact cross b i h
    · exact False.elim h
    · exact False.elim h
    · rfl
    · exact cross a j h
    · rfl
    · exact False.elim h
  let g (i : Fin 10) := jointVertex (jointDigit z i.val)
  have code (i : Fin 10) : jointNumber (g i) = jointDigit z i.val :=
    jointNumber_ok (Nat.mod_lt _ (by decide : 0 < 18))
  have pair (i j : Fin 10) (lt : i < j) :=
    jointAll_ok (jointAll_ok ok j.val j.isLt) i.val lt
  have sep (i j : Fin 10) (lt : i < j) : g i ≠ g j := by
    intro h
    have a := pair i j lt
    simp only [Bool.and_eq_true, bne_iff_ne] at a
    exact a.1 ((code i).symm.trans ((congrArg jointNumber h).trans (code j)))
  have inj : Function.Injective g := by
    intro i j h
    rcases lt_trichotomy i j with lt | same | gt
    · exact (sep _ _ lt h).elim
    · exact same
    · exact (sep _ _ gt h.symm).elim
  refine ⟨⟨fun i => e (g i), e.injective.comp inj⟩, ?_⟩
  intro i j lt no edge
  have a := pair i j lt
  have b := upper (g i) (g j) edge
  unfold g at b
  simp [no, b] at a

end Four

open Finset SimpleGraph
namespace Four

/- A split chooses an uncovered exterior vertex. Whichever unlisted neighbor
covers it can be made the next one by permuting the four neighbors.
An unrestricted split also works when all vertices are covered already. -/
private def eligible (x s : ℕ) : Bool := decide (13 ≤ x) || s.testBit x

private def visitSupports (run : ℕ → ℕ → Option ℕ) (x : ℕ) : List ℕ → ℕ → Option ℕ
  | [], z => some z
  | s::l, z =>
    if eligible x s then
      match run s z with
      | some w => visitSupports run x l w
      | none => none
    else visitSupports run x l z

private def acceptEnd (m : ℕ) (rs : List ℕ) (z : ℕ) : Option ℕ :=
  if jointTest m rs ((z >>> 4) % (2^42)) then some (z >>> 46) else none

private def drive (m : ℕ) : ℕ → List ℕ → ℕ → ℕ → Option ℕ
  | 0, rs, u, z => if u % 8192 = 8191 then acceptEnd m rs z else some z
  | n+1, rs, u, z =>
    let x := z % 16
    if x = 13 then acceptEnd m rs z
    else if 13 ≤ x ∨ u.testBit x = false then
      visitSupports (fun s tail => drive m n (rs ++ [s]) (u ||| s) tail)
        x (supportList m) (z >>> 4)
    else none

private lemma visit_ok (run : ℕ → ℕ → Option ℕ) (x s : ℕ)
    (P : Prop) (ok : ∀ z t, run s z = some t → P)
    (l : List ℕ) (z t : ℕ) (mem : s ∈ l) (e : eligible x s = true)
    (h : visitSupports run x l z = some t) : P := by
  induction l generalizing z with
  | nil => contradiction
  | cons a l ih =>
    rw [visitSupports] at h
    split at h
    · cases ha : run a z with
      | none => simp [ha] at h
      | some w =>
        rcases List.mem_cons.mp mem with rfl | hm
        · exact ok z w ha
        · exact ih w hm (by simpa only [ha] using h)
    · next no =>
        rcases List.mem_cons.mp mem with rfl | hm
        · contradiction
        · exact ih z hm h

private def MatchRows (R : Fin 4 → Finset (Fin 13)) (p : Equiv.Perm (Fin 4))
    (rs : List ℕ) (u : ℕ) : Prop :=
  (∀ a : Fin 4, a.val < rs.length → ∀ i : Fin 13,
      i ∈ R (p a) ↔ (rs.getD a.val 0).testBit i.val = true) ∧
  (∀ i : Fin 13, u.testBit i.val = true ↔ ∃ a : Fin 4, a.val < rs.length ∧ i ∈ R (p a))

private lemma addMatch {R : Fin 4 → Finset (Fin 13)} {p : Equiv.Perm (Fin 4)}
    {rs : List ℕ} {u s : ℕ} (matchR : MatchRows R p rs u)
    (lt : rs.length < 4) (d : Fin 4) (fresh : rs.length ≤ d.val)
    (hs : ∀ i : Fin 13, i ∈ R (p d) ↔ s.testBit i.val = true) :
    ∃ q, MatchRows R q (rs ++ [s]) (u ||| s) := by
  let a : Fin 4 := ⟨rs.length,lt⟩
  let q := (Equiv.swap a d).trans p
  have qa : q a = p d := by simp [q]
  have old (j : Fin 4) (hj : j.val < rs.length) : q j = p j := by
    have ne1 : j ≠ a := by intro eq; subst j; exact (lt_irrefl _) hj
    have ne2 : j ≠ d := by intro eq; subst j; omega
    exact congrArg p (Equiv.swap_apply_of_ne_of_ne ne1 ne2)
  refine ⟨q, ?_, ?_⟩
  · intro j hj i
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    by_cases h : j.val < rs.length
    · rw [old j h, matchR.1 j h]
      simp only [List.getD, List.getElem?_append_left h]
    · have eq : j = a := Fin.ext (by change j.val = rs.length; omega)
      rw [eq,qa,hs]
      simp [List.getD, a]
  · intro i
    rw [Nat.testBit_lor, Bool.or_eq_true,matchR.2,← hs i]
    simp only [List.length_append, List.length_cons, List.length_nil]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j,by omega,by rwa [old j hj]⟩
      · exact ⟨a,Nat.lt_succ_self _,by rwa [qa]⟩
    · rintro ⟨j,hj,h⟩
      by_cases lt' : j.val < rs.length
      · exact Or.inl ⟨j,lt',by rwa [old j lt'] at h⟩
      · have eq : j = a := Fin.ext (by change j.val = rs.length; omega)
        exact Or.inr (by rwa [eq,qa] at h)

private lemma chooseNext {m : ℕ} (hm : m ∈ exceptions)
    (G : SimpleGraph (Fin 13)) (eq : ∀ i j : Fin 13, G.Adj i j ↔ m.testBit (i.val*13+j.val) = true)
    (R : Fin 4 → Finset (Fin 13))
    (maxi : ∀ a i, i ∈ R a ↔ ∀ j ∈ R a, ¬G.Adj i j)
    (size : ∀ a, 3 ≤ (R a).card ∧ (R a).card ≤ 5)
    (cover : ∀ i, ∃ a, i ∈ R a)
    {p : Equiv.Perm (Fin 4)} {rs : List ℕ} {u x : ℕ}
    (matchR : MatchRows R p rs u) (lt : rs.length < 4)
    (hx : 13 ≤ x ∨ u.testBit x = false) :
    ∃ s ∈ supportList m, eligible x s = true ∧
      ∃ q, MatchRows R q (rs ++ [s]) (u ||| s) := by
  have choose : ∃ d : Fin 4, rs.length ≤ d.val ∧
      ∀ i : Fin 13, x = i.val → i ∈ R (p d) := by
    by_cases small : x < 13
    · let i : Fin 13 := ⟨x,small⟩
      obtain ⟨a,hi⟩ := cover i
      obtain ⟨d,rfl⟩ := p.surjective a
      refine ⟨d, ?_, fun j e => (show i = j from Fin.ext e) ▸ hi⟩
      by_contra! h
      exact Bool.false_ne_true ((hx.resolve_left (by omega)).symm.trans
        ((matchR.2 i).mpr ⟨d,h,hi⟩))
    · exact ⟨⟨_,lt⟩, le_rfl, fun j e => False.elim (small (e.symm ▸ j.isLt))⟩
  obtain ⟨d,hd,hit⟩ := choose
  obtain ⟨s,mem,hs⟩ := support_complete m hm G eq _ (maxi (p d)) (size (p d))
  refine ⟨s,mem,?_,addMatch matchR lt d hd hs⟩
  rw [eligible, Bool.or_eq_true, decide_eq_true_eq]
  by_cases small : x < 13
  · exact Or.inr ((hs ⟨x,small⟩).mp (hit ⟨x,small⟩ rfl))
  · exact Or.inl (by omega)

private lemma drive_ok {m : ℕ} (hm : m ∈ exceptions)
    (G : SimpleGraph (Fin 13)) (eq : ∀ i j : Fin 13, G.Adj i j ↔ m.testBit (i.val*13+j.val) = true)
    (R : Fin 4 → Finset (Fin 13))
    (maxi : ∀ a i, i ∈ R a ↔ ∀ j ∈ R a, ¬G.Adj i j)
    (size : ∀ a, 3 ≤ (R a).card ∧ (R a).card ≤ 5)
    (cover : ∀ i, ∃ a, i ∈ R a)
    (n : ℕ) (rs : List ℕ) (p : Equiv.Perm (Fin 4)) (u z t : ℕ)
    (len : rs.length + n = 4) (good : MatchRows R p rs u)
    (check : drive m n rs u z = some t) : BigHit G R := by
  induction n generalizing rs p u z t with
  | zero =>
    have full : u % 8192 = 8191 := by
      change u % 2^13 = 2^13-1
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases small : j < 13
      · obtain ⟨a,ha⟩ := cover ⟨j,small⟩
        obtain ⟨d,rfl⟩ := p.surjective a
        have bit : u.testBit j = true := (good.2 ⟨j,small⟩).mpr ⟨d,by omega,ha⟩
        simp [small,bit]
      · simp [small]
    rw [drive, if_pos full, acceptEnd] at check
    split at check
    · next hit => exact jointTest_ok m G eq R rs p good.1 _ hit
    · contradiction
  | succ n ih =>
    rw [drive] at check
    split at check
    · rw [acceptEnd] at check
      split at check
      · next hit => exact jointTest_ok m G eq R rs p good.1 _ hit
      · contradiction
    · split at check
      · next h =>
          obtain ⟨s,mem,e,q,match'⟩ := chooseNext hm G eq R maxi size cover good (by omega) h
          refine visit_ok _ _ s _ ?_ _ _ _ mem e check
          intro w w' step
          exact ih _ q _ w w' (by simp; omega) match' step
      · contradiction

private def Clears (m : ℕ) (L : List ℕ) : Prop :=
  ∀ s ∈ L, ∃ t w, drive m 3 [s] s t = some w

private def provenRows (m : ℕ) (xs : List (ℕ × ℕ))
    (h : xs.all (fun z => (drive m 3 [z.1] z.1 z.2).isSome) = true) :
    {L : List ℕ // Clears m L} := by
  refine ⟨xs.map Prod.fst, ?_⟩
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact ⟨a.2, Option.isSome_iff_exists.mp (List.all_eq_true.mp h a ha)⟩

private lemma joinRows {m : ℕ} {a b : List ℕ}
    (ha : Clears m a) (hb : Clears m b) : Clears m (a ++ b) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (ha x) (hb x)

private lemma solveExact (m : ℕ) (x : Fin 13) {L : List ℕ} (done : Clears m L)
    (hm : m ∈ exceptions) (sub : (supportList m).all (fun s =>
        !eligible x.val s || L.contains s) = true) : ExactKill m := by
  intro G bad eq
  obtain ⟨R,maxi,size,cover,avoid⟩ := bad.2.2
  have empty : MatchRows R (Equiv.refl _) [] 0 := by simp [MatchRows]
  obtain ⟨s,mem,e,q,match'⟩ := chooseNext hm G eq R maxi size cover empty (by decide)
    (x := x.val) (Or.inr (by simp))
  have h := List.all_eq_true.mp sub s mem
  have hs : s ∈ L := by simpa [e] using h
  obtain ⟨z,t,ok⟩ := done s hs
  simp only [List.nil_append,Nat.zero_or] at match'
  exact avoid (drive_ok hm G eq R maxi size cover 3 [s] q s z t rfl match' ok)

end Four

namespace Four

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor0 := provenRows 0x9c0a122848b81230903482521250c0392244912066
  [(102,12620815405704801218582718330728733027736927056769831540798623534650726666754707467569325629502642054459716376466348264252459957592979045426401377845465904273490958542025074376245554740080935876556881610840879139291820168404),(114,12621491727026016936717174507827743800581376477951101631168050977833249559259459672676104583100095721188305991485058175041830670765317146208337347090336118853227535372586555641797477270290335020466157291331239699403059467474),(326,1312055783561300928982204214064983062501785585989804880090464401624760367022210673878557874249805915152701691093),(2130,1316003134144016806067266864658852125435929294195458942557940102870951370769705792837625102813892886813240202199),(2370,1316003134144016806067266864659393060005425397831717280311571982602916272570069914711725849452349321316251162327),(2578,33129134185546007687415176449378740040203030840239633196393471430816819164301566209807500772871713658230936862150341135691964060437270992589608949431794118572687244639261089965651820304437219724591459902351901991123149321406450980345931402540580267628140884325539145383198398272664359609844428467605896793424),(4646,29263640914325098027623155704915313963595013265868310753513937283789493883235478307851001779843818248886551557687068735383790239920700191828770124058051522633338999783926578105142866993391668876079161749107797456871984165076),(4658,12620857241332962883520235901837946252838850170049249619826545376023097593620416060546891696140161386920900016432053367560800636402147503210740070693263520706360034245492353885022453595521974816877362172474718244559109451986)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved0 : ExactKill 0x9c0a122848b81230903482521250c0392244912066 :=
  solveExact 0x9c0a122848b81230903482521250c0392244912066 1 rowsFor0.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor1 := provenRows 0xca08a24848b80a30903282621250c0392244912066
  [(1417,30405610415746521534841292415727584017584168731862105825317525822729604280720026729532894773499704772163614231758176851281212853141051038534123747970796989717580224458932387687051787194505196287613601740333572588260739638492954320280161478769417400128079037027650960877770320096636695253321422756295591182792951020257256413201162143779539285703511924764082953065774275951628001139591299220248201647632150919286228902966580552332919478719633184978471280261532963931357333014487702097162380720397066273214705695578318247441830361440421636605926576545917195995),(2193,468960541129527835286964527845375294387553042004173421237179085992867371687581784564499484437632249823855018139708451005695251723329069955364289730939559885411102816114325021480450266231653719140929157857493935805297471755996408328539144106263756643020350009515000265691268026940952166878810122359141740481182285674270807398981666592900251846390314803629963211890514740916751749),(2569,49768937380457434996276203895108242960016092875138073165526462514363085807594475699193666788231305819922873739392167807337586109294361003580268234306808083901696494947431661009127845712980130920315681061398268051812180186690418903629695552859618957439722955575387426865993030509704297990842085897397867224460),(2577,364065714581638481347396294441676033346534445687701608948302722824684168199733145787616656545412508398122105582526488363208011655202401116258563282910934311055288024391369683728574275220442240163544756464629969)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor2 := provenRows 0xca08a24848b80a30903282621250c0392244912066
  [(3209,43885803122595497883349064551666223916672988062099617768820577425715944547884212623886457105287425435356646419180690427071804463614160860028173085629750457665848447207510547786185682999040379076072424597965711727348825588413050321579303664156248675087202437874124821036297045442718477901922539272775093821131960922034388468739282845012829641037955461494762173517787269813574180438700220481242367066162284927655954813177652754502530030163111986390340737990201457944309326726680229360679880623886851260556267233995253603330071503949065960174299147124449301976),(4361,91799245391136134512957403214023868717726663261416318616061987288182885117621219009542737885378166790911033437616748576681114671753896245820169650949430033223086720442578949679500373451865408300152297090958696822463465189360807652314953837970241906437978111198552532810639946358433111110482211643424979398073),(4617,62986626480403193530549712410302324541540333964934821018294756151997661932262595566532863217263321887795917171366124367345105189216974975676549634765202100709065189824843168330101208),(4625,2663184136735899311419975595723366128997971849111655168249568387005927203836927483245327867161478400569932757201)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved1 : ExactKill 0xca08a24848b80a30903282621250c0392244912066 :=
  solveExact 0xca08a24848b80a30903282621250c0392244912066 0 (joinRows rowsFor1.property rowsFor2.property) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor3 := provenRows 0x8e0a822848b80a30903482621250c0392244912066
  [(2162,33178751140237),(2193,33184929856333),(2288,33178751140237),(2577,33184929856333),(2610,33184929856333),(4625,31394155082584141075442809059824894239324031830373188174722882931650523415282454161476437880813267),(4626,33185443818829)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved2 : ExactKill 0x8e0a822848b80a30903482621250c0392244912066 :=
  solveExact 0x8e0a822848b80a30903482621250c0392244912066 4 rowsFor3.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor4 := provenRows 0x940a502848ac1290483482541250c0390244912066
  [(1289,44771857267981128526705874399007078627257802609722494856710514499068188397644751765357306417189846),(2313,4460977172538889454745263416998278279911320571897492516310981958087563777036782168672967386971570208692873118297764539893273836580924145881),(2569,25807198695933),(2577,25808916683837),(4745,25807198695933),(4753,25808916683837),(5257,25807712679101)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved3 : ExactKill 0x940a502848ac1290483482541250c0390244912066 :=
  solveExact 0x940a502848ac1290483482541250c0390244912066 0 rowsFor4.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor5 := provenRows 0xd008704818ac1281483284541204c0191244912166
  [(1161,2050290595654389208136089093444120705443006020823220955155538432131583252716509463831894561274406868789622393048809558480967517240218291579111060614449661564316336212307770706654906594323209677939651422883789274159724846365211090786613922241281704188088905804543085210533834034222965962515423326854697980307109893038691026306885111921610109237100919558536987316907005771277640718800693633238),(1169,2050290595654389251314065010239399620418664550271374343756888652465720812956268076177557125278176956629948781615533521470795105038217961919664524963598936610355295017894334750243447683441007656559929448912628321485637422864413823483764595057547717796522924042894790047527472493871878093106956957177291809492272099713109343830347352131006317041506608329952992549001854920594715829407279869909),(1200,900887867104430530241201136307116213076679214931514284883664340638907642508967970084973685709635277602992990160),(1224,899548788397899083183135482599068096357917037426998615967050566024731214727066866645005707576878460904933435600),(1248,1366564654834621679856235076091313514669654218377666820140193372067773272552818293595820817233470872235829378728738162862910131893328214916707587970183128),(1328,14734064033450858785331423937103740425142461711930317410626163210065203965566541616415286127200943591874243265390266634347554879139307895287634744836821599762639894523333090452561992002323225560738095450882348233230258114653020415403530008273752898650037901563545420913908922535371907045229794878606035746220904117491369127889)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor6 := provenRows 0xd008704818ac1281483284541204c0191244912166
  [(1352,14734064033450891995282509042583647539813957048206646548831144490110460505929322704868409474698834264209352172794610071626918948739216760864849954834800817784106063239364391466544295510997309097470052060123261737891638319652635127716336656656952991238628567749993638326791004275008257788638762134111960926834526579605293772754),(1376,246066123240325082386179995261316026428852465649611100862147815436500053937410705747770650076330808917037539713566454523959196657844701396928788093640038843824181710573993751103573926984727580060726739100446886765443927268947987195927735392017525121351303794329355461001815378313892759952025553126375238783405069762034398817622225727441),(3081,212179932604050517487546498315821295417200837433310729754834652430618387473120396113445181551355769406193419152225719815277174789151679369032829833105076665597890906699885149086393981699247167498303604420967984874196736434590608587945429150862758176964543197068441759422858134743),(3089,212179932604050517487546498315821295417200837433310729754835240851954756868052081494749470921086303843614340877910866580267385820482551260486005659663064316903418215170518031369428921757500639410108831197417304306707895933945388919017023594838032279330564055803307088938727113943),(3336,8353274007836602028855257265729706560219694398709366586937834236114550792701349331483965071828546548054187770571718937431575001382925313804133830933774770440231585291750388541371332291268152115179993180056566472536881566971743434365740057108598935224968817889337389276314864667114576335527888752403290116239314)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor7 := provenRows 0xd008704818ac1281483284541204c0191244912166
  [(3344,6277652065017537187499846316357179802695352948730862568804165900894673383527979297798466604184991681443832390319594772849717975399800177798909108480894730748737729921150291214896848753093746414520765952257208670107621797446280304254210013390586448044906180440630925095418921451010395405708386383994893297819857)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved4 : ExactKill 0xd008704818ac1281483284541204c0191244912166 :=
  solveExact 0xd008704818ac1281483284541204c0191244912166 10 (joinRows (joinRows rowsFor5.property rowsFor6.property) rowsFor7.property) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor8 := provenRows 0x830a602430380622503284621304c2191244312066
  [(102,26043991926093),(1122,26043991926093),(1200,26044505888589),(1248,31344255954833626541246525990582157787982080540143937181798377790674289019900481574536168474641624),(1586,26043991926093),(2598,26036577162845),(2610,26036577162845)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved5 : ExactKill 0x830a602430380622503284621304c2191244312066 :=
  solveExact 0x830a602430380622503284621304c2191244312066 5 rowsFor8.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor9 := provenRows 0xc608c84830b80a22503484621284c2191244312066
  [(562,26631728593421),(1074,26631728593421),(2150,26626182833293),(2598,26631728593421),(3170,26626182833293),(4614,26632242555917),(4626,31390713641160301894013742304652034255328297010201674955082355822489443648829480604083646981630672)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved6 : ExactKill 0xc608c84830b80a22503484621284c2191244312066 :=
  solveExact 0xc608c84830b80a22503484621284c2191244312066 1 rowsFor9.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor10 := provenRows 0xc408584430340642503444541284c2191244312066
  [(102,39565914262861),(200,56056313282205442641404384407680461401464465574029540920489140740392299220893840330246483381682904),(1122,39571610659853),(1248,56056313282205442641404384407684303014391652415178085086925540937618646388259257908209361523147480),(2630,39565914262861),(2636,39566942167181),(3650,39571610659853)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved7 : ExactKill 0xc408584430340642503444541284c2191244312066 :=
  solveExact 0xc408584430340642503444541284c2191244312066 6 rowsFor10.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor11 := provenRows 0x980a122848b41248903044541244c0992244912066
  [(294,214820727822920046584835105888317553769543543749928124099944323774572971636467097276277125525834454277550067652309174893061332),(306,19520180220701),(432,19520691269533),(1316,186080889514501749855274831534499853287700544077574425044584560477120267982632937321247943636534940553986640351041495918853335),(1409,19520177307037),(1440,19520190721533),(2322,19520180220701),(2449,19520177307037)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved8 : ExactKill 0x980a122848b41248903044541244c0992244912066 :=
  solveExact 0x980a122848b41248903044541244c0992244912066 8 rowsFor11.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor12 := provenRows 0xe02822848b40a48903444641244c0992244912066
  [(102,36617341657549),(294,36623158893533),(306,36623158893533),(432,36623669424205),(1124,36616313711885),(1248,36616313711885),(1316,36623155461709),(1440,36623155461709),(2098,2992097093773807106729121354215835523275655659013612453807083486439705501535762361055305918369043347242629941406518196635162943396876025018807670140125420838471731893062181013700165895693052702975356012810883325058531699894958775493040470941139000538117784615491994019759279117714227637868694539505305973824191339585336038942192556914447829080167509751991869758218773887327244464020299981015),(2146,311040753483730827436034242822421140754308725930325809714280675242150400194600603022942253212762207040179225520549898944408755739075094074032878188408405457308713035133230045200548851014556446320771706044053641280436205073335871304142177911867953828096233858214930160599519722711),(2224,9042547707669441487297273657008328613331476106533544384841842546712819144869012733937286597041473045035205301069994733448869196332543160551522529440207157724487752671133049933375490639389583426444398327009466691057975334811805353619233339855650077157733119088291087164722916808957354856828903681453483601571496654578857363772531777606810199210890349948059446643180861289979658245156594761747957308719732694)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor13 := provenRows 0xe02822848b40a48903444641244c0992244912066
  [(2272,421180367293259564843178153069310129039629620874513806675789778937655457035467408850645400647153763164932475362129825694455951042354838393378563273945007501800881664768401442379711036334066662551005451894332900212354233361163305181063171206753609752743044441576083752898848472173722030373638701009541344380598475021853734843600683788412346084321628047318195133463203254698864101871666271276261092562301071189699910879703728112122409838843438487715260202416041004399720924842246218528024763629313066503980286523729662117686873372965679112617544291169439049046126259433040527559248561019142712408062171829755839698319390866576856636850785884563959511398256045042337040070511790318137508707448361018041621065326790665674629284752931039133283110713321567690509086761917633633875382988295788448358978042689491)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved9 : ExactKill 0xe02822848b40a48903444641244c0992244912066 :=
  solveExact 0xe02822848b40a48903444641244c0992244912066 5 (joinRows rowsFor12.property rowsFor13.property) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor14 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(401,29206825215683260605446821628307640378633880288684771919534169089811693940567506821051226646625700209147743976731224204750645212882381328060849188826681635218642347354555879759858939460411412290029387589434256780232497944437506221121157536702850029130363643757720874833615296461902312886369171148938656275610174732873286679913243177546635698229721765110789254837282888773922408402052546324492564460726248670531519800541721986593443851373057605634875999465285890640318544104425422385570038720912738063162804653414786730858225456293789588329842505141487135923645041162460181613166527375874213927779062312480852862621998132508175073799199363062716731569553571040667218715181610405877424544110804855749521178369446667211984822299616180203661554051575351905469234664325391636226320096507208478778968273707426180535526682331933128244889951063077049873424883326564290822623983542190945050354084509979788953428124996237739531532434747767888898099492127298514953745797672064017366492438857113476833062716211260308197904008363250036959331291017092426697181118212302726103688357282039165629228083795375071738993629666915710532703909212908242945785589045475901831251674146816883359857324090086098329679295192668397015251644048974407746733433736711825329336222129162740647854765575102452146723122964668343718103137258103452526821631709186281166594782675054358222129178338785219132703833071122086826052015465294212403077195705127648610880473137226031473432133304796141516659595729071931642134461241696954831703965919688304117647817151314318817659201847010953169178018886509033706945993508914679135141853321661972100859383297844380075252579334840281246866653671813032772531776998168292977621340204994190017477127462448095533984068182311207942261161140573817563945103670938344410320325)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor15 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(1161,1031511662829862089125790995854443245328870410875074627422581224010095781341256098892931992704223375283494863759484984423501390969321567803758587927240951220009133445076730247453599123559510367973059202372651096401141895825190836254663026632072688016785490419045677793477915705202818218579874095551543043063897953881711012814913173112232909117747725454963406460739846009149441208753379197089685551327468147690969883072830750603438957520837544361575689657889703221543540053918042480184227262900992746954707335343407956299205597988545179280399340768835454554389768395989013386959587469488977018372183109999277038820735916305513104865710251404468797279011480958070314880218723537087558918593965260151594664994421880121754061683669068059957083952352528680255386569465411878647498350307723470535778429892719637435798921413985670620682938065861658150830478266820284151265331033736506551425259427249693941505337888713713277237106543115927845596196047721116957373377679202249446797067772622035775204500499785980533307252971874009550359211497083384899711135787546182229341751349996337160301265954675880964745984290680810098302865464486740540492298806169612279764395596803278604910779200143323179848110159571352875588370741475787458555558513811395641140674418836849423255790715960995718306430545991053459532390829036747421816216326747217570884264027109207173625111877725277074285060779996533348689209101186223136832424981580144175613755738517102936653345580805541026739260466535159735885556213015324793896554869048254483373122084441971281314039144104516529962701457372742036914881813377390545934347087408768293179851206515979334550180970117745098644208795023397227589833251743979702562621908252119813448101003050065414047023108039779680610157770985795946346707757661054599385399090544448609331576867939447514945081940924604810088790240257216149705108973250512891621962624049745927731914418003187682673304057917391775613972423306749006031431187052984003772645246525084805631147470230)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor16 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(1409,36003897043760462664543561520835704759970780469383757801808351288918051148056031306721555718693915559899676328026211708409820071443784699587426409601760440181798857511078529294863909233324692241297465047268929995337407264294835009600377917101475502893735946924184582105593288495291067291080450565104040371055143683137916631434788481073135230895797190641639247334756581679368996281658843138814524477946168010968759431269739408426797175992373587727100839901371750569260528448533355846393433072696715842448302500458633461728919397557412715335785273649219061022060386145414703987282694651432638984500609960224034498960576357372670125708557206784344428606165219710991670914913203283941236844669004450483769398306751051121653262710232577856536211959974222705463120342346588307278999374456338754872630024641250784395589527028150725824551422898000168384034580261404993636303976165760699581911774132260784391301147299664333094975443535199165068382150655449912263744910996644501759753988114818796617963475741881984090717508045588919878159593261766513479905459348285505952485740707014174606064497140367895727355921900428373985971423373751014945550267165284761632226954134857812597165156399096084240808080278627271025237454169947218607524539735160187052956690904223625484035617262488424439721787834889438263159869945502043194195045180757506141718123493542853254153839778874550105279416855942443953593455225776822838977203454274478994619589443915994877427442565417729352355879222781080240352495323349970544337746042392901814198170352559598938831134137444649455706841359638127225131658262605517549021582829308618472978333542990350662516662751898404183591167873437176384542367502915144708903741093419577402052422724141073869094295655801099020573649534878782690622164148012569892621604)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor17 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(2185,49711272923092137582604541612385489546460590449597688604115799480501334764614701212374882376968850617989359875962873660138962126123722300876282230498802387522632442206433879290764240378161897713532485936058696522218569760825660909465666231938176733827114397138058183206835817928893976629976183863393904517104365056455401094618986900297811412676126575916738283511301445831266737599729136189655133500158420980478235039673593557589460632783330130034482692487654721828378869273253982929023335237704108471539232439527909852122926484558046014515207958254187168893526739793313610955453481487009859147486854710247302243033771931300703742091719225336742533152095155911489912398855798224585809303074257934742439748547713042136147346847137541393697562576273649923582285310209307348929137325989885369162838858174606157985629440025926412218398050146282552296536123332714207222179248790181062795579054508725906816464066625312773759791846569128312707754845602838347058863428524464302388271398659055546777489753812466899378332148525227667726389602195008174890334796696255338712607249973152509438520347900353706008016847958223702710821141772419027542017880943005101478348622218867111573250166971906252689621082833250895177947128880475786847807017930804786163673663554470436776367223848341613963094710604381459934184137691859156813764776727649572848064617135141651442051331811549921432282152731405059359578869551900640091530780648858353747001361920536747114924160022366157818459608691034721421350244631457426027223979971000566292113777060273073189815122572009544654249096098238858917918823782310275370346913494623971190243330389516318678243056329949808386115112909789044415210153276626762357975914055662029481792307308828690142584958204861731073455172859655297162728370259700677579823430)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor18 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(2193,2039229861176962088659034529760822926078479760971192479673961571458447188124963035783623030528172447414445553398005490274627574051434121256614771585415092950953925289170384014527707015660404531855999976374003564607175450964296211142378938265162288795562681314417410076300995874526759695789538660492388174126531517252723041007756819584168777510971875554544477116825334459018727955363240034503083524405960356711181740324859428956547458649285725572233844205315452937339787535212096318949696913466828103321240684092834247811151156147811212568250785524085862416963644046133817059397601294990078370559356317810647039243830964874925168924727585657455639287682677202914978042942631555460129496058849363162335584597755557297890718479075152344586746327680569889700025028720406987233244871162365432626317263415790290413908974217504977693733846583984532655847273586742710819289335864988270236828193533576472317205423883658770761342757328164205048034106734095472324713241160396939433091111599429752468019534200319883839199320118633953783441807462744166635881466448985842927239751865401769528565752411815807158302958382265005248173889903279163334931168396926139506207424088545491312096869378051014429468290383407905353980726590076041349302586041764328916767020934001752108858183365338420313732500605780304050304911739686363528658045930844672061900544356915738608473316991782852848172832749711440635303308294017804765681449042353222274374501588061995514974377993669201971121312105266482974242556056968586578502563848571341012861068536820792691328714551968522995925219318736911300814361477485373801718920891350979337094706631777064708912958247164810035114623090696405851926206467646768686672353898660175474654916214723573984041942711176034494122561160095168511069547265086765927122134145345197032454230924219240411866638027409856491822959500797367022126542100369754809669760299013635860886752594700113464402802815743471138618765218965655260553991596346922086008936544082837801833178518979)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor19 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(2569,20303430008508687969158499814285713002463315884087897969664573756706928650911129463981609430425447603343191838256459801222261043599452141909885955808043765570187755082583690808342546178361338794510418341626272806233046959724190288622762617296562050309215029498561816219255079272592031038003285341559020690679547692375412989999051288225186632072754899631153880888609943997801713696607183991297828257209211384597881634702647166013909788056982851661698865162336751725043024255700878296664637749240259878854599537209849914728243156928022738730264755486227193782225097437772117596630946594000115228599468321166700967155494714555913470345020910528387096091753799219949879813583125617044469010363440461315268520523107144253687133573768272324697219295763751048530801076968420815780511604274736001521082742740178392953154592121303354525250080789362029471592763900975813310704963351965585444270778694621757803747477563961816632348006342476352207190824899552235622935677011284721155528699668049189087961480246370053537032047864705560909282396220094024281012861095693221574813429322120558716880743185988656475491914430183973080557169312650098505177952455714092767576134955708138571491734722560865466909197599123554373092118754502212385756350896557266353118031229308028921779121665344916989977676317219432803381026120294982410164074943966772634044056468588714586707621760885068995121252399435265975114657353472679827554156733274051219283282721658381915637274944261313770235454012407361592997763768563630629612562454544741748854937793007203860027273174984099303531135514151793588835765401830143040036581663525991573830833739698825608810748807116761090059868368547452530837624582032564951858206753514779189142417443800406483624038891633817110068571406584527917002956169724694336624484)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor20 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(2577,20313336092582400366188864043862735737734008687159538489159544872149457046517319740987707308640400210819699773474766759572925795641391917763626388162200006549660586422044619152761857115404321709793034515264129654227866008999437378512704810283331116930955668498107281841974756984424865602219362812395081262724191456111153611694851923164877769214638384341989717210610086949615805263904999394467634960482360396273604655400338972981867684243706956800618997055373683209616747739755233615647634595668516395107149792972792511436389252356168540931081711317086493348567309812989444910652717469872525563610401189898078061038676459973955312284207650157817490804898617820432047066538977288894276624964127864863339692107277950308436030604061607720491462844836508887579335420448046448396326498911158531760433538487357534127901734914213543958110186419980538716791564527446466843285369432072322586737518150577205857967936338164444869390538187294287495031074031907521560524338162831945132824026968675811728758507339185668407881207793214267539595080288224888861454129765379976758673623744135817312293707512052741783888409538012988468529942979277147052233701664035777265050641490258226517791078306959989142804405440889634630732242923175481642501669531800653236431591684726621228485015735425184587917129720369397645493834972739692267583696795064354581301790142023970349421122992333295962236691642571410123860098877623725485070045859937387647497898743594260290696752732709700671366316131481403771242463155132153128168599103854480495052566860963012694812743234754967979261182001974039327167751165132208130744553166015591760377684053090402687040180021629225466695488631264425356615601727593687152698038830023297525671277375751991267222144215813956193099267244730449449646460050452760161119507)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor21 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(4369,3617642161342131247637517855395159100828186408661609073327963842649443090465394027963556528964398185288741917274590714306427615410403383046995101262628336349852754883587413930576927324354997242749931790392331668168833074052384333897869920237791452822827572456524387032430248069069753351418862060216981412612646104083928432926699739021806149373091482837079995416694002472588947426685425005477268033757959674146833351666301819773137711887246608391650423359029193466013890772709471391132737643926151408442613437907475153647296408319320015681866085940533648246901012296089169431720243679181068809488780016076846228107546496145215603118927269531043286655954396488594046949653875790899134682290556696182494588932866150328189639019746438150089579335145002472760323562398095174162128566833722197807463025595006461385564782297991291516407576725675397292338131211590279892915630202526594792095322008080360136122577220114380818823154883152354716795326364132985147959286850154822709556683047017422705023098703983321400889751928735696417717660540936055064641699154779135096099195864227012450230619288044616031254952281165785076598338886911707112920218352529181823098798977873098759639866204275207377621464028658365642949824120981905717141554776859141291465700196520185945946596233431987875407836279318977001841297698887208307027845750950274252078079462707324504619377122313934425203387361123777274745728234066943635491242103878882442226854813529534962433799735581856715774438285720337558863682124430478708517073555045291657648005262314338900743304823023237141093611999662962926145260175160439071166776991381541948164670951120644042227658977408133807022200828132602127114077916198226770179932144850399878118558865526262356025990647171302873632231471249711581840215099831946735431797841555016145811321002894600644562448863871253580876043060707815552858135658998419728957172149336568696671957179800310341038801668835552034879955673511403045613713988532962154234375366032945361752166661489)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor22 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(4617,1590303812323712892334698496784853908198679688795712733954188049357853721977716287148643165757420639256316530186110616482936336114503930146335246350563653686455797782012859968768435846295889667598092702090212941687735120743024395100953406653904137351200080111837678224000404862161203652839745767064308777980909470422640930839994404803188571447427198954603899933786884702130109362973356852496632397174685828449503306820092625124641783619159026255806525832564900922965503630403503917033333446400024068721864927517301655879948215836405796011129532650240909747986395120762495459000223541654235337932147704470146388516799151632595801143129430525518125978317422846812871579477332186549431169037187235658499379087448156088132001543243683990890032422804521498195531900892254254580047670878854359615551248847637371363490412595724247020169802214569276041694805207575350800936342331984883585531898113583328456478957148498707153446143015446256753638535652109423794605636733299714213926577263607877113741075005497582188567139312892427207984302873263361515963179447961063468285009875299688660996230997782938665599780478811400570232071646677242632589385418069025285986341149771118550665821817002770598600519051246973756134886627809024663232183194395888767838209148164535980617448982987933002068878457839293994259723719410734519695742605116592137578549324874269677771167465686233471854469964238138800342430760754733937880217613944183248957855643193455201098180792457157143595719570082195388709597198257240388617359041013497248380492779098664377788487268506445229891572450765359081371633371273888599980939526237152612830840234608470473912976212627698639257939120379423344112521639317878125754588798294533018109938179442263656802654019092543200970459601654123566941068968148911289053529757954400008663085752837297210431807593135042814219797130703155668828079496432306019054800136848722772063743593387497797969208363996850081100549110921771733705832358585179505378972216778287880427416495938)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor23 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(4625,45977711628982417891905713755936600653515276979279317377091683689212727543946737958488983862220627344175456952304683746391288094262514213465204315742655830966527262488568320782116946537295525154295254623115374629484623500963892409307495169936167358377856394903353758701117579892512941592139201324599525871095156800771897409408183967988049255970784985626444916010518596956425440167994691720266738524657942722623194682573532201925519575080594043656591262131540386783171054914128540231433664101732733678461745978671306237489069489129948722510171267523522517201734047914396128531842108172346107271980898795983212420840203399178786109048463500792660182241011713418263698884250691427035574871726160895032603534022658569207171735993917639166941589855565200733726377892706785866801023818972631465488587911214448465312745804270434823577513328817251604687536387086383096151019567613889984807342079940736687214035950466468503519013624431455798404881886274632247563675080261369679997692106516339224206932535215860041481067480577515061456776039097265216325359909187174158147009595357159608166103345066889567521032128990650957026727401234181163412214154363114502028771560096617152393492270511378542887798618743974628739195738596090952890595302784693030817548702395739877317364806420416131702324150722051230254351236492887269941080007783864267405066508876790303139624325963544460341337488862211881878114758360211657953929838945316361512280590223836350496883968901618252647295631953252211621416637954382658623975439152433575570007772750415567770718806039602580930921763207744939135174700065269052877428995189196386445667155042140472008977705562321519659157865828089285841660857734357742579153332317875681221764414099289607552523413588604331928202247964670907014381201514884564826156337)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor24 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(5129,50247819914719240835624731557748124120174088660981614218027366710157775578586940798132922817853665015719291454530052324941194388308160700309713658532571244478436411642642871911679316331706817127869822834622211436505314791717480469678853014633761517405483151743047650408699746224364103011106433827663464234442694346074320527513701748077788886922875603266802069775867754253602807304957741890273519208262997292049318873800756403678430037822958689176480792160514609980057049621734428441473422413644583785838463153222148079401512323127192768647256410904093119382317142354118800714857486887701480086798666410137878158682041121484797346850301043093442897635428740713834792534459285813236133568961562350813744721654302592571270156689584202749299132279630525892389457309130828206529249633616231809336355097314071120390476402573954653388755482491731074559231454061191598524684943213895386744781939401787817765823849005434499743051304256841585549355544705751050916005656571750918422580579985078766932291550028083512858153843848850882366000934262107513857181765512443365126854644213466823604057885280172803466751368389958948043975815956139096492371424068660165225718051366602688106636757660310747717785837583514944687764723426479495321621721233173952434185448787915408170495624216158440391376514615173223293062830536750802961437297823145832787942562214946892808076258718718300468667272070652896715714240466208755995120707108668023757186920854902513371867579040128232353181339015708237172135573469043575554162074423213248394339370191306773476042835424828108256592559843180359743332628445837204277791896011836752113665803935400147403596920754155780766146536007826788356662227127208075135507146817767211389270271861543964122581385628288392238349817679862730195614003994784103794202994)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor25 := provenRows 0x8e0a822848b40a48903444641244c0992244912066
  [(5377,47048156369234750704305781800877052133241940421445776081506193863034572141908563236323619026370065074837421740660488238809997251205082062270123687419628761194365942767914044713079089362719866423423366091726658493492289090116559921860655369056563447002158396373010328107575733426813726832195245779544402360925680579949545560940879196663636524243159747002193354749681616704031209388002988953889406320077548689781855295517116967128688566604752810519610832349690851496389014360223226346706486957335779309837856734425282605755048794771673432396125931605615199007824679479020173668243795005965122572326881209591606700416853396979556134823496011544501970992695499582352066142445435770657226238894773165814043062454768359946781782654836446476095637918728984583984942750978485795194922224781884190778869077017892979494421562487311228956953023532636906826593322473935234030135232302162162768639562783441663074839607050036328943229685387103883346428468425896420275171237552233045146596865002285315841086435481334674222438651455581475906721167184559809307031840778489970700759360784396023931038397154976222251604392445463331478756279906176360205568733276800750303616795636135755615823091054079954986808685201600492824397425577333782932703130124529509006297604693394435172745013476458260022613562229983786516589415641481099086530242937825455745126695867014666374434054682642343288280823409519895304220822980620365511848280264501823125553218473131052968323345845330938205413949708478103775333378926697499028052516751157600776843295376956413861167124482196515009953457327201769796483441745897416982752234084838651122583901621630562431297403221043455487884536637484606150290163350526048727513458276218606923075895368991980610245190285030264029947614996572372165665505894804228929973523)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved10 : ExactKill 0x8e0a822848b40a48903444641244c0992244912066 :=
  solveExact 0x8e0a822848b40a48903444641244c0992244912066 0 (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows rowsFor14.property rowsFor15.property) rowsFor16.property) rowsFor17.property) rowsFor18.property) rowsFor19.property) rowsFor20.property) rowsFor21.property) rowsFor22.property) rowsFor23.property) rowsFor24.property) rowsFor25.property) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor26 := provenRows 0x8a0a022848b40248903044641244c0992244912066
  [(102,26210515681757),(294,214820727822920046584835105888317553769543547833486666988500963776779172513353817494293777636089241937885163499895331163204052),(1124,26210515681757),(1316,13209135592911348044819530230250741275006475754163662990961609022037976454433753489323023800519818027205557233353241128836798950684165899735),(4358,214820727822920046584835105888317553769543547833486666988500963776779172513353817494293777636089241937885163499895331163204052),(4678,26203070773565),(4684,26203070773565),(5196,26203070773565),(5380,214821018604184388129318556193917774212689296486633619749136930235380972740857158102373949006680905914503646878839536957778388)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved11 : ExactKill 0x8a0a022848b40248903044641244c0992244912066 :=
  solveExact 0x8a0a022848b40248903044641244c0992244912066 2 rowsFor26.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor27 := provenRows 0xf00819411a1130e0183144521284c1191245912266
  [(1169,122980811752058576329040593361942278165241332787027262709228500599003519787843473613860017801486422256746220140894490359756198710855612529404080610212283039552015383581478267226210039484999511229891873839353144),(1297,8438716816863285639607545424552681468604443091976855492091748135760826251938359451430419294711499183577366644383516840950064152999141739415460423561488902057260688962686453618066509933895041801943),(3209,122980811752058576329040593361944086604196959741295072790718837962149907465443874319834977782102822401499602008144575218553815274504451373577510085356585486490911782334050044031651030419482167330856730765856088),(3337,8438716816863285639607545424552657385728091707570738028173246448161408990738815853883163171080813546659962894412917754416787498813508348652346889745716123475851684937990649995282259776150822575831),(4233,14841604140942804871679558225061782897045633637826115258402484421552890860109444152449312967233054426249873404529923154368453797693893223481729173893352523642836317968783160830390823749972691673364648643190903923078982018457530930984719150356028738263856864292358004804831732895110),(4241,3932566119081956566959128204155950463026828581593961636404084907631306561576071538712528183662413068080373590485)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved12 : ExactKill 0xf00819411a1130e0183144521284c1191245912266 :=
  solveExact 0xf00819411a1130e0183144521284c1191245912266 0 rowsFor27.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor28 := provenRows 0xe00819411a1120e0183144521284c1191245912266
  [(1169,16911406643122585367906072313736665182727757016026746372324361003900200418765896291427254874881343785387875311874278189399039191655717916881860954212793337639344832700021863505956313815223520100635336220348684524838846993887189773397272035267814656770667848125627231323653020973561422215364795363425548632533),(1297,25579544259512673256156988453218621527295672517222942330675834364768229426104196253386461737899205597750438079205464337682583825236263839630691521086638053190423916954178851693107494861475059338104416212368357676605640662743),(3209,1218460529790497367372123329149826383471120407673378765692563597750016652714874206709811021779742417372104828194487627757064628160219147352695935248505769647432741560609973717301195815140892722243196814789501556130709431784038702177065381500587806123847456199606475220768932188991532097413387336090760638848250396360320550127399746005002068106050091492579844361572),(3337,608860206552478963161506956292419522251577086264106660111967370971422325479304090032653051715943219574760831120803256574884092603568250249526016320572932035712055980659728313179375765604118355410986111927507705443046482408525672347459287),(4233,16903022182855661744375099568766335509195447329575928075416649308946204386713133635082441387089886740546262014317560756308838718694003089030821927910748992381842109051105551381119939324688245303259517145274876938244683081605769674585996780577399405265280557677876168819616892686479682797775481220636746214822),(4241,904497120285143175676088227694439947820386934441233771047973032570601812755128302135184013438327805594582411733)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor29 := provenRows 0xe00819411a1120e0183144521284c1191245912266
  [(4361,1165058518055662145631320746048992218764232237988847092373193482064388506954858999861949308116808831541152321664538627120258825144837883910962077408038755254436688237489681313215586098903),(4369,2659098441252170415087711179492946955122924792101564826283464744154482227047470097100727943302808308542512064977)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved13 : ExactKill 0xe00819411a1120e0183144521284c1191245912266 :=
  solveExact 0xe00819411a1120e0183144521284c1191245912266 0 (joinRows rowsFor28.property rowsFor29.property) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor30 := provenRows 0xe20889411a1128e0183144621284c1191245912266
  [(1169,25580202788634612731427881623441154059587552362056126549469008842687846239660595625924559786013759196625755642251807704219096348155455595525469614778489239733892988153324586071250057062800076413591104006803076549359109508536),(1289,538162459282226486108369296491259810742789983095262684375182574222104839306875414953355857263730132703896596698394285678036601901329358820296598792717757266123148581687521914203891980624880462127427115491709143),(1297,541438227311693648304978663263862801095424513433076254981808608638655355598447639780964414865946776231462638331191194413563347735742415494252276036060039431174839249377067761148626044076156365838185770711175383)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor31 := provenRows 0xe20889411a1128e0183144621284c1191245912266
  [(3209,48018643406694060688008634795974549204789373890457925103962953878186088361405085891515713840333702613550066771752293961153898627953940689043804076569055242731609822415363250348616086120321178892874460657185958264979999076892915259987176826348518192139929735269589422301266401192800621739374657392165396964417108562552528239402596892959278388863832301426817023796321171787910082992706759691321291552727105636981001401215798763455464218120721217438679878554481369951820975066649530182556711469139041759475044796357775495290784107973596754183575557755199522933733220254870576994187264158659810817152758507053647199441475574595158966360695923333149527964939255488398248956210122376064904812204399872908070925514558963539464079596778056148237476173133819519633068539813511780732619775380932773756780364750447518393991889924338663551760643878011294198730012728216613687307010028285394185541997631859176035879914964792625922908949220713401033372861228184339137802902228276883737498190979471926234039138615482823671267653768972355282212691682175192268922434537995355260303239771715097266228902188463091199140434346937277237670321856557469958686674213),(4233,25579588049765260158580840477214650278286112750035787171344540782807873595448169759177659656262145550375999510671568483985194998442302947466486880974593348285270441088348708080823313790214410597861861931584614558020922084792)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor32 := provenRows 0xe20889411a1128e0183144621284c1191245912266
  [(4241,374125062941091859791949322169333267783507094806061877166487001424455216080035365945160475625869268110875133729327751365274415727633353012848386722829489865888158151129354806742015889887672805347503712272114131),(4361,538162459282226486120807146078727459928960290204452853372918452833552935780779633548138420144924040062353127519381772522361031958501215712547540554150236299193947738881367185717775302952358499516657663055225303),(4369,73409703423126788523600510126268173362218007670811385426252231152005720622576714854390826647948990221691800744027369290190191736827984770987937732113091122406076010205699198054133201)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved14 : ExactKill 0xe20889411a1128e0183144621284c1191245912266 :=
  solveExact 0xe20889411a1128e0183144621284c1191245912266 0 (joinRows (joinRows rowsFor30.property rowsFor31.property) rowsFor32.property) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor33 := provenRows 0x812b1021191120e0183144521304c1191246912266
  [(562,24519302179119469180000181963754142980567421080616102498869556612368840725479911397092699669589880877515863018436997833196814616762222279562491541602421871876490909234365882779004205722893731503104739307217339289473712147715957995501956338958951498878722698760607190821538580871229026663975026213005424715734),(786,890829825673703345867379581448231293252408720580330685855805409425873802283307605235694751390217879201895456284386336072249941234599974925336654082857069301529268681172997210023244773605371609472317273050515426206981410713145207740013275),(1169,16836891216363143186009684259070177325793387394546045615372040573260312743444078897307123273252973881300157209955202982572603988382103059547901782510792194120551799819030843149282236750354432383943703793730672538389062727754922514297489869753812357228396912452286444929333771476948361731245214627982485077267),(1200,900958388092338869148548360518378918491476214783571697718491038954432264891132999407867971271051441345150670800),(1297,123174036010560916829197640944683762732232695027696562384010862872389301820737609655879819135616401760373543574747229371520943945346991874489689448840831279456262439955094346565526593685613207061561556619415511),(1584,18739572299044503040053758912287612496701523629848524586453651551956293828434906798655162667196369),(1808,18739572299044503040053758912287612496701523623126523357016270887360948667021051095723522930466769),(2193,5165749086394118976967732983788375775711827344746417562112224225019924124495267125600266443803461775104561906420962939311059121346750710294444906202330282311798443083526541081714423339943259397073)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor34 := provenRows 0x812b1021191120e0183144521304c1191246912266
  [(2321,37788070862569098599823470504557749482788446954818736897606415410385565514207513120438603032157137),(2322,1431512832776092921445891927580314378112234566447616643651287986711123854539151255416725954991440840281823391918026385647159632721711437130813521282073827790644646286369520780292125124809272570783787871894577754689587819422860261178201476481713430918495917886025585810437583925284030561033582638802)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved15 : ExactKill 0x812b1021191120e0183144521304c1191246912266 :=
  solveExact 0x812b1021191120e0183144521304c1191246912266 4 (joinRows rowsFor33.property rowsFor34.property) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor35 := provenRows 0xe0086440ca20c2e04832444a1244c4190a44d12066
  [(2086,148733559596810480790796938484978858651364331153920456495294818085499379249861674096067851288537378890454627185078594001202979011641854347939017771502951816101660119574150666635401868105875353792036465054901807253972738801637181420465635477007750221156),(2098,49867728122798449069163247224218693609273064100839772740022328130189829183363124416041805044511602092417521151823522227180587375360792814097904432810548207921568654699516639047725128207346149071334468215434635808585573537375664527869290350725909561777664343166133514682694100464588977605348005376145209870809),(2310,50193162053157293706430645212094428957144837826774256142596787618524017993889119405930098814601462130693119254317814101393561305925155220472263801610638680200015722978973029582686013294315101914912206604353686689912701782076385742692623320637206079666196741423072631542216117946558259111792364434472355892442),(2322,171340997002053983961363998931678260532512011443307978574503405024810567131220142034363422908812936343468909391274584497465652887828112520092912056690939191112805773891137229822534554106507731691273645373398891876894318970938649654034523926865950068296568401712700818),(4146,12655610450390105402256969814951153764274065705324988923146555951787731346625646253415356867897355509691230585745678684911369688546798665818689509729550564936069556247320862693200380204781274989477325460137486730444606997723)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor36 := provenRows 0xe0086440ca20c2e04832444a1244c4190a44d12066
  [(4198,144675187417432069947343672692593800836060645702015324354898126374137506031821661800723355698244528356660825696397976889880901392478618158546501338641329384690360974103861480665533499570720160547036988299822572233157415795614711422171850488315139867315088089431243857682186196805920779239136660829699067465531450381236750577592654851209305119018486420465369827550121791584504003135580468022205053716382197342198339670185420361076317473985150350702745573023175007657535079319255376997376497154802582105688125713159414574734911359694416031295885017278940403383208690258897093491396554725128757315882979661682377597467612967407660539976810302945967990762411946009082631078317382751666973259846356862600140548124575443943149661066212005114610673922205953074879040386699965719438183269435594021750345430700089597490189664313507122531946750703080056920975195414078940056136700056811867692779786618078229988306737690533387161897118240827719548627323041350605557040524219931526586797357160642490514370563352365415550333134688006877252870434548550180482713743700805337357261927166349761014620654271647764152281801186461311772759342101537853974478742325089409783336232453350329493465227126102508247092682850956999345319401078745498558215755353423795393634937910397401325406174203871035468810273514494590971372697207547825130897910232900142056988653795434432770775677197005970480392329012987598159222070153117227496655196780530048183179704105671093036804660367538842264402418051375980020955)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor37 := provenRows 0xe0086440ca20c2e04832444a1244c4190a44d12066
  [(4358,37701653305291400791569609610535026552912040096233278480854300737886345690211059757530720422051201794134575534642353190782672107989654450594404341111203382331978894384792089375672333259683572700530144573332911748027126088923),(4370,37701064747675430442596689932396707751008620180215342294950558424521492709319952534811816393738753751567203921368292934094870678762343907864280943636937989442723273621929392511790026064424761340733228144533114525859254109915)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved16 : ExactKill 0xe0086440ca20c2e04832444a1244c4190a44d12066 :=
  solveExact 0xe0086440ca20c2e04832444a1244c4190a44d12066 1 (joinRows (joinRows rowsFor35.property rowsFor36.property) rowsFor37.property) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor38 := provenRows 0xc20908432120c2e0283144621284c2190a44512066
  [(688,6639590195277),(736,6639079244637),(1553,6639076232781),(1584,1311985719398204467810767009541741301700569785015150375358864587399607621037017783956627342392823679145748211153),(4745,6635097621597),(4753,6635097621597),(4808,6636125520749)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved17 : ExactKill 0xc20908432120c2e0283144621284c2190a44512066 :=
  solveExact 0xc20908432120c2e0283144621284c2190a44512066 9 rowsFor38.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor39 := provenRows 0xc808244890a242e08832444a1224c4191244512066
  [(649,38503895965693),(1161,38503895965693),(1289,38497053697437),(2689,38503895965693),(3217,38503895965693),(3345,38497053697437),(4361,63251496276380622633083756869405735616016923993376460801644643506685453401528982403254416918576854),(4369,69382899034088275690973970592544122617535959143140819078398529945253390617614942927835110851083990),(4617,35721967968301)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved18 : ExactKill 0xc808244890a242e08832444a1224c4191244512066 :=
  solveExact 0xc808244890a242e08832444a1224c4191244512066 0 rowsFor39.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor40 := provenRows 0xf00819409a113049138061991288c1991145892326
  [(1105,402773612595352241858680691056562763728049117569328127992072392489514641725944673838399146952678179449763350765468529894677251313403541336876646668804434952648627311422529040743811005070642101467942594095990602696789359660307),(3145,60879461023951464556228697360774374451492806503594197067729152131952232985039521980862622194532815591255863596685755276296463500593745758571443006097622629906444646048690862855241047),(3209,96847424350741209964123624942888297802368848605715293687623170246716293634773304157163293381941560480605499885697729736427536659032725293783607129079423764437493663614140890692644118),(4169,60857737930662911926194726839421200664164957462615654026760489605715825089310201364248139547911836250704758773501630958093990403754415405332377779119159878562877370350053223871864151),(4177,182376290810133439968817247871268413358816036012475842196298527043600856343418449365),(4233,96847424350741209627883819015373592340920171401440748753866641761025388525477657191299103421739335488014659575045187421468237788479815981670409715036294619875658825159281396551720214)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved19 : ExactKill 0xf00819409a113049138061991288c1991145892326 :=
  solveExact 0xf00819409a113049138061991288c1991145892326 0 rowsFor40.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor41 := provenRows 0x5081124219225241238061911228981b3124c92136
  [(310,1723544241523331315454538269404405036844450790539981060736567064969303137907210414144335238814324940885131295135316924820849648998367520666945542470165949071520211952969295137138284503335627412322254684384850339611038194997010860141677317766594551617472464362864991464847422792375750221222395048962431566040856611641142492),(390,1002989037807433487605364183038803551259229985813976280958350070850018102537759706447531463836774961338457302335260103030315957656792467642988269320535591596722357224995473674774844315324829007885976235252834806330865792250344901456510797817965980190933),(4150,179169486398520518702968796280618695577393861001043387227154555208969324198371302180815947159128003399990803517806529717847830144456691553304757762539879029576869120786017980824184949276755594099947611710598360),(4230,179170051290244171398826367593794262764718454995745617827441153373960950848545498146713637749193380229413364145174420819322615898998294635793409312964823290052277084980599060094872300425268159669303601214556376),(4644,124578401906542745672281104895393686315618600531050607167055538481993618977512870955994399426232119563006414063180955373243712302166905352752735744702156743834315191387677322504521817917757024899872056580954384594600141029949848463992795783204680070743681687415251989516389149309593821960155099953459871400223032578603509029507296402675090947036494828462997275332939345139112021334704342),(4740,1767271791638866243569958781970404658576365351205405016483247855128790792100647760617452761265155770721451123920)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved20 : ExactKill 0x5081124219225241238061911228981b3124c92136 :=
  solveExact 0x5081124219225241238061911228981b3124c92136 2 rowsFor41.property (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor42 := provenRows 0x8248090c208824860b80a1a11288921b4525292236
  [(646,121531899300231270388079565122188470615961664750514656024594944664610242435660738146646542417946857476947348985906539007170273066015415376823082080667201704574260601654759001109716387245245687999312104641224895364162026149522039004092762756639383383831300638889614101086134739644754233437568170866398026155721080100399684748322410974468),(1158,121531899300231270388079565122188470615961664750514656024594944664610242435660738146646542417946857476947348985906539007170273066015415376823082080667201704574260601654759001109716387245245687999312104641224895364162026149522038871860752891296772822256785516694303420535583957299216241657521122568650678874892495207519333191320276503812),(2185,83242207819275946466279529190707876024943610297912040792639448719743283473282592704647554784870241376324489427723171756898088212758938077649831922508771118675389012917873909444704101330987614273338130825141364783369312007030360267659000376492477274272532781681889747592200661585732801151788239391054914976839197374437826670161515429142),(2692,1767272212627762245461378525681194485466588952908095799840106240724750726221082972762230530239224614331522927315),(2696,2614909519899900790156056096990335133868944563953680956802032210832644075380093089881796354204459897994965978322),(3201,1767271995774976461941044841374460770047614141471840727514275372328695860860471810964459624806968036928314406610),(3204,1767271995774976387571362632259420393395949132635167637966928103355730529533062618716050407789072153643104384720)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def rowsFor43 := provenRows 0x8248090c208824860b80a1a11288921b4525292236
  [(4233,83242207819275946466279529190707876024943610297912040792639448719743283473282592704647554784870241376324489427723171756898088212758938077649831922508771118675389012917873909444704101330987614273338130825141364783369312007030360135426990511149866712698017859318148212601158765564885551757768672536241982359656735217005737382557752671510),(4738,2618658389467650718121719713296664434575759594527243882146697259661898785015831977135150299241865899769995094995),(4744,2614909303047114932266040203568561041798304743680752794963630897962058911681396650459022582589009673761799717841),(5249,2223897835406494660035091393705047849992139223732161429900173735448694649177433234091082925845367462082079403729),(5250,2223897835406494567751890394981906658724130307101137209807460916348759590512171824181729562890076692418375656400)] (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem solved21 : ExactKill 0x8248090c208824860b80a1a11288921b4525292236 :=
  solveExact 0x8248090c208824860b80a1a11288921b4525292236 7 (joinRows rowsFor42.property rowsFor43.property) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem allExact (m : ℕ) (hm : m ∈ exceptions) : ExactKill m := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solved0
  · exact solved1
  · exact solved2
  · exact solved3
  · exact solved4
  · exact solved5
  · exact solved6
  · exact solved7
  · exact solved8
  · exact solved9
  · exact solved10
  · exact solved11
  · exact solved12
  · exact solved13
  · exact solved14
  · exact solved15
  · exact solved16
  · exact solved17
  · exact solved18
  · exact solved19
  · exact solved20
  · exact solved21

end Four

open Finset SimpleGraph
open scoped Classical

namespace Four

inductive Tree where
  | S (bit : ℕ) (yes no : Tree)
  | H (code : ℕ)
  | A (mask : ℕ)
  | D (index perm : ℕ)

private def picks (s : ℕ) : Finset (Fin 13) :=
  univ.filter (fun i => s.testBit i.val = true)

private theorem picked (s : ℕ) (i : Fin 13) :
    i ∈ picks s ↔ s.testBit i.val = true := by simp [picks]

private def trimBit (m lo : ℕ) (i j : Fin 13) : Bool :=
  m.testBit (i.val*13+j.val) && !(lo.testBit i.val && lo.testBit j.val)

private def dLab (c : ℕ) (i : Fin 13) : Fin 13 :=
  Fin.ofNat 13 (((c >>> (4*i.val)) % 16))

private def hLab (c : ℕ) (i : Fin 10) : Fin 13 ⊕ Bool :=
  let z := c / (15 ^ i.val) % 15
  if h : z < 13 then .inl ⟨z,h⟩ else .inr (decide (z = 14))

private def fullBit (m lo u : ℕ) : (Fin 13 ⊕ Bool) → (Fin 13 ⊕ Bool) → Bool
  | .inl a, .inl b => trimBit m lo a b
  | .inl a, .inr t | .inr t, .inl a => t && u.testBit a.val
  | .inr t, .inr r => t != r

-- Only unordered pairs occur in the ten-vertex witness.
private def pairs (a : Fin 10 → Fin 10 → Bool) : Bool :=
  a 0 1 &&
  (a 0 2 &&
  (a 0 3 &&
  (a 0 4 &&
  (a 0 5 &&
  (a 0 6 &&
  (a 0 7 &&
  (a 0 8 &&
  (a 0 9 &&
  (a 1 2 &&
  (a 1 3 &&
  (a 1 4 &&
  (a 1 5 &&
  (a 1 6 &&
  (a 1 7 &&
  (a 1 8 &&
  (a 1 9 &&
  (a 2 3 &&
  (a 2 4 &&
  (a 2 5 &&
  (a 2 6 &&
  (a 2 7 &&
  (a 2 8 &&
  (a 2 9 &&
  (a 3 4 &&
  (a 3 5 &&
  (a 3 6 &&
  (a 3 7 &&
  (a 3 8 &&
  (a 3 9 &&
  (a 4 5 &&
  (a 4 6 &&
  (a 4 7 &&
  (a 4 8 &&
  (a 4 9 &&
  (a 5 6 &&
  (a 5 7 &&
  (a 5 8 &&
  (a 5 9 &&
  (a 6 7 &&
  (a 6 8 &&
  (a 6 9 &&
  (a 7 8 &&
  (a 7 9 &&
  (a 8 9))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 1800000 in
private theorem pairs_sound (a : Fin 10 → Fin 10 → Bool) (h : pairs a = true)
    (i j : Fin 10) (hij : i < j) : a i j = true := by
  simp only [pairs, Bool.and_eq_true] at h
  obtain ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h12, h13, h14, h15, h16, h17, h18, h19, h23, h24, h25, h26, h27, h28, h29, h34, h35, h36, h37, h38, h39, h45, h46, h47, h48, h49, h56, h57, h58, h59, h67, h68, h69, h78, h79, h89⟩ := h
  fin_cases i <;> fin_cases j <;> first | assumption | exact ((by decide : ¬ _ ) hij).elim

private def hitCheck (m lo hi c : ℕ) : Bool :=
  let u := if (picks lo).card = 5 then lo else hi
  let f := hLab c
  pairs (fun i j => decide (f i ≠ f j) &&
    ((72057645653176374 : ℕ).testBit (i.val*10+j.val) ||
      !fullBit m lo u (f i) (f j)))

private def descent (m lo b c : ℕ) : Bool :=
  decide (∀ i j : Fin 13, (dLab c i = dLab c j → i = j) ∧
    (trimBit m lo (dLab c i) (dLab c j) = true → b.testBit (i.val*13+j.val) = true))

private def independent (m lo s : ℕ) : Bool :=
  decide (5 < (picks s).card ∧ ∀ i j : Fin 13, s.testBit i.val = true →
    s.testBit j.val = true → trimBit m lo i j = false)

private def inspectTree (M : ℕ → ℕ) (k m : ℕ) : Tree → ℕ → ℕ → Bool
  | .S x yes no, lo, hi =>
    inspectTree M k m yes (lo ||| 2^x) hi &&
      inspectTree M k m no lo (hi ^^^ 2^x)
  | .H code, lo, hi => hitCheck m lo hi code
  | .A mask, lo, _ => independent m lo mask
  | .D j c, lo, _ => decide (j < k) && descent m lo (M j) c

def verify (M : ℕ → ℕ) (k m x : ℕ) (t : Tree) : Bool :=
  decide (x < 13) && inspectTree M k m t (2^x) 8191

private theorem edgeTrim {G : SimpleGraph (Fin 13)} {R : Finset (Fin 13)} {m lo : ℕ}
    (hfit : Fit G m) (hind : G.IsIndepSet (R : Set (Fin 13))) (low : picks lo ⊆ R)
    {i j : Fin 13} (h : G.Adj i j) : trimBit m lo i j = true := by
  have ne : ¬(lo.testBit i.val = true ∧ lo.testBit j.val = true) := by
    rintro ⟨u, v⟩
    exact hind (low ((picked _ _).mpr u)) (low ((picked _ _).mpr v)) h.ne h
  rw [trimBit, Bool.and_eq_true]
  refine ⟨hfit i j h, ?_⟩
  cases h₁ : lo.testBit i.val <;> cases h₂ : lo.testBit j.val <;>
    first | rfl | exact (ne ⟨h₁,h₂⟩).elim

private theorem hit_sound {G : SimpleGraph (Fin 13)} {R : Finset (Fin 13)} {m lo hi c : ℕ}
    (hfit : Fit G m) (hind : G.IsIndepSet (R : Set (Fin 13))) (hr : R.card ≤ 5)
    (low : picks lo ⊆ R) (high : R ⊆ picks hi)
    (hc : hitCheck m lo hi c = true) : Hit G R := by
  let u := if (picks lo).card = 5 then lo else hi
  have hu : R ⊆ picks u := by
    unfold u
    split
    · exact (eq_of_subset_of_card_le low (by omega)).symm.subset
    · exact high
  have bits {i : Fin 13} (h : i ∈ R) : u.testBit i.val = true := (picked _ _).mp (hu h)
  let f := hLab c
  have checks (i j : Fin 10) (hij : i < j) :
      f i ≠ f j ∧ ((72057645653176374 : ℕ).testBit (i.val*10+j.val) = true ∨
        fullBit m lo u (f i) (f j) = false) := by
    unfold hitCheck at hc
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      using pairs_sound _ hc i j hij
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact ((checks i j lt).1 e).elim
    · exact eq
    · exact ((checks j i gt).1 e.symm).elim
  refine ⟨⟨f,inj⟩, ?_⟩
  intro i j hij hb
  have h0 := (checks i j hij).2.resolve_left (by rw [hb]; decide)
  change ¬(match f i, f j with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr t => t = true ∧ a ∈ R
    | .inr t, .inl a => t = true ∧ a ∈ R
    | .inr t, .inr r => t ≠ r)
  generalize f i = v at h0 ⊢
  generalize f j = w at h0 ⊢
  intro he
  have one : fullBit m lo u v w = true := by
    rcases v with a | t <;> rcases w with b | r
    · exact edgeTrim hfit hind low he
    · rw [fullBit, Bool.and_eq_true]
      exact ⟨he.1, bits he.2⟩
    · rw [fullBit, Bool.and_eq_true]
      exact ⟨he.1, bits he.2⟩
    · simpa [fullBit] using he
  exact Bool.false_ne_true (h0.symm.trans one)

private theorem inspect_sound (M : ℕ → ℕ) (k m : ℕ)
    (ih : ∀ j, j < k → Kill (M j))
    (G : SimpleGraph (Fin 13)) (bad : Bad G) (fit : Fit G m)
    (R : Finset (Fin 13)) (hr : R.card ≤ 5) (hind : G.IsIndepSet (R : Set (Fin 13)))
    (nh : ¬Hit G R) (t : Tree) (lo hi : ℕ) (low : picks lo ⊆ R) (high : R ⊆ picks hi)
    (h : inspectTree M k m t lo hi = true) : False := by
  induction t generalizing lo hi with
  | S x yes no left right =>
    rw [inspectTree, Bool.and_eq_true] at h
    by_cases hx : ∃ i ∈ R, i.val = x
    · obtain ⟨i, hi', rfl⟩ := hx
      apply left _ _ _ high h.1
      intro j hj
      rw [picked, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hj
      rcases hj with h0 | he
      · exact low ((picked _ _).mpr h0)
      · exact Fin.ext he ▸ hi'
    · apply right _ _ low _ h.2
      intro j hj
      have ne : x ≠ j.val := fun e => hx ⟨j, hj, e.symm⟩
      rw [picked, Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false ne]
      simpa using (picked _ _).mp (high hj)
  | H c => exact nh (hit_sound fit hind hr low high (by simpa only [inspectTree] using h))
  | A s =>
    rw [inspectTree, independent] at h
    obtain ⟨large, empty⟩ := of_decide_eq_true h
    refine (not_lt_of_ge (bad.1 (picks s) ?_)) large
    intro i hi j hj _ had
    have no := empty i j ((picked _ _).mp hi) ((picked _ _).mp hj)
    exact Bool.false_ne_true (no.symm.trans (edgeTrim fit hind low had))
  | D j c =>
    rw [inspectTree, Bool.and_eq_true, descent] at h
    have he := of_decide_eq_true h.2
    have inj : Function.Injective (dLab c) := fun i l => (he i l).1
    let p := Equiv.ofBijective _ inj.bijective_of_finite
    apply ih j (of_decide_eq_true h.1) _ (bad_perm G bad p)
    intro i l had
    exact (he i l).2 (edgeTrim fit hind low had)

theorem kill_tree (M : ℕ → ℕ) (k m x : ℕ) (t : Tree)
    (ih : ∀ j, j < k → Kill (M j)) (h : verify M k m x t = true) : Kill m := by
  intro G bad fit
  rw [verify, Bool.and_eq_true] at h
  let i : Fin 13 := ⟨x, of_decide_eq_true h.1⟩
  obtain ⟨R, hi, hr, hind, nh⟩ := bad.2.1 i
  apply inspect_sound M k m ih G bad fit R hr hind nh t _ _ _ _ h.2
  · intro j hj
    rw [picked, Nat.testBit_two_pow, decide_eq_true_eq] at hj
    exact Fin.ext (show i.val = j.val from hj) ▸ hi
  · intro j _
    rw [picked]
    exact (by decide : ∀ j : Fin 13, (8191 : ℕ).testBit j.val = true) j

end Four

open SimpleGraph
namespace Four

private def readTree : ℕ → ℕ → Tree × ℕ
  | 0, z => (.H 0, z)
  | n+1, z =>
    let tag := z % 16
    if tag < 13 then
      let y := readTree n (z >>> 4)
      let u := readTree n y.2
      (.S tag y.1 u.1, u.2)
    else if tag = 13 then (.H ((z >>> 4) % 1099511627776), z >>> 44)
    else if tag = 14 then (.A ((z >>> 4) % 8192), z >>> 17)
    else (.D ((z >>> 4) % 256) ((z >>> 12) % 4503599627370496), z >>> 64)

/-- Remove both orientations of a proposed missing edge of the host. -/
private def toggle (m : ℕ) (i j : Fin 13) : ℕ :=
  (m ^^^ 2^(i.val*13+j.val)) ^^^ 2^(j.val*13+i.val)

private lemma missing_fit {G : SimpleGraph (Fin 13)} {m : ℕ} (fit : Fit G m)
    (i j : Fin 13) (hn : ¬G.Adj i j) : Fit G (toggle m i j) := by
  intro x y hxy
  have ne : i.val*13+j.val ≠ x.val*13+y.val := by
    intro e
    have a : i = x := Fin.ext (by omega)
    have b : j = y := Fin.ext (by omega)
    exact hn (a.symm ▸ b.symm ▸ hxy)
  have rev : j.val*13+i.val ≠ x.val*13+y.val := by
    intro e
    have a : j = x := Fin.ext (by omega)
    have b : i = y := Fin.ext (by omega)
    exact hn (b.symm ▸ a.symm ▸ hxy.symm)
  simp [toggle, Nat.testBit_xor, ne, rev, fit _ _ hxy]

-- Each six-bit slot indexes a single witness for one omitted edge.
private def edgeProof (z : ℕ) (i j : Fin 13) : Tree :=
  let a := (z >>> (6*(i.val*13+j.val))) % 64
  (readTree 1 (z >>> (1014+64*a))).1

private def extraOK (M : ℕ → ℕ) (k m z : ℕ) : Bool :=
  decide (m ∈ exceptions) && decide (∀ i j : Fin 13,
    m.testBit (i.val*13+j.val) = true →
      verify M k (toggle m i j) 0 (edgeProof z i j) = true)

private theorem extra_sound (M : ℕ → ℕ) (k m z : ℕ)
    (ih : ∀ j, j < k → Kill (M j)) (h : extraOK M k m z = true) : Kill m := by
  intro G bad fit
  rw [extraOK, Bool.and_eq_true] at h
  apply allExact m (of_decide_eq_true h.1) G bad
  intro i j
  refine ⟨fit i j, ?_⟩
  intro e
  by_contra hn
  have hv := of_decide_eq_true h.2 i j e
  exact kill_tree M k _ 0 _ ih hv G bad (missing_fit fit i j hn)

end Four

namespace Four

-- A leading 13 selects the missing-edge certificates. Other values select
-- the exterior vertex for the support tree.
private def coreMasks : List ℕ :=
  [0x9e18c8c6590cc86990809c1b1c20e104d02680cc0,
   0x27103b01da30c27813c7603b01d800c1b805c1100c,
   0x40f30764c10624c108b04a8c88688c286283181300,
   0xca08a24848b80a30903282621250c0392244912066,
   0xe20889411a1128e0183140621280c1191245912266,
   0xd008704818ac1281483284541204c0191244912166,
   0xe0086440ca20c2e04832444a1244c4190a44d12066,
   0x812b1021191120e0183140521300c1191246912266,
   0x812b1021191120e0183144521304c1191246912266,
   0xe20889411a1128e0183144621284c1191245912266,
   0x8e180f009c09609588548528309605503501d01700,
   0x81d871009c09609348628518311609505301e01700,
   0x3d0e280f838ca3851c28e2b815c0ae07800c03802,
   0x2992b0a26a2c4a1ca322a61531560ab0060cc09804,
   0x733c0a0e90e487443a4e22f01780222862ac09808,
   0x3719880f918c8c619c0ce3981cc0260dc02e01808,
   0x731c181e90e887443c5e02f017802428c2b809808,
   0xc20908432120c2e0283144621284c2190a44512066,
   0x303222ae0a84944823426405200630c2a82a829818,
   0x8a0a022848b40248903044641244c0992244912066,
   0x830a602430380622503284621304c2191244312066,
   0x940a502848ac1290483482541250c0390244912066,
   0x8e0a822848b80a30903482621250c0392244912066,
   0x303222ae0a84946823426407200630c2a82a829818,
   0x383222ae0a849468a3426407200630c2a82a829818,
   0xc808244890a242e08832444a1224c4191244512066,
   0x303222a60a0c94682142c407200630c2a82a829818,
   0xc408584430340642503444541284c2191244312066,
   0xc608c84830b80a22503484621284c2191244312066,
   0x303222a60a04946823426407200630c2a82a829818,
   0x303222a60a0c94682342e407200630c2a82a829818,
   0x383222a60a0c9468a342e407200630c2a82a829818,
   0x383222ae0a8c9468a342e407200630c2a82a829818,
   0x383232ae0a8c9468a342e417200630c2a82a829818,
   0x980a122848b41248903044541244c0992244912066,
   0xe306282a81680d8f806402c00303282a82a829818,
   0xe303282a81680d8b806403c00303282a82a829818,
   0xe307282a81680d8f806403c00303282a82a829818,
   0xe303281a81680d89807403c00303282a82a829818,
   0xe307281a81680d8d807403c00303282a82a829818,
   0xe307283a81680d8f807403c00303282a82a829818,
   0xe307283a81e80d8f807c03c00303282a82a829818,
   0xe307283a81e80f8f807c03e00303282a82a829818,
   0xc706c83a81e80f8f807c00e02b026824822821820,
   0xcb06a83981d40f4f807c00e0290a90a3422c21820,
   0x607303e0e338021911508d09825422c26123121920,
   0x9c0a122848b81230903482521250c0382244902066,
   0x9c0a122848b81230903482521250c0392244912066,
   0xf00819411a1130e0183144521284c1191241912262,
   0xf00819401a1130e0183044521284c1191245912266,
   0xe00819411a1120e0183144521284c1191245912266,
   0xf00819411a1130e0183144521284c1191245912266,
   0x5081124219225241238061910228980b3124c92136,
   0x8248090c208824860b80a1a11288921b4525292236,
   0x5081124219225241238061911228981b3124c92136,
   0xf00819409a113048138061991288c1991145892226,
   0xf00819409a113049138061991288c1991145892326,
   0x613321e0b311800f118a0d09850c83881d03241980,
   0x1c301e8b1487503ca1c50e1780bc05e0340a409c00,
   0x9b0b18a64ac4a1ca322a61531560ab0060f409c04,
   0x6707483a41e40f27827c03e003056034262611c10,
   0x6707183a41e00f87827c03e003052834263011c10,
   0x6707183a41e40f87827c03e003052834263411c10,
   0x18b0c986a43a5e04f02083482ca28a280783441c40,
   0xe02822848b40a48903444641244c0992244912066,
   0x8e0a822848b40a48903444641244c0992244912066,
   0x2b023826422a2c229224a21a0622a222a23221e00,
   0x1f03386643c26063032861431460a306603301e00,
   0x2f029828c28a21a20e28a28a09a08e04a03a01e00,
   0x2f02b828c28a21a20e28a28a09a08e06a03a01e00,
   0x1f033826c2ca29a2b22a61531560ab06a03a01e00,
   0x1f00f819c3322661331660b31a60d307603b01e00,
   0x670c581cc326a645325622b1060c4384643c01e00]

def M (j : ℕ) : ℕ := coreMasks.getD j 0

private def treeCodes : List ℕ :=
  [0x12d035831cd55e1669cf2d55dd6f83a0d747e9d641bd53255e1669cf2d55dd6f83a0d747e9d641bd5355e1669cf2d55dd6f83a0d747e9d641bd532112d035831cd759868c0add27509d5409bd1c12d035831cd74bb6e638dd274bb6d9ddbd1912d035831cd74b13f481fd274b13e826dd18259c0d367bd6130471d2d4db13047ca362da12c758bd40d70,
   0x2f628f0a05d4c53daa04ed4c548861c0d77f725f49edba750eff590cd8750e518a6cd764c53daa04ed4c548861c0d775e6eef6cdb3934b6e3b5d6a750efe942cd8750e50c58cd754c53daa04ed4c548861c0d76c5ad19acdb389bf50df5d62fa88eb727d5a750f0964bad8750e5b961ad744c43ece8f6d1b3eee67b4d17971c89ca1d878e3351c8fd732f6751367bd4c4c1b41fcd130992aa80d81308e4dbe0d764c4c1b41fcd130992ab52d81308e4dcb2d754c4c1b41fcd13099e4192d81308f072f2d74758ed1dff3db758ed1df12da11fa0e4895d911fa0e483bd322f628f0a05d74fd582814d674fd576334d574fd6233c2d42faeaa9d7fd6bd7e2825ad91b651ab71bd81b650f20ccd71b3a6e5a8bd61b39c09919d51b3912ca79d432f6751367bd09101e6d62d609101da882d50910287910d411fa0e4895d911fa0e483bd32c0,
   0x12a79a976ed12a7945d20d746998a048d0812a79a976ed12a7945d20d48231ad88ad08712a79a976ed12a7945d20d4822789f65d0798219e0e3d78612a79a976ed12a7945d20d746998a048d0812a79a976ed12a7945d20d48231ad88ad08777c86fdaf3d6512a3976862d129e85a4f2d746998a048d0812a3976862d129e85a4f2d4822789f65d08612a3976862d129e85a4f2d746998a048d0877c86fdaf3d65772fae0533d74129e85a4f2d12a3976862d24287c75fed80c7b6b1ec70dd9747e475b26d37473760773d2746998c7d5d174c634131bdab,
   0x1d1ffef0abf400001da5403b4d7400001e67b5dcdfb400001dd9b3a8bbb4000000000003627800001d4d82fb147400001d43773ac5f400001e8b7d185b3400001dbdabb7bf3400001d4b93a1def400001d20b50c467400001d2a80854df400001dffafbf293400001d4b93a16e7400001d488ec875f400001d73b36d397400001d4d82ede57400001d9e078724b400001e12aef8b6f400001df3a896647400001d2971c02034000006d8f193e47400001d66ede9693400001d55264e8334000006d97c3f4f7400001d3397c7c63406580005c05800000006400005405000004c00180004800000110004000004803ce3400000000005403c000030b0000005c000e00000000028900050034000000020000758000030000000600014001100b0000001030000000000002061000020004c0000280003000001000400009000002000000000000007140001000d,
   0x39155e1878d3915590b9ad76f703e35ad475d36ba2d8dcb39155e1878d3915590b9ad76f703e35ad4b7a57133fa7dca39155e1878d3915590b9ad6563f0f1dbd475d36ba2d8dcb8391390aa98d390f21213ad76f703e35ad475d36ba2d8dcb391390aa98d390f21213ad76f703e35ad4b7a57133fa7dca7892369c9ed87390f21213ad762bd3a756d4374ac226c72d674c7d5e917d976f703d621d57483692fdad27526202f9cd10,
   0x1d447906bef400001de769f3c0b400000000000459b800001e2439af15f400001d74b81be9b400001d4bfbdfd67400001e70c66cb37400001d72eced877400001d4a5ed907b400001d43d6ce6cf400001d7455ab80b400001d4b996f6d7400001d9d403563f400001d2080892f7400001d733e0897b400001d4aaff44ff400001dc370d5ac7400001d2a8652dc7400001d9d402ecc3400001d2aaecb3034000000000004a678000004c1f18583f4000004c21cc7bbb400001d2f49ddf27400001d2febfe183406170160000000000006000000155130000000170004800000000114000004803c038d0000000160003c030000000000b01500030000000028900050038000000800000701300d00000000600014000000000800010300000000000000610000200001100028000300000100040000900000200000000000b007140001000d,
   0x1eda8dab467400001d836829e47400001df5439bde3400001551fe52b235a108165f2e8c417c000016f620ed167400001de6fef5d73400001d31f5806cf400001d44592619b400001d2f69b9c97400001d74de1e447400001d4bfbe31e7400001d2a80b3def400001d7421820f7400001dd94fcc367400001d74de1dd3f400001e102c808ab400001de5fcf40934000000000001b27800001d9abd83daf400001d2b0897607400001d20519870f400001d676ba6cf7400001d9a9da80b7400001d207ca5ecf400001d5d37a0ad3406585c00000000000006400000165400140000180000000004d20004405c00004000000003ce00000040034c2c000000001600034000000028900054000c0000080000070004c02c00000060001400120000080001030000140000000061000020000003c028000300000100044e009000002000000000000007140001000d,
   0x39155918c9d39155ede39d6e57580e6adc439155ede39d75d2bde166dcb39155918c9d39155ede39d6e57580e6adc47a571ec8c7dba390f2cb789d39143e7939d6e57580e6adc439143e7939d75d2bde166dcb390f2cb789d39143e7939d6e57580e6adc47a571ec8c7dba789194644cd87390f2cb789d762bc81e36d437481df6e1ed674c7d5e9e9d974c7337cdbd57482bb621ad274b5a39fb1d10,
   0x1d74af7859b400001dedff0353f400000000000499b800001e95c7b231f400001d7c5c67973710ca1d5aea4401fc00001de700577f7400001d7bc7c145f400001d5597453cf400001504eb9a8a7400001d7bc7c1443400001d31f57a7a74000000000005627800000ddacae21cb40000150521dec0b400000ddbe06963f72d0c69661d88017f2ea61d950c8401fc00001d208656513400001b6fa55b99b400001d31ccdf36f400001d8ba343533400001d67682d44f400001d43ffdfadb400001d20aed886b400001d2d68e7ec7406400000000180005c064059500001400000000058000001300001244001500001000000f00038000000034c2c000000000001034000000028900001300c0000080000070140002c000000600015800000000800010300000000f0000061000020000120002800030000015c0440009000002000000000380007140001000d,
   0x1d74dae8b63400001e95c4cfe9f400001d7c84f5abb52cca1d5b2a44013ef2a61d950c84023c00001dedfed1e3b400000000000299b800001de7005433b400001eb19415593400001d55974540b400001504eb9a86b400001da6d9dd627400001d31f57a45f400001e248da727b400000ddc409608340000150521e0c9f400000ddbe06cabf5e0a716e918c041bf2ea61d950c84013c00001e188c2c86b400001da6d9dc817400001df38cff4ff400001d8bcbd167b400001d671a83d6f400001d4402c5417400001d20da4bf6b4c572e69219c080fc06996000005c000000068000058000054001401900000001300001244060000001000000f00038058000034c2c000000000001034000000028900001300c0000080000075c00002c000000600014054000000800010300000000f000006100002000012000280003000001014440009000002000000000380007140001000d,
   0x8074a512963cb09f0,
   0x97ca6bdcfd097acdd69dd74738d30a8d62097ca6bdcfd74f6a44a3fd2c097ac2412fd7469f546bed5097ca6bdcfd74f6a44a3fd2cb78c0fba3dbd776d61d1247d474f888c6a3d17469f54691d08,
   0x25cb8867fcd428e92e35bd7593571ee1d87592a95d6fd77591fb8ecfd65428e92e35bd7593565a01d87592a8988fd77591fac9efd64428e92e35bd7593612a8fd87592b3691dd77592059a7dd6325d0f86304d4294b0ac23d090d5ac8bdd8090cad074bd7090bff38abd654294b0ac23d090d5a03ddd8090cac426bd7090bfe73cbd644294b0ac23d090d64d46bd8090cb712f9d7090c094459d630910eecca6da0910c9dd54d9125cb8867fcd42c7a248fbd775e570b95da74744ba2c2d874744adde2d7747455ae70d6542c7a248fbd76c5a00663da74739de150d874739d1c70d77473a7ecfed62fb0bb673ad5442c7a248fbd762cde30a3da7472f012b0d87472ef4dd0d77472fa1e5ed62f18046208d52624a8dbc8d430910eeccc4d1c428e92e35bd262274f3b8d792971b3c8d97476301f53d574762f5a73d474763a2b01d38262274f3b8d7890baae96d94c54ad90f4d87475825de1d57475819901d474758c698fd37262274f3b8d77f7f8d8d6d94bbbf68bc2d842c89b0582d77474d48f41d57474d3ca61d47474de9aefd360910c9dd72d125cc9476f4d775f9b7d64d576c6d8e2c4d4762e170d04d362da1afc79d20910c9dd72d1cb0,
   0x97d6274e3d097ccc8003d097d6e0a51d7494ba81edd45325e55f2228d3908904219d74f938303dd674f88a619dd543908904219d74f94300cbd674f895322bd5325e55f2228d746d5bd0bad4746d66a148d3a3908904219d5146118cceda746cc6a0c9d6746cd17157d59125e6ad9d9ad3909debd8bd746aa4b02bd67469f6e18bd543909debd8bd746aaf80b9d6746a01b219d5325e6ad9d9ad6b9c90586fd46b9c905860d3c393b788f2bd127226ba09da6294caf70ed66294caf6ffd5b7467f82c40d1025e5ea2350d746c028218d9792348e656d4792348e655d325e55f2228d48b87b5532d448b87b5531d3097d627498d9125e6ad9d9ad4820668690d4482066868fd3097d6274b6db090d60e93bd10839091b4341d746b6c8d47da788a6d9ef6d6788a6d9ef5d53908904219d3fc512b953d63fc512b952d5097ccc7fc7da13909debd8bd3f2cfdeab1d63f2cfdeab0d5097ccc7fe5dc090cca2ea9d1025e5567c06d746c028218d94b641a5a40d64ad586da2ed5412acfc2b0d4409c3c429ed374fa9601c1d1746c0281afd0872,
   0x2f35ba5fcfd2f6a7c8195d2f6299031dd75b34cad40d2781b0fa8ffdc77f236ebc7d97819ac5ac3d87819ac5ab4d763746d690ac0d12fa89643b9d7a5a743a56d07604c588b8d92faca8e6c1d2fa937f3d1d362d81e2b8d074763ca33ed275cb6f603edc749a73a86fd9682faca8e6c1d2fa937f3d1d362d81e2b7d074758ed49dd275cb6f603edc749a72e2bdd9749b0bd450d8672f3756b9b9d7821021efbd6091b05671cd03746d690ac0d1b7a558a8a5cd57a558a8a5bd4a,
   0x2f4bdd6ac5d2fa97f56e7d74f69816fad1942c2074f2cd74f6981619d182f4bdd6ac5d78c73c4233d978c73c4224d872f4bdd6ac5d7838a8c221d97838a8c212d8642b348087ad775d8724f1da1308e8a958d713083adab8d6542b348087ad76c4c54f31da1308f379e6d7130845ab46d641281ea19e4d3130b9e2632d758ec584b5d274f6b0b7d5d1775d873f4fd576c4c5698fd41b0c33d7ddd3c1287417a74db0,
   0x2f629a9b07d55a43aa689d74fb4ebc40d974faa0faced8746b5fac0dd7655a43aa689d74fb4df760d974faa035eed8746b5ee72dd7555a43aa689d74fb58c7eed974faab067cd8746b69b7bbd747468299121d22f629a9b07d76390c883cd676390bc35cd576391693ead47468299121d2c55a43aa689d2f61ee3ac1d746e3bc91cd074fb4ebc40d674fb4df760d574fb58c7eed492f61ee3ac1d746e3b043cd055da40f344d974faa0faced674faa035eed574faab067cd482faa982e51d76388da76bd378e5be4dc3d978db8f3f83d8746b5fac0dd6746b5ee72dd5746b69b7bbd477468299121d22f61ee3ac1d1bffb57cd8d61bffb4b7f8d51bffbf8886d46292dd9952d07468299121d2cb2f629a9b07d746d690ac0d6746d6845e0d5746d73166ed409798983a1d22f629a9b07d746d690ac0d6746d6845e0d5746d73166ed409798983a1d2c2faa982e51d76388ff8aed32faa982e51d76388f33ced392faa982e51d76389a045cd32f61ee3ac1d985e3bea32c3d7746d690ac0d6746d6845e0d5746d73166ed409798983a1d2751b6a83eedcba1,
   0x1d37130a43f400001d370d0ad4f400001d442db5bd3400001df3cc7b2ab400001d2337c063f400001df1718fd53400000000000319b800001d20da80b3f400001d2f69b6ea7400001d74e0ad463400001d4bcd89e27400001d2a5829127400001d442e4a0d3400000000000349b80000190bf7ed81b400001d5a5dae057400001de5fcf3cd34000000000004b27800001d808e1cdd7400001d30205c3e74000000000004a678000004c1eeaa0434000004c2fec02f7400001d2024cd3e7400001d22b090ca7406170000005800000006000150000005000000170000004d20004400000150004000000003ce00000040034c2c00000000004c034000000028900001200c0000080000075800002c00000060001405000000080001030000004400000061000020000003c028000300000100000e009000002000000000000007140001000d,
   0x4c246c424bd4c26f51ad3d747652e6eed4746c23dfc8d307737d56537db74b183f0c1d875f893f683d7746c23e5efd195c73802416ab11f9a,
   0x1d346445987400001d2ae2f8fef400001d4c24caa3f400001d9aea5419f400001d4470e4d5740000000000059338000012a2a4f1007400001d437455147400001d5291d8e67400001d9ab5d5667400001d4b682dfe7400001d4ea000437400001d2d6ebc8ef400000ddcb4d1de340000000000026cb800001d488be2e27400001d2ad197887400001d73b36d6cf40000000000026c7800001d2291df7a7400001d43edcd707400000000000493b800001d2d97854db400001d235d96e97405c00005805400000005c05000000000004c00005004800000110004000004803ce00d0000000000003c000c0002c000058000e00000000028900000000c00000800000754000d0000000060001400110000080001030000000002c00061000020004c0000280003000001000400009000002000000000000007140001000d,
   0x1d55264cf97400000b77ef0837f400001d373b63a0740000000000038cb800001da028a6fe7400001d4b939ecb7400001dcae5cc9db400001b6f590e59b400001d442509667400001d2cb87f597400001d2a80826ef40000146b555f05f662af1d58d04804fc00001d43773adc74000000000004733800000b795eda2d3400001d4b19f48df4000000000004727800001d6c33a876b400001d2a4c95a27400001d1ffd9d0ff40000000000028db80000146bd439f2b400001d20a65c877400001d373b639fb406000000005d60000006005400144c00000000005400120000004500000000003ce3400000000000123c00003000002c001400e0000000002890004c03400000080000075c00003000000060001560000000080001030000004400000061000020000100002800030000010000002c9000002000000000000007140001000d,
   0x1d379812c17400001d373b5a65f400001d4eb02b53f400001d20a69144f400001d2add318ff400000000000259b8000000000005a27800001dc3c00cbef400000000000159b800001d205dc5d1f400001d4e1c82b67400001d437737b27400001d2a808895f400001e115d1f547400001d719d35fff400001d4aaf91dff400001da31e55ba35b2d4248dc62904fc00001d70b241f4f400001df1936cd9b4000000000004a678000004c1f18583f4000004c273a8a934000006d94538e77400001d2e80a377b406000170160000000006005400140130000000005404800000110004000004803c038d0000000170003c030000b00000001400030000000028901600038000000020000701300d00000000600014001100b000000103000000000000206100002000000000280003000001000400009000002000000000000007140001000d,
   0x1d1ffef0abf4000000000005627800001d4d82fb147400001d4b22a8157400001da5403b4d7400001da028b42d7400001df27060503400001da4b257747400001dbe8903aa3400001d4b9f374cf400001d551aba2e7400001d20d204b4f40000000000029cb800001d4b996c257625f2e9588104c57c00001d7e519a08740000000000023cb800001e0ee97d877400001d2971c05874da56301069ec853c00001d2971c02034000006d8f193e47400001d4896e139f400001d548d604ab4000000000005437800001d36238e9e7406400006175800000006405405000000004c00005404800000110004000004803ce3400000000005003c000030b00000060000e00000000028901700034000000020000758000030000000600014001100b0000001030000000000002061000020004c0000280003000001000400009000002000000000000007140001000d,
   0x391822f854d4c5399ff99dc749ac505a3d67980b67b04d3cba987654321012f5b683702a594c116fa8,
   0x9848d88497aed50f6a411b2ead6bc6acba2984dea35a7a24dc57e1a7a86bb8877203a6ed50f6a411b2e9f6b4b16da2b83eb0cba978654321017f8cba987654321017f7c,
   0x1b48d4a0d0b400001d31d88863f400001d2ab78efdf400001d5aabed9cb400001d34870eb3f400001d31fb4b23f400001d4bfbe66a3400001d44592619b400001d2d3aa5c37400001959054f80b400000000000499b8000000000003647800001d538ddacd3400001d719ac31eb400001d722c588f3400001d4bfbdc86f400001d495f53a4b400001d29718cb1740000000000049b3800001d3401fcf57400001d2291df3ef400001b48c059c67400001d539f3a497400001d2d548340b400000000000344f806170005800000000006000000005400140000170004c00004800110000004c04000003c000e00000040034c2c000000058000034000000028900054000c0000080000070004802c00000060001400003c000800010300001400000000610000200001100028000300000100000e009000002000000000000007140001000d,
   0x391822f854d760cf69e37dc75d3649d41d67980b67b04d3a7b546013289c11fa579c14a28360b19f58,
   0x1d3738b2fcf400001d373b63a07400001d4e5cd04b7400001da73e0a8d7400001ecb4f6a8d3400001d233226acf400001e5c220c6af400001d207da39bf400000000000391b800001d2d09986ef400001d2a80826ef40000146b555bbdf400001da00018e9f400001d434bf8a47400001d6c3122bf3400001d4d7a47c23400001d4d7a47c17400001d1ffdfff07400001d6c3c553db40000000000046c78000000000004667800001d43edcb01f400000000000293b800001d205040ae7400001d22dc043a7406170000160000000006000000150144c00000170000120000004500000000003ce00d0000000000123c000c0000002c001500e00000000028901600000c00000800000701400d0000000060001404c00000080001030000004400000061000020000100002800030000010000002c9000002000000000000007140001000d,
   0x1d5ae677f174000000000005647800001d74cf49d93400000b798d3db57400001d8110d9d53400001df3d0ca6b3400001dc94c9de8b400001d4a5f072ff400001e179e95ddb400000000000319b800001d7c5034a93400001e2408a4c5f400000000000299b800001de58ad780761645c2cf298906fc00001d733e8fb1f400000b797ef0053400001d4ab020457400001e179b1c353400001df3a83007b400001d2afa570cf4000000000004667800001d4317a2d0f400001d4355388bb400001d205040ae7400001d230b1da07406580000175800000006400005540004c00000180004800000004500000004803ce3400000000005403c00003000002c001400e0000000002890170003400000080000075800003000000060001404c00000080001030000004400000061000020000100002800030000010000002c9000002000000000000007140001000d,
   0x391822f854d4c5399ff99dc749ac505a3d67980b67b04d3a1495c27b608314fa95c73802416ab11f58,
   0x4c26f51ad3d393be80e67db7858b11350d4cba98765432101df9cba98765432101af7ba03782614c591cf86,
   0x9848d88497aed50f6a411b2efa611fb27a2984dea35a7a24dc57e1a7a8e8d9890509a6ed50f6a411b2ddd398b48fa2b83eb0cba97865432101ef8cba98765432101ef7c,
   0x39163c581ed391822f854d74fb5802a5d30391822f854d7980b67b04d38391822f854d78e7f4a544d377550ce18e1d5391f86f3f0d76da4f2bb3d377965f70c7d1747700c2c1d5276a87b5208dccba98765432101ffacba987654321018f69,
   0x722c78b03da9848d88497a72404eac1daf327897e13b9072404eac1daf1f605d293b8eedac118a93a6e9ed7a3ce5a2f406857ac9b24f62f6f6169b4723045f0a9a12f45aa7a7a6f66d5a2035a4f62f6f6169b4b83ec0cba987564321020f6cba987654321020f5b,
   0x1d346445987400001d5d6c2e50f400001d2ae2f8fef400001d9aea5419f400001d4c24caa3f400000ddcc03928b4000000000005933800001df0e59f1ab400000000000519b800001d559749fbf400001d9ab5d5667400000000000499b800000ddcb6bf7a7400001da41d0f833400000ddcb4d1753400001d4b0c75c6f400001d4d807be0f400001d2ad19788740000000000051b3800001df195ec4cf400001d2291df7a7400001d43f67d82f400000000000493b800001b48b519737400001d2340cafd3406000175800000000006005400000140004c00005404800000110004000004803ce00d0000000170003c000c0002c000058000e00000000028900000000c00000800000701400d0000000060001400110000080001030000000002c00061000020004c0000280003000001000400009000002000000000000007140001000d,
   0x38f7ba9445d75d1e0f58bd676612ea05dd57519e7db31d1747653263cd05921ca64b073822f7c,
   0x38f7ba9445d75d1e0f58bd676758cd579d77519e7db31d1747653263cd05a12b963c074822f5c,
   0x38f7aefec9d7538707e39d675bd8760c2d2746c23fdacd0cba987654321023f5cba987654321024f7b,
   0x38f7ba9445d75dc101019d77519e7db31d1747653263cd07c148960a352b22f67c049851b263a22f5c,
   0x38f7aefec9d7538707e39d675bd8825a2d2746c23fdacd0cba987654321026f7cab897564230124f5b,
   0x38f851370dd7494dd4797d538f7ba9445d749d258ef0d07494dd4797d53746c23f07dd1cba987654321025f6cba987654321027f7a,
   0x38f8f36e7fd7490f26e45d538f7aefec9d7795e97ce9d07490f26e45d547476530bddd2cba986754321028f7cba987654321028f69,
   0x38f995a5ffd3900f82613d3936ab24fdd17988af0a28d03900f82613d76cbe36858d176c1114df5d0943900f8deb3d393758e58fd2797e8c3cc7d038f7ba9445d5eabf43ce5d17627a0e3c4d0a799934ba4dd43cba986574321029f7cba987564321029f6cba987654321029f58,
   0x425db25431d750cc788aed5747362a7acd474689146cbd374a5ed68cfd7749bbe5a8fd68,
   0x42542636e3d7516f6a40ed576c1068a97d442c3018339d1b8b224b6ad342c3018339d12a747f520d3b74764ff4f7da751940f342d574764fe7c3d4275400d2b6ed77535de1d2ed68,
   0xe50657be83ae98d1faeabb0e974c57ddfaaf7f34bb67bb8f6d624b657b6e502a5f01fae974c57ddfaaf7f34bb67bb8f6d624b657b6e8d89f8b83b0e5066ee95faed41edf815b8ed2d8fc2f9b6e8d89f8b83b0e8e8d24e25aae5028ec543aed41edf815b8ed2d8fc2f9b6e8e8d24e25aa90427f22fdb18d8e64730,
   0x51a47ca8f8d51ab1031d4d769205af15d351ae9f41d8db750f36af04d8551a3da7346d1b63c64f91d376f6aedfceda75223b1589d8451a47ca8f8d51a3da7346d1b63c64f91d376f6aedfceda75223b1589d8474a5c70161d67a37811888d5075153ff0c6d176a727129adc74aa194013d975ad54bcc5d27,
   0x1d1ffef0abf400001d83682a7a74d08145a2f29e4bbc00001df55bbebbf4000000000003627800001d4a72bbd57400001d437737b27400001d20b5061f7400001dbdabb7f3b400001d43773466b4090c559ea6e30bbc00001d2a865004f400001d54a1d7437400001d4b1a510af400001d488ec5627400001d706c5a0ff400001d488ec5623400001d9e07279b3400001d2971c0587400001da31f0e0c766af1e1848114cbbc000006d8f193e4740000000000048dbb2ea61d950c840bbc000006d92558067400001d3397c12eb406400185d60000000006405400000140004c00005404800000110004000004803ce3400000000180003c000030b0000005c000e00000000028901600034000000020000701400030000000600014001100b0000001030000000000002061000020004c0000280003000001000400009000002000000000000007140001000d,
   0x1b4f1e219cd1b53b3510cd75ede1f598d21b63c0334cdca1b53b71530d1b53b3510cd75ede1f598d2a1b4f1e219cd1b63c0334cdac91b4bf309c2d748224dee0d277b6812a69d971b4f1e219cd1b4bf309c2d748224dee0d277b6812a69d97769b62d228da61b4bf309c2d75a07695c4d2779b94bdb9d641b4f1e219cd75297c29b2da752ac096d3d717601dd7f7bdb75e6c51d0cd875b405e419d374ac2df457d05,
   0x64af095ff2d64af07e7c0d376ffe0d6ed664af07e7c0d376ffe0af8d679caf92fe1d9c864af095ff2d77668162d6d8564af07e7c0d39376bd2dfd6464ab4be384d64aa076cc0d376ffe0d6ed664aa076cc0d376ffe0af8d664aa076cc0d9c864ab4be384d77668162d6d85759c67e61dd4275297c29b2da7510090853db752ac096d3d7766b247bfdd364af07e7c0d748224e264d674b0978672d974a66892a3d5769b62d228d274c6e37217da7510090853db74aa5f8ef5d7766b247bfdd301,
   0x1d74dae8b63400001df5439f227400000000000499bad0ca1d5b2a4401fc00001eb2423a493400001d44024214f5908f26ae15c041fc00001d7bc4d8a27400001d4ba4ff19b400001deda04a9a7400001d74613e78b400001d31f57a45f4000000000003627800000ddbff82be3400001dda2d3fe6b400000ddbc93e87f400001d4c1e9f73f400001de6e52f6e7400001d208938993400001d9d99fb6cf400001d2b0897d0f400001d8ba3489a3400001d6719f9877400001d447be26df400001d20da4bf6b400001d2d945b5c7406585c00000000000006400000000165400140180000000130000124405c000001000000f00038000000034c2c000000000001034000000028900001300c0000080000070160002c000000600014054000000800010300000000f000006100002000012000280003000001014440009000002000000000380007140001000d,
   0x1d7499d73db400001df5439f227400000000000499bb2ea61d950c840cbe195f26e908c04c7c00001eb2423a493400001d44024214f72ea61d950c840c7c00001d7b787d663400001d4a5f0a6cb400001deda04a9a7400001d72ed1f24b400001d313cdb17f4000000000003627800000ddbff835bb400001dd94fc59ef400000ddbc93e87f400001d4ab025b4f400001de6e52f6e7400001d208938993400001d9d6141d2f400001d299a24a8f400001d8ba3489a3400001d6719f98776195f26e908c04c3f2ea61d950c840c3ce72d450219e88bfc069961700000000000068000000001654001401900000001300001244060000001000000f00039700000034c2c000000000001034000000028900001300c0000080000070160002c000000600014054000000800010300000000f000006100002000012000280003000001014440009000002000000000380007140001000d,
   0x5b92e3c15dd5b92e841a1d76943bf0fadb55b8d58d71dd5b912630e9d76943bf0fadb5793435f2c7dc85b8d58d71dd7772441932d575b92e3c15dd5b92e841a1d76943bf0fadb55b8d58d71dd5b912630e9d76943bf0fadb5793435f2c7dc876cd614e3bd745b912630e9d759bb0a3bcdb27523b71e9bda7511e33a62d975263fffdfd6754b690b82d374d14bc612d01,
   0x6527800000bec2c1d56b400001d67a159e73400000bebfdf58af400001d43fc4562b40000000000018db800001dbe597dce3400001d8ba3435ef400001dbe30efb9b400001d20b474c07400001e5158b985b400001d71cfac3ab400001d49137372f400001dfdade416f400001ddbe97873b400001db35b63f3f400001d71f83a4eb400001d493c0186f400001da000228e3400001d28573842f400001da028b0a27400001d287fc6573400001d7b967f24f400001d55660d00b400001d3452ea883400001d36deb15ff406400000006000170006400000000005800150000005130000004800000005000004400000004000130003c000000e3400000003c030b28000000000044030000000920060000000b0000070001805800002800001400040004800000071400c201700000e0090000c0001015000340200002000000000400000184001000d,
   0x1dbead861eb40000000000044db800001d8af07ba274000000000003927800000bec00b0153400001d66ec28ef3400001e9db717cb76f1625d2988c04d3c00001d48edc7a6f6e7229d950c840d7c00000beba714a13400001d4478ce98b400001dbe0b4dccb400001d20abc1317400001dfe0a3062b400001ddbe43afdf400001db358538ef400001d724c3573f400001d498ffff7f72ea61d950c840d3c00001d27fd7266b400001da50efc3e7400001d284e8e8f7728e2e549d9040cbc00001d52da42e0b400001d2f3b63d4f400001d3452f184b4001a01900000060000000001700001600054001a00000050000001348001700044000040000f01900044000e00000000d00050000030b28000000000000e30000000920001600000b0000070001800004002800001400046000000000071400c20005530000090000c000100048f00020000200000000000d000184001000d,
   0x59fb8810bed59fb898562d74c67a3ea6d8659f6879f5ed59f7cc0c82d74c67a3ea6d86459fb8810bed59fb898562d74c67a3ea6d8659f6879f5ed75bf019737d64259f6879f5ed75306edce5d617997542a52db77b6812c2ada776aca0b3bd774a1f343c5d059fb898562d75e4367b15d87ac84cbb5dd9747dda7e24d47511e3e8dcd17997542a52db77b6812c2ada75c6445585d77481d305bfd035,
   0x1ec4835d5a3400001e96e072967400001e7cedaad7b400001e4cbbe8cbb7226ac90185cd4dfc00001dc7c46ef4f400001d528c0705b400001deda04b0ab400001d790d9ec737262e908dd5804dfc00001e3ebcd410772ae259c48114cdfc00001d319e92f57400001e165f6a47b400001d790d9ec5772ea61d950c840dfc000000000003327800001ddab282cef51ed8b2a60d440dbc9a9d32e24054cdbc00001d4c1bb739752cc9da572a040cfc00001d287cd0f17400001d8bcbcac134000000000000cdb800001d4478fa373400001d20da173ab4a8119e072e54ccfc06da6580000000000006c000000001758001501a0000000005000134806400000110000100003d800000000e00034000c0000110002ca24000000000000e2c00000081c001750000a0000060001405800002400001030000000103400061000020000130000080030000010154800001c00020000000003cc000140001000d,
   0x8102364b5a7c938f0,
   0x25d1a4a570d42948de7afd759404ee27d974fa9483e7d8746b5341ebd7746aa5734bd6542948de7afd7594042947d974fa93bf07d8746b527d0bd7746aa4ae6bd6442948de7afd75940ef9d5d974fa9e8f95d8746b5d4d99d7746aaf7ef9d6325cb958d14d42948de7afd127175e1a3d9542948de7afd1271751cc3d9442948de7afd12717fed51d9342948de7afd746eddf2e5d9174790d0eaed8788fbbd62bd777f6fa006bd6c25d1a4a570d74fc9defcad574fc9d2aead474fca7fb78d374790d0edbdcb74fc15107bda0,
   0x97d6274e3d097ccc8003d097d6e0a51d752d7c57add45325e88805bed393cc87ca1d74f938303dd674f88a619dd54393cc87ca1d74f94300cbd674f895322bd5325e88805bed7609107adcd476090fb52ad3c759faa8a6ddb393b6cf9bdd759ee4e1fcda74fb5a2063d674fb64f0f1d5912623d2005ed390b16ed5dd746aa4b02bd67469f6e18bd54390b16ed5dd746aaf80b9d6746a01b219d5375961163cfdc391f40681fd75fe40993cd675fe3fd38ad5b2622767d7ad7594b5c68dd9746d5bd051d4746d66a0dfd3a7467f82c40d1025fcb17360d746c028218d939087c12d7d74f7f6c903da746c003378d94b641a5a13d64ad586da01d5439087c12d7d74f748fa63da746c0b0406d94b641a5a04d64ad586d9f2d525e50ee45cd4325e88805bed48b87b5370d448b87b536fd3130bad725bdb097d627498d912623d2005ed746c00330fd4746c0b039dd3746c028236db090d60e93bd108391f40681fd74fa000d59da25e5567c06d746aa6ff34d9412acfc292d4409c3c4280d3625e5567c06d7469f93094d93906ef387ad6412acfc283d4409c3c4271d35393cc87ca1d74f9fe8321d674fa0953afd574fa000d77dc1390b16ed5dd3f2cfdeab1d63f2cfdeab0d5127380cbabdc097ccc7fc7da090cca2ea9d1025e5567c06d746c028218d94b641a5a40d64ad586da2ed5412acfc2b0d4409c3c429ed374fa9601c1d1746c0281afd0872,
   0x38bfbed33dd390060ca8fd38b5108ea3d240210bc1dd21b66fcecc9dc74784dbc89db74779fede8da0390060ca8fd23f547223ad09475986b2c23d139376ba383d78be9b25edd239375478a7d74784dbcb6d0b39375478a7d74779fee15d07896797d04dba788ba80ef2d9766e5f92b5d4750f0640f3d177825d8979bd67797451789d58,
   0x393974e7d9d55726ddb3ad746cc7991ad978aad7c0f4db755726ddb3ad746cc6d43ad9097b8f2d5bd77f5c81431d0c097b8f2d5bd746add094ed07812152654dc78aad7c0f4d7b655726ddb3ad746cd1a4c8d9097c3cfbfbd775d110effd03936b1bc17d6c097c3cfbfbd746a2f3aaed07779535094dc78aad7c0f4d73936b1aee8d6b509794e3b56d1746a3acfa4d2393974e7d9d76e4de4144d774f9708951d674f8c2bab1d509794e3b56d1746a3acfa4d2a55e09ee33bd83,
   0x38bfbed33dd390060ca8fd38b5108ea3d240210bc2cd223f54749c8dc23f5473c99db097959ded4da0390060ca8fd7491f78b5bd08439376ba383d78be9b25fcd278aad7c0f4db39375478a7d746b4b71efd078aad7c0f4dba39376ba383d3ec54d5750d278aad7c0f4db39356fe36bd74a92fd9aed3a876559cf282d477825d897aad67797451798d5cba98765432103df19,
   0x4bd6d7de85d4bd18e10bfd74a5bf2d0dd064c4f3f8761d1b0c27d42ad376fd96f79adb76fd7fcafcd64746b973aacd174afee568cd874a5bf3bfed79,
   0x1afbe975c87400001daa00db85f400001d5d632bc67400001d34647d987400001d346445987400001d5b59b8e2f400001da25d879b7400001d233aabae7400001d5d71a7a93400001c547fcea2f400001a1848db533400001d564231c2f5b1cac2126944c4fc00001d20a91a1f74ae1b11c2568c44fc00001d49623efe3400001958ce21bc3400001d20d23866f400001da6f59f513400001d2357d17a74000000000006867800001d4904f835f400001d560ed5b83400001afcf30075b400000000000684f800000006175800000000005405000000004c00005404800000110004000004803ce00d0000000005003c000c0002c000060000e00000000028901700000c00000800000758000d0000000060001400110000080001030000000002c00061000020004c0000280003000001000400009000002000000000000007140001000d,
   0x32ea61d950c84103f1c4096da924e103db1cac2126944d03d72e1a40c91e8503eaf1ca5058214d03e2c929a4dc701503cae1b11c2568c503ea54e06d319c0903d2a62cc99f054103c6ac91cc21a71503e61b2d69d08c0503de62eb048d158103d6685cf02ca11903da254f10286dc903ce2ea51471d88103dc92ac725a00d503c5f16428ee099103d1b2e08e9641c503c1a0d1486eb25d03d4d1a0272ac49d03c165f058a2ce9103cd0818616f29e503d09c4298f16e6103c4e25681db12c903c0af1d856a520d03c41908deb2d62503c06400006175800000006405405000000004c00005404800000110004000004803ce00d0000000005003c000c0002c000060000e00000000028901700000c00000800000758000d0000000060001400110000080001030000000002c00061000020004c0000280003000001000400009000002000000000000007140001000d,
   0x368752ca14b9041f0,
   0x130ae955b7d130a5360d7d747e472e71d534c5540cedbd4c54aad9fbd747e472e71d5374763a1a11d874758c4b7fd724c5540cedbd4c54aad9fbd747e472e71d534c5540cedbd4c54aad9fbd747e472e71d532746c0aff83d8746b5d30f1d7138b873715edc259f72328edb12868807cdda1285f14d3bd90,
   0x90b7aa9bbd75b6f6cc2fd2090c1ce12dd746810c9f1d67521668454d475b6f6cc2fd2576555e5d37d3749e3052aed021b0a97c4586340f1c,
   0x90c1ce12dd090b7aa9bbd746810c9f1d575b09c4916d3676555e5008d47513f8c56fd1749401293ed0cba987654321044f2b,
   0x390a9be5bdd74f68bac52d209797ae324d02621210f28d393b68573dd0910c9d7efd090d60e93bd1a774695ea64dd47468b0d7add374f68bac52d209797ae324d082621210f28d7474d177ffd774f9380916d474f942d9a4d374f74fed3cd209797ae324d02621210f28d746b483dd9d774695ea64dd47468b0d7add374f74fed3cd209797ae324d0862621210f28d747423a95fd774f88a47a4d474f8951832d374f74457ced209797ae324d02621210f28d746b4778f9d774695ea64dd47468b0d7add374f74457ced209797ae324d08393b6856e4d659,
   0x13077d8057d2621156c8ad13082b4ef7d2621c33b2ad3935211c91d86753914cbc6dfd4c37670a8ed78244b4f33d878244b4f24d764c37670a8ed7795b7cf21d87795b7cf12d753914cbc6dfd4c37670a8ed77f8540ccdd877f8540cccd764c37670a8ed775f92370dd8775f92370cd75c3914cbc6dfd7824288f07d67795950ef5d5a4c37670a8ed79ee931f31da796a17ad87d878db842d75d79013077d8057d13082b4ef7d24544566f1d6576c1b28c89d0413078915c5d130836e465d1b618c1903d6576299dbfa9d0261cc21541d432621156c8ad2621c33b2ad126c343031d87592c11902d67592cbe990d57758eb91a76d0393ab9c3bfd759ae91104d976df8731a5d876df920233d7759ae6c264d6759af192f2d538cab39fa5d759ae91104d94a4ef44c26d84165bc4b06d73722428a07d62e390a88e7d5c747838b566d04393ab9c3bfd759a3b4f92d97650f3b193d87650fe8221d7759a3900f2d6759a43d180d538cab39fa5d759a3b4f92d949b631bdd4d840ccf9bcb4d737224289f8d62e390a88d8d5c74784385f4d0261cc21541d43226212101f8d2621ced098d09797ae243d874f9fe7e62d674fa094ef0d5774f6a44d96d0393aba889fd750c5590f2d976ded97033d876dee440c1d7750c534252d6750c5e12e0d538c08549f7d750c5590f2d94a4ef44c17d84165bc4af7d736897ffbb5d62da047fa95d5c746e099ad8d04393aba889fd750ba7cf80d9765045f021d8765050c0afd7750ba580e0d6750bb0516ed538c08549f7d750ba7cf80d949b631bdc5d840ccf9bca5d736897ffba6d62da047fa86d5c746e146b66d0261cc21541d431304619d92d21b,
   0x38cc18912dd393c231f3bd091ddaa4d7d4238cc18912dd3937c42bdbd091ddaa4d7d42138cc18912dd09797ebb75d2838cc18912dd0979898c03d274bef48eb5ed097a13ec47d3097d78e695d8097ccb2523d764bef48eb5ed097a1ebcd5d3097d83b723d8097cd5f5b1d7574694b4b45dc74693e4203db74681af01dda7468b0e4eed90]

private def tableOK (j : ℕ) : Bool :=
  let z := treeCodes.getD j 0
  if z % 16 = 13 then extraOK M j (M j) (z >>> 4)
  else verify M j (M j) (z % 16) (readTree 16 (z >>> 4)).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab0 : ∀ j : Fin 8, tableOK (0 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab8 : ∀ j : Fin 8, tableOK (8 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab16 : ∀ j : Fin 8, tableOK (16 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab24 : ∀ j : Fin 8, tableOK (24 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab32 : ∀ j : Fin 8, tableOK (32 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab40 : ∀ j : Fin 8, tableOK (40 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab48 : ∀ j : Fin 8, tableOK (48 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab56 : ∀ j : Fin 8, tableOK (56 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab64 : ∀ j : Fin 8, tableOK (64 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab72 : ∀ j : Fin 1, tableOK (72 + j.val) = true := by decide +kernel

set_option maxHeartbeats 1400000 in
private theorem tableValid (j : ℕ) (hj : j < 73) : tableOK j = true := by
  by_cases h0 : j < 8
  · rw [show j = 0 + (j - 0) by omega]; exact tab0 ⟨j - 0, by omega⟩
  by_cases h8 : j < 16
  · rw [show j = 8 + (j - 8) by omega]; exact tab8 ⟨j - 8, by omega⟩
  by_cases h16 : j < 24
  · rw [show j = 16 + (j - 16) by omega]; exact tab16 ⟨j - 16, by omega⟩
  by_cases h24 : j < 32
  · rw [show j = 24 + (j - 24) by omega]; exact tab24 ⟨j - 24, by omega⟩
  by_cases h32 : j < 40
  · rw [show j = 32 + (j - 32) by omega]; exact tab32 ⟨j - 32, by omega⟩
  by_cases h40 : j < 48
  · rw [show j = 40 + (j - 40) by omega]; exact tab40 ⟨j - 40, by omega⟩
  by_cases h48 : j < 56
  · rw [show j = 48 + (j - 48) by omega]; exact tab48 ⟨j - 48, by omega⟩
  by_cases h56 : j < 64
  · rw [show j = 56 + (j - 56) by omega]; exact tab56 ⟨j - 56, by omega⟩
  by_cases h64 : j < 72
  · rw [show j = 64 + (j - 64) by omega]; exact tab64 ⟨j - 64, by omega⟩
  rw [show j = 72 + (j - 72) by omega]; exact tab72 ⟨j - 72, by omega⟩

/-- Every descent uses a certificate earlier in the table. -/
theorem allKills (j : ℕ) (hj : j < 73) : Kill (M j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hh := tableValid j hj
    dsimp only [tableOK] at hh
    split at hh
    · exact extra_sound M j (M j) _ (fun i hi => ih i hi (lt_trans hi hj)) hh
    · exact kill_tree M j (M j) _ _ (fun i hi => ih i hi (lt_trans hi hj)) hh

end Four

namespace Four

def cats : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0]
  | 2 => [0,258]
  | 3 => [0,132096,197636]
  | 4 => [0,16909320,50531340,67633152,84542472,101189632,117966856]
  | 5 => [0,8657571840,12952539152,12969448472,21577074704,25872046080,30167013392,30183790616,34628173824,43285745664,47580712976,51809091584,60399030272,64693997584]
  | 6 => [0,1108169199648,3320111966256,3350343983136,4432676782080,5540845981728,6631700045824,6640357617664,7726767290424,7731211673632,7739869245472,7744164212784,11047462248448,12146973876256,13246487592960,13246487593218,14350327876656,14354589159456,15445510856704,15454100795392,16545022484512,16553612423200,16557907390512,17729624997888,18837794197536,21079968981024,21079985890344,22162301779968,23270470979616,24331093026832,24361325043712,25460836671520,26526254891008,27634424090656,27651638564896,30924303499264,33123326763008,34222838390816]
  | 7 => [0,567382630219776,848857606930496,849965776130144,857671417741376,866587231928384,1418422349996096,1699897326723072,1715376119365632,1981372303433792,1982471815061600,1996851096076352,1997959265276000,1997976479750240,2269530512424960,2836913142644736,3110580406734944,3118388119355456,3119496288555104,3395430423461888,3399863100243968,3399863100244226,3674629875970112,3683537100218432,3690108668612672,3944001095884832,3956104852697088,3958380376899584,3962813053681664,3965012076945408,4225476072595552,4236480317771872,4237579829407808,4238679341035616,4238683636002928,4239855353610304,4243205697593440,4244288030392384,4246487053656128,4247586565283936,4805278197882944,5363744946282560,5372660828102720,5379223738925120,5656300671205376,6217085711573000,6219250624643072,6495262202159200,6500725601353792,6782201647595520,6782201647727616,7048163203489856,7063676624438336,7064784793637984,7065892828487744,7065892896120896,7347367872847872,7349549649641472,7628842849558592,7629942361186400,7631024626352192,7908101558632448,7912499607240704,7912499607240962,8196173607215168,8459923253911568,8471051512070144,8475449560678400,8477648583942144,8477652878909456,8752526488780864,8756924537389120,8759123560652864,8760223072280672,9077567998918656,9644950629138432,9926425605849152,9935239416660032,9944155230847040,10495951492362320,10495990348914752,10511477799129152,10767560660766752,10792944118284288,10792952775856128,11074419094995008,11074427752566848,11347098511343616,11914481141563392,12195956118274112,12457519629737984,12472998422380544,12738994606448704,12756724231446592,13035948375818240,13317423352528960,13581442504196096,13869557838524480,14148825134415872,14157638945226752,14430300111126592,14439113921937472,15833243391623168,15834351560822816,16959143302660096,17522093256097792,17803568232808512]
  | 8 => [0,72624976668147840,217030453531558080,217591204463812800,219568212537278592,219572645214060672,221829082785022080,290499906672525312,363124883340673152,434615094748413952,435182477378633728,439127765883584512,443692662747332608,506672688786342016,507240071416561792,507513738680652000,507521546393272512,507522654562472160,511185359921512576,511750526146764928,511752707923558528,512311259832549504,515750256785260672,516317639415480448,520236401665540224,520237509834739872,726232243198001152,798289837235929216,798551417657794752,798569147282792640,800546044761903232,870347431282212864,870347431282213122,878272573115203584,940712645804183712,942967975273578624,944650228600938624,950897549783351424,950906363594162304,950906363594162562,951458300715606144,1009672905918824512,1013598299868930112,1014462619358101504,1015025569311539200,1019599267100147728,1022387761191092224,1022955143821312000,1022963957632122880,1081730499956752576,1085102596360827120,1085107118422417632,1086227657671106752,1086243136463749312,1086520213396029568,1087083163349467264,1087364638326177984,1087929805553311936,1089341565603733648,1090808067955671232,1093620636956270784,1094445355229020288,1095012737859240064,1095021551670050944,1095294212835950784,1095303026646761664,1161999622361579520,1234624599029727360,1234637896045576320,1372769457762508992,1375034811215290560,1377007336083718272,1379030075893137600,1379038991774957760,1379590826825392320,1379599742707212480,1381567834898858112,1383810975521603712,1452499529034104832,1520559574210330752,1523706006386258112,1524827508781363392,1525121181194670240,1525124505702252672,1527367646324998272,1592617168248291328,1596614717109993472,1597182099740213248,1664674762286219392,1664956237262930112,1668672311147921536,1669239693778141312,1669521168754852032,1671764309377597632,1738460376812486656,1740729907324911616,1740729907325043712,1803155778970861696,1804277281365966976,1805409796062470272,1808789952501137536,1808789952501269632,1812787501362971776,1813354849364885632,1813354858022457472,1880847546539163652,1881410496496697344,1885970995311837184,1889335638329688064,1949243509161631936,1952623665600431296,1953468090534625408,1953751764534599872,1954031040488063104,1957186380687253696,1958028589349765248,1961393232367616128,2019328561093033984,2025498058812301344,2025525684580909056,2025525684580909314,2026690752972587008,2028960283485011968,2030069561872617504,2030086183396048896,2030086183396049154,2091386155130962048,2097020328661237888,2097849231583752384,2097865861730802912,2098146228572274816,2098146228572275074,2098148427595538560,2100463723129880704,2102706727387414656,2106632121337520256,2163443749168922624,2163725224145633344,2165687852938084384,2167107596788482112,2169077922699198464,2169640872656797696,2169640872656797954,2170200524073254944,2170203822610235392,2170206021633499136,2170805941048475648,2172521317167841280,2173075471560900608,2174201371471937536,2174764321425375232,2174765420937003040,2235501343206850688,2235782818183561408,2239165190826410176,2241135516737126528,2241416991713837248,2241698466694725760,2241982140694700224,2242261416648163456,2242263615671427200,2242542891624874176,2242545090648137920,2242546190159765728,2242863535086403712,2244578911205769344,2244860386182480064,2245133065598828672,2246258965509865600,2246821915463303296,2247103390440014016,2460302437316067328,2525551959239327872,2526119341869547648,2530064630374498432,2532360031353995392,2532931795118243968,2534629527238246528,2534629544452720768,2534629561866420352,2746237412496670720,2749104564354465808,2750239363765420048,2750802343988592640,2752482504388165648,2754162554329661440,2818295006534598784,2818857956488036480,2820317746344018112,2822015487121592512,2822859938026520704,2823422887979958400,2826220148367589504,2896025943657152512,2959573352326381696,2960701451260682368,2966412160836583552,2968650920325300352,3100609770409738432,3183147884325376000,3184256319817252864,3246693102560239744,3253516653467549824,3255205478363304064,3320983923898499104,3325574247505510400,3327809444050423840,3327826018059730960,3328371507893141504,3330061491897417760,3397631841543438464,3397913316520149184,3400429101931069568,3472487243568906240,3472487243585815560,3472487243636539392,3534915093316788352,3544828528888916160,3545107787627905152,3545112220237054080,3545112220253963400,3545112220304687232,3608659560186806272,3616602431712428032,3617169814342647808,3617737128185724928,3617737162813898752,3678188055483695296,3680717154224734336,3681284536854954112,3688660025750356096,3689227408380575872,3689508883357286592,3689517697100464320,3689517697117373640,3689794722223652992,3689794756851826816,3692037726481186944,3761852350898110464,3761852350898110722,3762969420616433664,3834193627593584832,3834472894889476224,3835029222335197312,3835310697311908032,3905967538973999104,3906530488927436800,3907084608692322304,3978025133011927168,3978588082965364864,3978869557942075584,3979142202730250368,4037902047583936576,4048947998019813376,4051199798907240448,4051199798907372544,4114747172948295808,4123257392945300608,4123545490865797312,4123824740947214464,4193630551295442952,4195879053696745504,4196440886894166016,4268498480932094080,4331480706002722816,4337178374179913728,4339430175067340800,4340556074978377728,4340556074978377986,4340557178818661424,4340557183079944224,4340558274001641472,4403538300040650880,4412615868039569536,4413176618969743488,4476157744520413216,4481293562255802368,4483545363143229440,4484671263054266368,4485234213007704064,4485235312519331872,4553351156293730432,4555602957181157504,4556728857092194432,4557291807045632128,4557573282022342848,4647714815446351872,4720339792114499712,4720348605925310592,4867268648702615712,4867283027983630464,4867287460660412544,4869543898231373952,4877473472741146752,4938214722118877184,5010820886829228192,5010836374279442592,5010839698787025024,5019334405363081344,5080352902121300032,5082329910194765824,5086842581329936384,5091407478193684480,5154387504232693888,5158884661947048064,5158900175367864448,5163465072231612544,5167951217111892096,5167952325281091744,5167954537223858352,5301869570051547264,5305900225323352192,5373927164089507840,5373947058644353024,5381876633154125824,5446004652682281088,5453934227192053888,5512991058312577024,5525987388561555456,5525991821238337536,5525991821238337794,5585048652350505088,5589561288857501824,5594126220349423744,5598612365229703296,5598621179040514176,5598621179040514434,5661313115315281984,5661321929126092864,5661330844940279872,5670102576637444096,5670107009314226176,5742160170675372160,5742164603352154240,5809714437807931392,5882339414476079232,5882348228286890112,5882352711491928192,5882357144168710272,6029268271064195232,6029282650345209984,6100197723024658464,6100214344480456704,6172822699692806304,6172835996641022112,6172839321148604544,6235540071234183232,6242361440364699712,6244329532556345344,6316387126594273408,6377405625491653696,6378250050425847808,6386175192258838528,6450870594417213568,6450871702586413216,6522365238501736448,6531442806500655104,6594422832539664512,6603500400538583168,6666203349653667904,6674405568418938880,6674700246664089664,6818520756494827520,6890578350532755584,6953698562148401152,7026323538816548992,7027456053513052288,7027471540963266688,7029136107817148544,7030845142963733640,7031408092937980032,7032538357834056832,7101213613324533760,7173266774685679744,7173271207362461824,7175527644933423232,7177779445820850304,7177783843869458560,7244198468820926464,7248711139956097024,7388313656896815104,7388596240042725472,7388596257257199712,7392800909946294304,7392826328031985664,7393108911177896032,7460371250934743168,7464883922069913728,7603927922803490944,7607288167772733568,7607305897397731456,7608416266707034240,7608433966100015248,7608433996332032128,7818673418568474688,7819237468033540192,8106620616511062016,8107187999141281792,8179245593179209856,8180378107875713152,8181506207877447808,8182069114615894144,8182629908763140224,8182634306811748480,8182634315401687168,8253279028401833056,8683081370961969152,8971311747122069504,9115426935197958144,9187484529235886208]
  | _ => []

-- A tag p specifies the neighbors of the new vertex k.
private def extensionBit (k m p i j : ℕ) : Bool :=
  if i = k then (if j = k then false else p.testBit j)
  else if j = k then p.testBit i else m.testBit (i*8+j)

-- Use six bits for a pair (u,v) with u<v<7 that rules out a tag.
-- The unused range 48..63 instead starts a permutation and destination.
private def width (k : ℕ) : ℕ :=
  match k with
  | 0 => 6 | 1 => 9 | 2 => 13 | 3 => 17 | 4 => 21 | 5 => 26 | 6 => 30 | _ => 35

private def unpack (k c : ℕ) : ℕ :=
  if c%64 < 48 then c%64 else 64 + c%16 + 16 * ((c % (2^width k)) >>> 6)

private def num (k c i : ℕ) : ℕ := (((c-64) >>> (3*i)) % 8) % (k+1)

private def checkAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => checkAll p n && p n

private theorem checked {p : ℕ → Bool} {n : ℕ} (h : checkAll p n = true)
    (i : Fin n) : p i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [checkAll, Bool.and_eq_true] at h
    induction i using Fin.lastCases with
    | last => exact h.2
    | cast i => exact ih h.1 i

private def checkStep (k m p c : ℕ) : Bool :=
  if c < 64 then
    decide (c/8 < k) && decide (c%8 < k) && p.testBit (c/8) && p.testBit (c%8) &&
      m.testBit ((c/8)*8+c%8)
  else
    match (cats (k+1))[(c-64) >>> (3*(k+1))]? with
    | none => false
    | some b =>
      checkAll (fun i => checkAll (fun j =>
        (decide (num k c i = num k c j → i = j)) &&
        (extensionBit k m p i j == b.testBit (num k c i*8+num k c j))) (k+1)) (k+1)

private def checkTail (k m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | p+1, t => checkStep k m p (unpack k t) &&
      checkTail k m p (t >>> (if t%64 < 48 then 6 else width k))

private theorem fromTail {k m n t : ℕ} (hc : checkTail k m n t = true)
    (p : Fin n) : ∃ c, checkStep k m p.val c = true := by
  induction n generalizing t with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    rw [checkTail, Bool.and_eq_true] at hc
    induction p using Fin.lastCases with
    | last => exact ⟨_, hc.1⟩
    | cast i => exact ih hc.2 i

private def row (k m c : ℕ) := checkTail k m (2^k) c

private theorem checkExtension {k m p c : ℕ} (h : checkStep k m p c = true)
    (hi : ∀ i j : Fin k, p.testBit i.val = true → p.testBit j.val = true →
        m.testBit (i.val*8+j.val) = true → False) :
    ∃ b ∈ cats (k+1), ∃ e : Fin (k+1) ≃ Fin (k+1), ∀ i j,
      extensionBit k m p i.val j.val = b.testBit ((e i).val*8+(e j).val) := by
  unfold checkStep at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h₁,h₂⟩,u⟩,v⟩,w⟩ := h
    exact (hi ⟨_, h₁⟩ ⟨_, h₂⟩ u v w).elim
  · split at h
    · contradiction
    · next b he =>
      let f : Fin (k+1) → Fin (k+1) := fun i =>
        ⟨num k c i.val, Nat.mod_lt _ (Nat.succ_pos k)⟩
      have pair (i j : Fin (k+1)) := Eq.mp (Bool.and_eq_true _ _) (checked (checked h i) j)
      have inj : Function.Injective f := by
        intro i j e
        exact Fin.ext (of_decide_eq_true (pair i j).1 (congrArg Fin.val e))
      exact ⟨b, List.mem_of_getElem? he, Equiv.ofBijective f inj.bijective_of_finite,
        fun i j => eq_of_beq (pair i j).2⟩

section
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem rows0 (m : ℕ) (hm : m ∈ cats 0) : ∃ c, row 0 m c = true := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact ⟨48, by decide +kernel⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem rows1 (m : ℕ) (hm : m ∈ cats 1) : ∃ c, row 1 m c = true := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact ⟨28984, by decide +kernel⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem rows2 (m : ℕ) (hm : m ∈ cats 2) : ∃ c, row 2 m c = true := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨312436410749496, by decide +kernel⟩
  · exact ⟨9283732528129, by decide +kernel⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem rows3 (m : ℕ) (hm : m ∈ cats 3) : ∃ c, row 3 m c = true := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨4461171091642295953229454628417726159416, by decide +kernel⟩
  · exact ⟨8252433329633333850200817350705802, by decide +kernel⟩
  · exact ⟨6406457452276654216491961426562, by decide +kernel⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem rows4 (m : ℕ) (hm : m ∈ cats 4) : ∃ c, row 4 m c = true := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4822560331231397076604351673310911982757212283616052550937079087073328293645673289852247735776516664, by decide +kernel⟩
  · exact ⟨230609455423080756898290089094001706140922092110093060907277653914243, by decide +kernel⟩
  · exact ⟨1018241187661089231418825082109483929816756411421558956892802, by decide +kernel⟩
  · exact ⟨63127536823261739955133784328447269961434527781180363754655134107557003303750284499, by decide +kernel⟩
  · exact ⟨59693794286274178380288276538875680433916496951055713677370733187, by decide +kernel⟩
  · exact ⟨79113863877208171910813692269446748717343874669203428808351126550758634187, by decide +kernel⟩
  · exact ⟨2603085603715535577094893505578148619378258367695470145545454838624963, by decide +kernel⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem rows5 (m : ℕ) (hm : m ∈ cats 5) : ∃ c, row 5 m c = true := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨310508999183058124898828533238395236120621701594524079229479338098699928037782812470548859711981033244909660744628701673215985828910800955339792086916856816267262239270530754820030634540464505996561657623015435724962563917336598578668931904200972856, by decide +kernel⟩
  · exact ⟨970159132619766762511184633906800956922132291259541866942805736311783699376144844056024542768236935638217856085219560618172378346220177240080404302900363435401097996, by decide +kernel⟩
  · exact ⟨1216088995000696545456932905686263541101618168929003841308796584584720640095586871362003635586635572563380554707007523512371841825361252298332586756, by decide +kernel⟩
  · exact ⟨1171189197092968714698438348958800300890361902464181649013075442817442922632136434310977266649117249427278123988391620784771, by decide +kernel⟩
  · exact ⟨2196284532760850109037575763507576820813189794433038608415475805506137161125343246071747325050567537631811197359355106593964503595762372, by decide +kernel⟩
  · exact ⟨2707860969391947617828315033669295230622100168908728556288694237316410583031159896590434499842888808601480324593317492554538848285170651181771, by decide +kernel⟩
  · exact ⟨3134291347431474303528928019676371964807108728282495885637565943381173075673385559965499984109736291790551961009228382759757300420, by decide +kernel⟩
  · exact ⟨3154357162651948601177037732577571330156334894718178457217571990124240924756005863029897806359336213187113041470456364544707, by decide +kernel⟩
  · exact ⟨7183440573451149174802493842196144531021905882101398535082815023523180700370763659801968431952060992435579585704121810934914300671200461273469650889181823592602316393378596090135770136667692472374249244, by decide +kernel⟩
  · exact ⟨5700785636891292618013954074944970589929742586280892283060019976902744062551920847363974826484040421175736850025684250661046251601065158028131573089252108, by decide +kernel⟩
  · exact ⟨5732626719911070069190218227435429160066414906234465432302902505210186329758096883507976105396053757411454885949361906868804769378254774354692, by decide +kernel⟩
  · exact ⟨8189803302101316640515270222091928168216338371857007872238810828861510111003675266208072109517110960978366470824232119743063373936562111119468750984582645138346605077384016250132, by decide +kernel⟩
  · exact ⟨8110835134394943057764810261675635430044740745893643074365403778368509522898474957037746920113986084408468307802937720580396740371732498858672204570109088811730420492, by decide +kernel⟩
  · exact ⟨7927309767863970863447302344697881923497675006411976609113075211592390714780411572585488819009823992837490637982265057261689063280998278393398205716945104290564, by decide +kernel⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem rows6 (m : ℕ) (hm : m ∈ cats 6) : ∃ c, row 6 m c = true := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨620827639186778243168064973215511208204279101780853972092031282001825812951145326419254921765079453263692123373217557975741734288890804201121857751634983130130928267463832831508414851646587846921593932255927964567547298861092931245732182742199849455541713123320674825940696265083229674054910717014619116410239788838905826932542402400796127594759254445777498653701382361209219520044402465945474755901482503933529977230356846450124236491270876115272899104057720307537444906661539347080719444678231496115888981820911674449073977868624300080127791283595388418836388525937414314552, by decide +kernel⟩
  · exact ⟨397145365274060640385946101401207757732687073825019569204297209255999375098612873814179893063891497280634583711941310332244060616999495414930852031645688212508251076263079118573532521016692111227197540432104314229589574479286263216124007877602469038405455522363303567715396691749111321985006565930509500437253, by decide +kernel⟩
  · exact ⟨24255261080614693875165929673369515161007364982698213068631013514394364251998912018563438052405558883477701094273569276297480390274605227073197435202419421650943953254294422353821768751090657876978783422681491560738408007049179407990108042576580, by decide +kernel⟩
  · exact ⟨10352308362357446937299674784968187161583751455667321643582461548068312335568700294621972136291236638236721098511176631251811664430902962972453261304976453775201029477722265285564129586503178470566516024290414792070985250468750930221670139048937670527202043259591332205630857085186500422565647173, by decide +kernel⟩
  · exact ⟨543519868185243665981271678345587402346954340107920747853072792633899528146964314704285660948075954827013860720547078831754659124274111509256042175347860898135784787589216208218925775564901422904564798128827303482279857402382081280652337244446392153149584373996355312494730192035780805746094305490760209718984838583841005994849931364476588679198695255828564803578612438881621, by decide +kernel⟩
  · exact ⟨243520388933099339434404842640922978313758237186094694532059107793628855812060308884292410751608985874048810574964770725736960065038612558582494026343152759644255023574687822429773523996118230961918070969198999530919304834839841226710161767687184283510939362167378693, by decide +kernel⟩
  · exact ⟨32649416809105435070214915419308080571314722172143336982068222232661192064088635296952068129444244528530506799406308242980412567157363245959934881964709769876119367889756798591926182595497533234457919238874773485160164225736686978459093444705232138153553809284339835289285719045921265871928737271474193209247623262717461913912300365, by decide +kernel⟩
  · exact ⟨5471838986780153846214819548649443879426508355236657495415187674638984880052800724952783412626698666037113618598190323107680799061623372429481704244244197254466650607080897934633578055288211138953146349120663219927067561892989510497166293940644124601022456924795997747229452, by decide +kernel⟩
  · exact ⟨18872255230538014021428312256034167414027447988111935620453493278611869707528627173509314445113730744913968023124574126171251448224971010852596480097911775120438760684474582849261985837034981560838963490595829599418215838403, by decide +kernel⟩
  · exact ⟨9745149691409228805009356222139279582443966889050498185993509111396641188531176998156950314557431952488509175998630461867942256269945059110768906564787005408872653261735068305169283986169261757512529341116267149322764789168651101701443961429674233679368785804861596110665005833163825250645588148502571265577797, by decide +kernel⟩
  · exact ⟨1609769722759575851982168239797407772529215592483181595995387974586334857655643433350599761135697525421848114041331427317213868750299423752276221428032859667825414061398855417988810353978792057839681305636325886171179833266979368174093306329912677520133, by decide +kernel⟩
  · exact ⟨5922542568000658078124094158019370779401459078899726723150348831300019763872481762338397355273715246623554133006070716190543328650785312237875300098957032206238751698504711124341833821052314656186583154318320584853725051189074229193360132, by decide +kernel⟩
  · exact ⟨947847880330111746993312124186397858718101887211985261301036458197546429006729023140020029464597895771072682535747251729909545835217714516600616277632285245053501567025960355741971046494053083303362811871489112768104861737273405330020420908611623449748507769788830296610392588832969588031930852892033869, by decide +kernel⟩
  · exact ⟨209223375495185684124051759325880256917896070733924755113626249034400710962773123476275608428576693239236038201784161998257654845972477214224911228030689020713516409661908512479984184487949311839344285745259866097889884766972583378990590216168397487540292883374461596120757423854405, by decide +kernel⟩
  · exact ⟨297709713004247426720553195314274644884806587137700987321279638930210926048205082484015545596712802658972666791503253459882785279430487139355128645602877124810099761710690817089963693063488326563224302404259932180005440697537348598540805410133498317847978456000211182671469479531133142833627668902532490675129681003796, by decide +kernel⟩
  · exact ⟨807799825846484410071478304859350084711877160677053282819878359067970508801923972545008573339431553061703667230439129068126460397940338331727878127244427647397049428453815002787866025765533134277603445181105116263976024656504371277814647413741464816660608322320286977, by decide +kernel⟩
  · exact ⟨680495330179894680655800960508026927848484842492824203761404954892941090473000159056927880992406189670989045806462064300926916497800385094031154518518577208710966532401185511369797288687048778714096917851208188898746513148324364932, by decide +kernel⟩
  · exact ⟨920655713535444096304785164784656331856188119603384601092274967957330216523693788770784553523097294736549731176268124191780040219701107538331727070746966594435297939914412835669801182634636119332650852578054712799476040042805189925263422021424076463759409986696925957, by decide +kernel⟩
  · exact ⟨4661731647851929558791229279629067619671731294751831303687063624213669645775358822156794026833700703566325610474742329612333238621779019060687676911633918763742043595510850004901902504983359369411720309491660980139167033635433403077158909684608618775878071757892243595907568388959833768781, by decide +kernel⟩
  · exact ⟨16832284594901738763122240484713709000233185835453080454199311988965289542030801963038111820086182746357481815531147557302888408010157675061477637385166754805912984986410525037516384201946193926905505711731856171563054112438329604121565172990797790028212509850708141170311948, by decide +kernel⟩
  · exact ⟨17880420984224278315169043073185900438548010163335701372205076847457584520579588439487995745229715401578923177941617901498018636515949241116016620432005752205929240622189337577044831993215077839276395243173587092572330968975073884536523360310056499657435101488253860175696709, by decide +kernel⟩
  · exact ⟨64484978343177913862539270584151520962106497288696944374952363353788323931742160329473555937509992334206341497480792987201590493653656245926172201652673966411825081996302485645211111300948986002909360617951941987291335315193518553117603800705387087306951774981, by decide +kernel⟩
  · exact ⟨3900882035544203428130051204113773494504661120900794789800678009345755720559551675349472135443485196603756056348873913438481845184427732954550076060667121279403628447809113560444371002941820799590705129471324703076174761613591297122892034762344485634820, by decide +kernel⟩
  · exact ⟨1404841479735574511992093818528480567722087054994865456890334723268422245999368934590853534285458648709505915845481528385324167219992984948791150942095297292260704392809328476164665305640575860855480659745530154044646839751002856472460168882066516295967892869246674398774431820350710816752422916744263120781541936432599149665924437710596483434960493043673783784818386631769070975230915875792065628290881955763095309334592123831608375082282813160278124847911295333, by decide +kernel⟩
  · exact ⟨5718108467848739587305446966940301983822959085778810375518164912117314059156284011127676244744604540510340837813327244716291177648111777602910772973391839858611127409507358140921070021252244136644215038692382771821832395059511995844945525699295161452844053763479810430827912340410775393029, by decide +kernel⟩
  · exact ⟨6327190596274482335614312471762295307102833107027175285640657895393426838667585747978866536739089655707705019423018624096874796273882024707578401982217582538060371546240274060070025236051996285824728866932561739972678222058619552588220365299527230799702518975883024737062771713168559330117, by decide +kernel⟩
  · exact ⟨17114583384246694340150422989532736924787801434504042795055736435271447339975670789002933934203429175733012166301720912540642821763632674986194011868755742967045049897331257279142383118489035038395141337304801905575693381132683292772938371, by decide +kernel⟩
  · exact ⟨41747528259652692903422653411702612523146675379068219220847743235991319982707129161984061612452932510226017810875928074433429124018660175775397072180126675263980433695502052325855140155176232786503510161005738124875521639248562228686289657399499147376419645246978608384688763610411010383798045282469375949885762752943700292612793550788554294383957, by decide +kernel⟩
  · exact ⟨84665183593423842849726254467599536617219765503502824852023210026088472140246646111847061013167951695653714080571477198255776455192496851605033891000044829220629585175183168759071363945029139637218267739234795556506388087275943798501183582091254994153010647813, by decide +kernel⟩
  · exact ⟨5160993805609558904312401841283703330112973419913399512412722631041114611263426658510196292992100147205065842004536109948425440180019359530009030925072737593942985884824066660656628051331646853256528351987551415779457084023022267967052464690869427782340, by decide +kernel⟩
  · exact ⟨550302148881943538797250935858666587395288487879532581040250145540393448698470276805978599578948947922157662296561999810230978752219504540686762896612675296848414010704732648643781090926405500970947846794533114433289409817249821726443044757065349770768536105670652098175295908734007021425277879962713310838390017839949, by decide +kernel⟩
  · exact ⟨2016677719750583442591901000443701738770707036926692975782530411090053367166097169941367063316805598870899346963008750290708660913062636207677334813522369280054015929162300266960157999946834089047723323045753350618759405110226068901421925032127284062386428179669221610357361664774420040462954091467002693, by decide +kernel⟩
  · exact ⟨289427315560808309869460805875789671953229401100057984572640764407045471360383437640615808746616746975165783792633294146099346769674978027874439365338517078579651068419441633478980961907264912813161098692648891706298651771455252214372358289098893872213007198429474515760588980010762328102855958764803922892111715516081174301865173553774947322802776536284603444539841105186708617919378238194555979369404253, by decide +kernel⟩
  · exact ⟨26535998585154067368225693401528781117173362736313459231360143117928422410911344466215115466877175015389288820432943360491667090154100117540526100679544524204030396832337409499179635507688443089918515090501251042098932926537116679533728975496165276520462758400191056256455429, by decide +kernel⟩
  · exact ⟨338345413041583029967023544205149910207642062285472286041187730122321230863015423579315917195296298403621136768411077234869187316405304156828438126926142909738663264732642312541239145313037970529492917795132612108458861956079592238315863808955077, by decide +kernel⟩
  · exact ⟨3875537503083780732557902395562032299758408103033184365299959187914024383357924013406270742419959023494994699810753419816788249946825618579882298619270027041739607736997255499670876160178304205264695335940521101969700990894391817194695206229476564639905225025591234506423964989141559621383257370848065345170704606743361285212088730551342873359414513525852714470041719072445781, by decide +kernel⟩
  · exact ⟨14020899819087917050701896736843799493193100578845013020633959623725300730940523662578462572030296285229576323634760123619786751726499548305543750160629525346576476143190528348706923777375587273437859301079518024418884002065756662408760553440026235897856811553727933614470314241748103172381824021321796813707755437056904331964638334692562191779381145610283733837, by decide +kernel⟩
  · exact ⟨842726486446497329332631835495607955336549362673251947541578520995321018079091412243326632965967211515772710391591777989383381898447107562990934699524297572822012295908429378522378083208334148003409684702064134511258618974040105568711961349451422376248176935582185937393086326564486843160335618845877210725400918465096606759518776049200825436208268333893, by decide +kernel⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem rows7 (m : ℕ) (hm : m ∈ cats 7) : ∃ c, row 7 m c = true := by
  simp only [cats, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨78732843673230355939619175455428837587059511340640474719255433031219871019077545427858712480481714006983243175545423787050190329334983338067715836135839247120562432056469104600236946323950661095961864779400204692478981195363357998858215651250640558534735388243398966494011407537148790905978564625512025376349534383517507901335704632625686037499405419922539432773676643403507905946404984443826612990387972461906182688778684749031531011241807547138581730953449273283930359992201510961135535188099090832569415423077366797965529377588386264101154960277281859659012091048836911402001097558080997651130133808004095067853450101756188347285773561980660287427698972366731738228906369254144113478913189508221075415056430410271071177985060300586360411821312817210383573487771640912496949022475085019373240083303371978708557002096154721440896764422159137851034165307905851178712521468567832222192568437434363125826299098977032297892891849301061427645610479791308706881400843719153343804175961394628515107961417324001421613948848721492093548844379948397245958154167458379201225310338776949114593030258364608439220341430688122763322410076722671505610275260538966426348962768511673995511866173885557371234387877498209178880540704037725504276516310995587927208424731802926686497187523713603853711355433066726429404709852209209934186436252476257309266908250053176, by decide +kernel⟩
  · exact ⟨56875486537549446743768588124765003071664195042607737331183442308022367559112186382542324088547140451019267431520123375965801744722579622657554354206209080208917601210706821207249142592094490577190282903342158621494470717804408315406172803370564183537074018137036988222235717587943558834612730647781870027927115088038738375663087937028956415432586201628365727296699929395351699395904112723993760647272518093288915820015169131645588820638439737080615918446587094499076523360560208891592019005670268469989772273348686710239413399942753487040914596778800451509305571134139727561467839244244802185459974687086808047213308840333173543809147881252360149498503918279461068743158865217844206950312598637466510, by decide +kernel⟩
  · exact ⟨19320685267413548843079199770323043136686034006711686053876260231122053612422171148114799367965959599304372681630850826655171998873774336602639542680048586374754759924182333673912517731581702766657538485139533878540721549417902410603803845239710545580340015382734077041289786900522063714866127991813404944051604396034217555688830580572990090860162419394731555967148171855460284045434299569088958350881790933453289764058954893190096572457397181025289936993116817619542104926098246707593442765621168864470835134543500746395715406513850147329599213558639918353536031944302443866761493728765119685442476037454435702288701219718, by decide +kernel⟩
  · exact ⟨450068572185367240386558688874544043441779735132179667414766837432021402733140812494829937940598809344661368040731161168564043976326473045929064087997789988472711098856812901563143267458685825794443021417407548566066761699663292980349524903532671503696965955625555732046362181184780578406431855440013957849867121094460208154282766293727307607901541095655279743054446439077442619067025260618577167537441768914970349754671025162971256210859103066248113018013935134793259417526470464261, by decide +kernel⟩
  · exact ⟨11841664617015723484916109430088888681872990863456264387938756708014377578260951430576812918800806573161105510882912167609187369141705655137332092729080331961727119362024322112119552933733890642742455376517939910539761436104842335675772796397086846961744876378915165237998953903274784896612030246136556535564185074328387095998816083225209733018881521534587006546981960596103532346616687613517792794052355052242147394951801509270127403544157514652429588113000660258619462445742087951537497244793062252761674374186475509179918805187453830, by decide +kernel⟩
  · exact ⟨575641462986365130727346569971022245331962156401731088917667421737959172357564238316949613428719326651923617574880981975562948285768870907668888668288868043963020407099979116123572781771431748385147674026304038316269740784673759771078996353679309584509443532622420001518745695205989290988042574148713066187305870210818000294277461179189361085980630395948172678063410080117788931140619454697601662503186758296324335740772627976313555872332924134440329645843220687047903081340947102135372878596715229591087938504651048289600060524402245257000235326740767812763017245298794094158726, by decide +kernel⟩
  · exact ⟨51803169764539198723786668943525909687974072909606706033158705634424525088479712962607167431478233355697253110135991418198127377364316749712309834564280997179269909460069850673525573255448074571918233990604186132213132321874578457682059896878313276096809509278888548100599781042569957974293406413038182927425333316757164264754600570101659968072360686233433604158930882411801404268310967060952075422098081818758083970609496880687745979834527613978385802994411438896438614030899299154480360382364388658322674338905379287744930630, by decide +kernel⟩
  · exact ⟨17860629390613002559303007817666203696305814908721141405178181992420698226515172852427627009473866382115720286658598657752654775872669111932639795909873750350650680642121123431539388004456610991182831759973950936160727163862335116216980196583782261833884455479486812206677291984698396212866093862719035494410797886529297673723808176376912314165904505869635817826588690531807475825115534215772647809372562811217003062570192381063047093033831048528980636527968910767219591790234530475735489183396079171469672241655506483119996585763382520401969997, by decide +kernel⟩
  · exact ⟨3140644345325626266790055744915844151524197056523050785320180391455741970578202447363058535609842387261260084840111035062782349358690758513755954696400569370212852244555039899453048687455299834932876618409406297630809096159284387707552831388144476914662223213858502212230020576586396797034367333101674393486484438203795085558460721235308534763845440750684161904401546983999521476928171778891695137291772998669386212519525497175331210072537030097626947213820157490017299630839369100962145597777202625797396938350986266987680595502871669774214996913549186502156854441676232983569445861126466730587864127559263456547527067938488623599757685616436526611299598123421754254, by decide +kernel⟩
  · exact ⟨552632261813010070077610263100119066925488427673803247877501521721179316076825273760269332445785595039117856701628990554781477745015931468513298520704261003593942555402058505543178629534037332139838326353384077233809023784167194069465293557255272797802254483252708968499757877242920084321876390673414329769192115875906005847164155872003028719357916808332699344117517292171408897229618666361128779434785364665841539580429530179053984432446484027646725228240644973492482103953472285439455790270843478854, by decide +kernel⟩
  · exact ⟨3654119992371933712758558744817733204595034438856842670336770351528213093129082212377106869783211632333796468912941989014271480198607088398783867731018256922005360237653321619293261793761064986225067542140120272667328700094933983348994222113415109067759103021740083913763799341321305844871511234669907429904904137806376812983075100851944702059393545172777442776968861149941633391894487970406247132340979191164852488384655067169826105666036896450087274314052074379850822996805, by decide +kernel⟩
  · exact ⟨97683995726257402751311728024172035501528981594740660517442458765432260141581088585288730888417771694207035936105938552614495525416260256518275566788900980768008776328705980626407973960516461898226031938122327394886081403021981973695726488843097231749465689968562969047514911583449848899736790411948777087372904171032826894863386810200868547952727863795222109108426688939742516782899771204465858302533076237282982314189534244483886209535389509166691685190988878708606123263129730876182860221497219248607462612960741024522009130517850338236340402435096680146461214895261060444870665494229826778564924159014773871813166916486, by decide +kernel⟩
  · exact ⟨7269108864472771852821081357982273465701749376991576945712957673213866646424515217946910113551789524563290193482025165544335949255979818716781785691217192171226706422280254716015168529726812656691940185182509252621942396848609796313335165630358852575657079589153955037798101349087523176403707491881174139323300127337483664599178513407650546846050821481346340019065415760423518356821315353639950571709978571602231653218321451272586129917106590397117317412217517003525, by decide +kernel⟩
  · exact ⟨89355552326891845970999687938238025884838383838975592443797885562584159409307392238162814986394772675510805240839401940243441364265256094564205283491360348971239503819370603736910196057280988122493139247079679886112677382647972630381706058699685744952959677202639454631634583643473113186183040358966840639758559931805328366400399538142958752037285803505782347804500349180548743402614487500217066023601312217167071147967106496877253, by decide +kernel⟩
  · exact ⟨7164775951635148608363658249114977667913793623099635841067329547595845676264992392877037580786792053183882821813227440766817820695305152833697050644565968584082949844939477987761052712366120855314345157717812061198404242150081584125485913915558895598988194509646492414645244860968175114134563646743313041028709360590084150601056093341786743857150978775103163471786037104414576802987001158109875352263772506515881525910443684879135285074632311229017639781045131722163062349744151861723778600098780575620508054065121302514478383931396165327434420943803073159127676062136283299717561295119694634173013969098687362158076645887215442335102018990591029950624229737354574202071522097424136586594635979597563608605973622545504787371330013983120531903170311322913400575753779263252355972005048225682221131544060492001937352157173845047045280730652011226185683724527518, by decide +kernel⟩
  · exact ⟨1070955976925303109514149506261052500545026158339665174894115683971035340943404901598070010666574095516579309680574606268512287468220355655604759629936865992635162595932549711077489078218760195738324308559517650851268553958601260186084674396009374033182167447511641142389742253107730684715492581606550961593366446564137502237729895922813112100379977642735400524411739369987801438020872747073181908078493425357197920475007306880656578193632808094138476479014982345322458241096137505340759582401154045797472147819279992447354400409709004265445473265551181296402399114814777668254082461061222881383310, by decide +kernel⟩
  · exact ⟨24458372380708760233893446410085621758516965008059403702175858588286664694969072911686335522951105558692978378119030056201131093646375251619530089175314498154093321881264006058190912783421773452791226362486340344200902569298232928315704626275025453862765284615368826286274682470131338480857658825643668509057815096463338047896443791204464729255369102370337324832381131350254102117955530185394519920213945330833247239862983798915950896130880484026671093011205, by decide +kernel⟩
  · exact ⟨26428251482756302627007268214879389606381565729868986290839705548836401753824291068046822828585626301037233375435545434471997254884000921780834907134412982087372115306660753643815713028095269010088967073087046555791179434959154961805395454191900935918578988452768520560803704224328782322303880205537840600278688073849082479662077903424902695236812062424141191917254163187099721309858033271229987670216073391649827005248784254043907548581115984489149501397837181683344379679032586163473467186919917771684680419791793777445741323961311677121062316413313926, by decide +kernel⟩
  · exact ⟨46627662412429918563703187887575536031655838144687163228143316319375348312228896275302631316199431384605191380609610166567149217294842522686366279312394206034767873325434023172544515647962064369648232010381566052851796586087034611763035170425113752200226270907509512297310012169048249063772015354149542361192325583331074016238890202322405118454417351814028799846835232178181126151625225222007385246706446212215152360792843571547430138248645411885829, by decide +kernel⟩
  · exact ⟨17733905450975454430089744592914090492130120345361058251961974281593562373537349534515081968490346523308362559743691903563111817604938508727041361868902857530481886209685586254126527281746787421291109921129129147638739992431230283232950294833643229410618479057859255490651937386009457300911369334347026160500697544487096877616570073625942987707004315336812626845416061082171877074635548542343555641676558344659546181087670008751720493947633081702736546525959959910446453365316300845274619152892958474849797689791368685954656246150265969387372252918833454422786243458351179691471650224370771538504194707432369252238598466776218001902572393654983835640784706961912059498465393834038168052452069737437423315465786191619595626660206797981022403769631550039446, by decide +kernel⟩
  · exact ⟨376239258674376433446338603773421681478036610941337767600964039859979956208762293982638183719881621039181090921687278616547144970469616742525939414325348290919191070187098955648990276453302360848205706575311941818406673893909026361472403877641938345854882487073542036869566324359027596521135480201343332269953226749142818507007552390610801984062090072546708892715806728346549986693927372131190926714265851994106641538979144145714691459204706143948221876839318785921451388297480026365539040232262448463086622248520344432575229478634206432491020868914081921341616630901707263720457221968639119140698830734129290892629, by decide +kernel⟩
  · exact ⟨355056436120897275437917193105708491928965026192767309622359015984632253323956366051154215131686417866919091606289046205534502119421459383281023636110116658255319746339252622042128419348773323092226790841117680543903011240278787749373818595711587598897555995810395374701119334796972662013092655846608886081710723201667458875570583955797444980326057516639399534967656986428326171556210012988754384298732715893734016543167272537164620714616120971128124162665861214938671460763455535753368615145154905789885789047539193153, by decide +kernel⟩
  · exact ⟨16370448587350276772721883383681654672510567936810445589751602765625067925117194398720777832372386481042953610983740082299603503034091168763044307600326735851975546106630980870486932595599723334328999595170159060046703766220431042551001986801600323300718596869149210026940325123358506332858095923592248428271880239988977175795720970279702044255143566777849228922722548639089689270505730247881632102961046051544413987670357715024011146354861846764737443478355210953478, by decide +kernel⟩
  · exact ⟨395688159634511627383055903433414649351471732369076631827047009142658420389759229850650295594110966965218579944678622706621682626850270342207359637687920355691791911694933165044322338069602049932582081310898127283699954140015365281243565483407164338632727791993888929854629793010312512028629225893758355438211154184098967291111697822649568337226513248675327653390017245433179430237155940548954973982665670085873297434362553369069527180163100130397748457726857832853919445620546696786158453768769529001168274167409435462, by decide +kernel⟩
  · exact ⟨399381952689786060122003598346330976813444997373322299251326899814656250082373087090234684019374216418459700129675598953454437209184120896130651437543132927290225754673562167462843110356965981921845586466117937810137665862589244147865186039801506329831985936063434908318316381823490997929869357806920477800029444311939431346909418314238764976463352077862623131406957511877652840909667788759981372797360928880341386033887320968372192287906239284654219729125644617662689273356447792028065979229169946777923297794306892550, by decide +kernel⟩
  · exact ⟨1500973269626863443562320725778646884155370418632189103838044773136724070164203834340684704983831790870604980274648548755427496225606930408071718714265023441910954414824667513356729836325267925101180108251341784650397330794907308469753842408134247993226804352644148247245951477311695237983287647585829827334013712403284979255337389662572264202629037311307032308713782558638343863886602531691171318101349827025003930287969419558862881388046028038433270113540870302445647953483921339090339244642317390661, by decide +kernel⟩
  · exact ⟨2846505557922420680866770597284374298288014906650391529162426580461982411577107129460045077133249370641982705116653458619369452235056463225660302592483881818964037662687851712031700175897369463115922441328561933145205497914456803964586590715716814007087085015734863631063483456389096702997670279686908094774848881158415218514651342121380757119393337768677915656839700855561609272948528334351622844345572057076874945813048010394450955009034039926537886462999360726081014403263016643990018671372, by decide +kernel⟩
  · exact ⟨951508190520899512898584721832129053188961803603076513799245121821243936296660668686597685487618233918124146322979946712471895847115946988804834720420061266190785521586734441107028484165517654972270337565612434779401715183827301584142887401483576913795255864404683208156069838480271223387867720267430594723709955768482795158316888263647811506124164355718539234492380972738840653470670469809308761647996690331337818816246763022642127881439726213349040380431388314247312927468761573131272286268800148229913972734000263154352385380587858302701944513838251746882399262779304117111218000516306428576048006123742892592788006934870020508957284677514635565131310416596480539874684183123110672621128245954831246, by decide +kernel⟩
  · exact ⟨20140105360680944726040738298353924584214578103727452726492094810199263304945987774071553478073641846843906028329956008884487699439113652019914194189477086324875594505395150190049592616693805216315419701074331709006115933529230442750078452077174281909287231347476598069959318852861444819870115260445023104232506798909611939804255158915664682326994445507042264273046827954857222783997651856554060045846719483902490205116921340184084230078084290241068227573104846831989228074481773168286423380667093789337082035837866245813897183567919201623436851048987023618954126, by decide +kernel⟩
  · exact ⟨246393880067195003997370480500722465619523118393087022712323232300059446353778531989431484922698022802568831655254758814380381743446182873291751676756841851753470927254534210302871279062092833429034828947868243800156690703559572555065084997661847286117752887793870991355965122885305365830299862981629097189760233617405055587631042008035226717602052632774759377459642336968292812651420699731868834215915473595971007197122494516127411481394885443109965811471858230378002535701644941365029966006617001833162986770203852029889434445, by decide +kernel⟩
  · exact ⟨6052333048704356126492049834824334781873701487927839307408048698456760593511188968491965806004333656739835152863174503902554788302386759973939829227677502539723705135474154451113871944279137337249110301205681333132926905680436440579182154903850495017350576151813719233142537935843472449320238618985622810312164946553556805843790628594316858950954746786644780380767788636503252684744529657950425985286581391929387122129496953458703168371398589840322881922518437191647103960543889740613, by decide +kernel⟩
  · exact ⟨74993096556743186973832300574397856887677979470822766054626636394647174152464549079777558769105228022578667827960045118127423518172821289712553960986566289440324034346287024156433443661434185493447491599861477941327713150905276374629008751491081797202085291384201053954533972614583727594456335082809690059831944963897848575506714489895116413869835779488970901730634255074829035864848047996482431850176072855062713525089236466813725067284540023657221, by decide +kernel⟩
  · exact ⟨40548943772576067240001749651858831881422260320869330823019683905251395623895433914879238584776609635458179250762110051166218850118896498386428949890396149938858597005558525117020898847360011369681277687652552738923537931298435173092721073590574866740715055939858838848664821091440191195093157388674036595343857960776999706689640739429796162723499181790790242626192417491111212925410129321089602084306532512716548585202959637063730217934825375643678989640454, by decide +kernel⟩
  · exact ⟨143673054943176422808507551797747715279486483690299136514367703673370021600075963269840495726049982319811931436720910164261340377853975969427560521046945492341282933602626890148418173064108979289383569568909289290557127595738350861175213396678511505566054314570958411376262241759987934050876202716569488759166838280004598193750281696786542120239843157666588353932244040609857646897052220435721558923018678370616311356488708622601036070146821, by decide +kernel⟩
  · exact ⟨269468756027133874586768366769719274020814950302710906819463743343558325066637504873520150371938385878727880438115958555154468174418826942674214028373400188322455738553414836491697615069777201494901486171509406952635682261869008220251370400908644785182945306222605506962023220505388189527542653318415804436794193091507771483928127605187608984676844331958829786894558778546904331602179815089597266230809728670866926137483556998365956, by decide +kernel⟩
  · exact ⟨7410495370393434626173225352283880670049300897850402867970306259796370703068352619702238903184784046839378959785100233616056072530872828457772423899182446423345214719930399931212984808529112746648485112039217548655540672964337937484395910039317913801095521597869634882312583959097624217291706156156287129649728531634674566886147673092582077427838513421338802523092093792833091619752491094510664767754756768691067782654411002799621783230856240890363292007366731398232092370004744126609400019286951380759813634183661008002439817540194122180653362664436129852794424015293980043530965804587130550613329589973215004638728816816040302384154987674028903782601320364300346649940091782, by decide +kernel⟩
  · exact ⟨22695108396596839590068924480555813854807116353196618274511411004097502050388687040940345756204153017341673444359635118058306084266148191008214560642856760303780580989895566944379064542679873192536128444587020085725279392171949010935969241565979907782867461166492595110886369909713757986215985807834748121712935622749221533938185490324268774854783303476933927626598812511638730150680398529134940798758687522964236494633802877795714993614899079240736196847054537904965, by decide +kernel⟩
  · exact ⟨157700544825160200881360329594664099485126787043693353998175503404237410641984774863471858544867339605486889136336046230835686011137249518236711574562995556648381753274780450345853831872648560419996167583258933812030732903604863031740509559920070881709843968562119651754384261103081161429895493907826360950271117115266558301403951074319106666179451257927677534129151291104320415190906839666093820719040970199066999054850446837512008957395635641766444951943505693968751048430136255408871406033770363313985325397014956755300540790309413766, by decide +kernel⟩
  · exact ⟨1911066678513107466325998098567148997230201635867210878297171483246761660335834060451564994204733800505407983072182796264311326204373797018049089240836321205975630968096695095682817164691773059846171739051108755415738120844583149210412788951608888214207224742609250900081861534165193700275115818303773549589630442776407166502451198526171524421017163957263189574515569881267267687420834731081813334315500352815603367408637055733379241174604171386014324099015919188565032603176789428645851352235083326278, by decide +kernel⟩
  · exact ⟨6674806879230982390768582551395288733933412527022153174472788160294815126777336870302398725406092509620538810962473972452894430509246134705585018566835583537476422758884623131846673066725689409301257209372373751710235208190912762540667701789835813058230829691257472124437532536670015119680505146132325869029704051678327625408165284134575013550580105396723051940598906560621208874449430735394425517599983753472522855335709554907859267069565339716381323772422529891105892782201621467973, by decide +kernel⟩
  · exact ⟨15135570438318136339917256754692307354930128569567095464857458258792350620014334992284067754796708398503005305009502142348026987123843646231999884104420329919382224416913781607699425107301268791823837614806017729314866830576589879014266474459757738162457814113450051994604986834540391610508451981725083792234894669081364941143118535519388354630542626125064609257838778397482891350728799063836340696628437477264352724358061859867981518788888592126373379229247256301882065954219633228605414039339331305036192463478924210428043179246212516743137794687397814962846790237053766, by decide +kernel⟩
  · exact ⟨8008679373331546039615535045593813856473416830508932921146161118862039048320743839837093357975453565178851768556393936217332602473047230587903028442011505944706021028985266710846265074388959784641193009864443291512297531101174425549212119488474443956898633934882810754184130385460328327502685008650520689851366385453528869941176834148458711125179279926659135071379726071535396495466550091352581334607624454067348764400983269853348423764932610085473299511167239499144323793786707665734, by decide +kernel⟩
  · exact ⟨8142066622942717821597693956650498938898520089235962577570000129524719677881536444354312235900368433233600082530709239371651642856751059336824850238851409755905439547441495250197394207569437976079065044023533824473506246589118851434157775272100370216723854238624177379169136441884259865732911304167498430721608379645380575161864789796159697509328974867452029268639922512845333920895927844425739528013592037662486316838414425552200183328199837878549699740924305773465581229221750793030, by decide +kernel⟩
  · exact ⟨4719441878002302423159131966704776838177170325111678410087866855264427855998913341718107998361504318649707699761627840991082093572815615878971576999714547562866010998860886920446811289121626100889892521366209219724937949718721687579455076881644897219567138546660308558605033074858523966320222320567891676544831697614790043760496302928810233029601319608634818864925342446490932526240030032583557423706982018269176803245263364004675697524579987795925368173629424697614575128417649222195922157593578709259357277881160416865998600616164248086274790705682220622521466642710559159607020242625414, by decide +kernel⟩
  · exact ⟨5264956257016063895900491424974749122913826069136507794922294274699104117907737772614588612863457367402991239735655170599367431072303352191408646454133496038654991007299998884351029694533855635911977227360769087348572270665436092436207287092845139920304670462423803160181513364747475642132349234210011542729339770453395352312924636627972167033423683374187397472892122955795151926799718989735088854554978387707571527063056365998030047321761430691822961875079944979392887358255195030122229456017269285678631423673182080629387226554874244889431990423133291708343442233820706813486937166003953262633912584042338696621736142169774703244491786259679523694721103776708877951563036259090261398, by decide +kernel⟩
  · exact ⟨8853465286572358147396968355507878463311197089163870087488309791770571698995126402826400911767528417599265684133223031541323955031713243217364569555431881861341391167755974130643677355500973635089672489770797525881850191306625259521467955646187717931261563710182470311024728963908614142249766046018840537841301014612303775822582229777309027771888996879261859835712069844684984277405269380729102429282633998408393770023429633965999759139213539431862864802224288899289482784465606685507, by decide +kernel⟩
  · exact ⟨227692076779464636795458847544261844330104889446305667949942418011749651905958309432063909652926413204504114256829878346909353431726765303045947995678484643861560371052072796678010687409381659756915920256157731712635696158182004060129365046892601016837881198305370360534286702131192076362503234809390169997246827121904122120855584741881756316573744342272696165452249062695539203408051364994234990446489767842622677029003942517785723541340240161594056200692576851616411152748559889246567551734983314239265767460196358796226834866487416861780021986105628281171305198976433425721112896306865006026272770955493137986814060933917194150798, by decide +kernel⟩
  · exact ⟨31642188125408532402820569934851126215697384937432669740867012785305540736679521750757969921499576900794693885050925775862555420279117618886330677332247483356136337995493639858500028655066499451232980556532905506638586650003020192236788119124693847138021143583002435329871952972026066413730315300545008520094211067154632367661391311429426448939361669483671225355539382670854854864697841150487313185746085084827280133883593610817283713924122222464502409067547320931141, by decide +kernel⟩
  · exact ⟨1529291346099409968290615503031110306120775817383870045664502893381333700738741649391093729587831345982899151847387856124242198400304453130433617626285222514737494961843754393384691598423722509164228160740969542557690317927129439615494468682846724533595369467961819544101397840395180211487636434955915844030795073791609954966686615597224426234049646601236694557960181272296890460461856107404977266388723553403284413634959972793010302689443525205462469309386371973489479035376466915809987112360285301561520215384982746832554884864918910648332269223166953055512951319337032994866790326716738682997660265767814, by decide +kernel⟩
  · exact ⟨482916839061620819747243324430472110689741797175182586971479177935477457723219172639323300317097252294761223821829120395873640091105181236735465410116379357273105123224472761340842767868855786570363634444094817296421630046055461175417850328052244178521180123625630722703127137474440799250539672438357679184967377283897251285700078877193690335162415706191796909196007538070616385443953995149145218226519149891933624139420756726806189013204138414330861749203723231329306473812138787081540187699934966052274441471570727615209497842558058205978249939032998441990354871860409342198992396765116156925768340663199314427507753221213713524255008249240883177535719005352904157995219519373058541719096097138418088896956390048126813, by decide +kernel⟩
  · exact ⟨2946045446566171536201444394518251219140642036821586748927153406039910114076269285496157561606478118903164465875155076012611149202412127139992752928066198173390626758685254312826691745765263238711830577058582654936948947572600274800187226277278567182300575631471322271487338849441498550595017112460073912599533074236098717580418747162846164875422080331439362398206754473666743652279655732461765002758920983940499738717202060118521068070377289731497263060349082869276247092340166570988387439696551468552766537433906149760667570133697876146025359432690598917649802331918793453099559945624322695352970, by decide +kernel⟩
  · exact ⟨126962257679459196667448656782580970396180536900629028861181950904963778892090677991018407949941363424280364814922175983906109700084325278579592357607591841282330451101700931582219315581940915772836862627707532652707545478422420553479712329608892286925826551290199621599102760227889218406123658525555557893888376521464918566186261117613003561045715978495484542119520199144980890206938924585160858927188948885711407850245521030163124838689010659291959069063793531442064681675549471406474478515862140381680608661835801187768833238948134455455277894, by decide +kernel⟩
  · exact ⟨127533844469699108775398654117442700405022470006410372234989288440536085690664190040687210841507603871210002796703032042598946881559874856917108098647691185683745973776726386390989009726685192011715160600554780694377466856602248020555528338633799414254074396180123251355806534231108254855799800160206458630230263620222880608625112081220057383056650883565916639956050558786656116476269290154726577577619120475750985825155373538836653131067356240488471330837325722802408134282701846311933905017639247085406547744969701895638891707229155955276276358, by decide +kernel⟩
  · exact ⟨119949633682058838353814921749473860634635003779327756203635450135537231646119701489312762809614353852655049343152700894995793509819946574691610350417990407710646327958244093571814864761238378251927569254743951864682708710577273253587754342586790149825178529585093127418207504725846809507178469554459633240312572813139454211252236475279625586203322270928918560244865379645268585017046493471201386770282866592067226084109617726873918398775264858100357, by decide +kernel⟩
  · exact ⟨446438088047152337524259522093855050938535234522012986772847978735289081273479712323904578212511830723695087393156175508329153558798606792303569430479230419947114698586566336693266989435984941008078078680041603313214242083022959338728300027841620984899971593016248814659852370177026812082203803924220086138062682579352521817748150541151219529329325297734839594287268441166380565968425132486418394255580020409341300158745564826616780008705056786232280311699517215617822220807714736919301981516782955345836824347463665958834430790, by decide +kernel⟩
  · exact ⟨5397673591155897475271484630473565360384176111392956087795899872785087216211922659816837302178028436298008370948375606802419230936428779492482463142678719097219974848010569860381024654108842295676994132101922692039165365747927774995715397909530264660395210820064153286488411330274203981220130908741932057560643985218600344224132423914400932566814692832781676537064152669671007748356857794633545855134610208699263673990471706865030994785138872073012815659350723038929897332901239458719914025798, by decide +kernel⟩
  · exact ⟨1639196226007350103927611041572838868046930704035149391748464524076604972883736024288014370293915801951802644729886873420093824518788541397678336530157624927957465506472740805692438254184102694763323591727852356286301799988784409962304154241773825950382412206392479914678782522519840728384887936597892498914880523958731266051848503331284740378351423348507848165148082727378394721142222323544011017543154590348037866902235162712074917482969016563454687368217615308415519222264805350510970031817891199891685585741, by decide +kernel⟩
  · exact ⟨3288215057805485889427262722305982478222220647790391513730086521036560765646207078673987990757169143640992069756520409689665137023946800973461148154295479352076276447670293033986658488588100075700924168915378820978612590691412114419177848280847125027715476126241586596344309315616495303685227094251721906734686810326908979749045037690637232596252188800203317717122204104684571291931334850174275294082604954920171372699860990609827821500982857393535910282782894198388248824760056048156734752756950403118535315967013908278976778779355209236176995742431263622621255877044781452401406345952130925679502, by decide +kernel⟩
  · exact ⟨20300478571319789333691800609901121429182375035410752266162766320007441036849986352134631085052311349670614790621298910979264846679182406062860090667411162861228337013309212735257585621313834284762727962391275881423529227716302868696890546275427844330652917210037934064062471666359322492241178721136692658798727995477314441178029348577413222023201955513262743609579596659312319611645659533597205406878737171424736558133220312744894491272682532505076375728694046588499967894342, by decide +kernel⟩
  · exact ⟨70718765134482139355187358747507063620979973888884750928890701591865448980683866363750620235621374634017983581858420270833120497972820523222982921722058002503087904029389137708888175718748760229306902181352088373442103128681163594638044555610341723844036761425993666950110991705627082238629265767069553441427026694005488320716745629150752883706747114316237260659919035285080073112328994022648045089784476985636103913964613612033065950916403675706853251896133, by decide +kernel⟩
  · exact ⟨21857677068542906040944750098668879485990335475992476024769963203896792983414840004437104244087777453390873143697899590608759699936071249049116346306871515973012850819513654824585342730876652377300775242482822420058990309196866005400728661077637854137514365176722643804985254279954848313726458831961992341307009388812644370512678627777261817509037357320246050754597235156596339846219353567035011363930469510804988303859154570027522781337747060983100939747371026215519860773912303515661616865236676141513389678925364696586941281771937996792601479846661730606202885332296582, by decide +kernel⟩
  · exact ⟨83038608325031739735241354492642350104712609752198474723025182466477151379928911014390714628338692381319961210169321342056953370531513897219961697440034786477078452761722396682444661577134591228974595048141953800078804392979712453663747155599900247687773422225247146972792570823498647710989706883062895235819098293059030525007607419019655839298376190728918443363172793969146950650396061705005026704388007743117225633149257386607620794614246797916824836740976071914550699815482728679065264651112637222205848331676442940491164933896426788088852226059619780539197051324942646862998269907274725302596635447040329239941325983604002591835436461049350022550, by decide +kernel⟩
  · exact ⟨1003485836492735490897929938080983984755615381418474983702766976775453100390676324401922194615686951948026978324137623569806924847476382282547548489658168395050740152796196527825306504806909977139304357190646061765457116598183450278625292698279057935627811308782754751761672370305434561104560587069916485267074247305658142847717931059544906582163905973604146250262004253214644364614556100518973433757402170095765248281111488096873446673311593373886733518585917242531707884539560671418034617506191859667413225718064463055983510009005664603410181368331207551478770802379863434413701045139471367488764899323013246571861, by decide +kernel⟩
  · exact ⟨942369530502716310569676913841015822993156563427298651310830682828961401064840428230303519322084036243387403046494068772371268017551342196270487898729764655371313428440129120641814988036484931549014563761950062772695579881237489400156680511979194387520234626250268043241543385822803472725631481797381611462267959700119080226215609605912079638227324568689625511206633189940480579034515252362724428714714813732377844534154051668243668443343381958186354724548592955175075740099934215975743583390726821995173196595960567105, by decide +kernel⟩
  · exact ⟨80437075888514665513832207946134152997528382883250112776289429713560703488696871311637383600342056783724345086166074979409113282947473742796168666794476083363275723920179375663718479251750929491880072028709631420151209768207299161260237028191465669999020609148300728640341704144018414511326643128535992596387631235565035537604507053393913914073289331520396132601978423925641876816709685572582887148108846110041110814001645972875231228666742560512643940451477173693392932611978117327811618707102518932526680481874691823017958268374096803434970683230413638, by decide +kernel⟩
  · exact ⟨3384839866456282433331496917780248387154918687647896215153959626868464933182147418680605430994962088441441440496689569793890011723263507346359179997710528821342541175678086439832970079954298786776934586114971560784414162969857777995701907826592227684892448565841825870006397559362413405805225586531094018946047902638442053306100960942019460538046670939350314510752047325722776391879057563466784786673040424171906635642425182266779034537390006421129605099160062571131827148470671000017898624527828796228, by decide +kernel⟩
  · exact ⟨1046387138735108829321401093040248315548417018475054009786644246179426267980584078468481184838433397543399449861133780299773571946676292231740661828955305171390621106205306549909368098520419313794821070423620182847118997921804996919395102605711720765728206247497119863108672928713525986567021221632083751076572422252209580708970015156487347391613241896609571365145483887220415685212603573551410845461381395981923827413490817857023470635081658133317198418310738053667994696602907306752782220102621398474601661071357339563357607467301837322841482028436140661120402159735606116208411995801736387285357328698093354967950, by decide +kernel⟩
  · exact ⟨12642912597075204872567116171567135748133634914777166906333962431857793290250594954443898458141277610672401401481608089173876583506057159193741424273392874772859759007643545280812501151532024954204084887164551654303658069520967663001113013736671080595787695718743466975660839789056655002887468000205732797698231680110109923585772527382469118616665991322357637600968694345233059927690990510327494567916108647188327101310555295613651165212061894295865554281544653997177945348231274914649121036022001655020493571243471767576839463071922553222917166569810544201855887881914115377419150, by decide +kernel⟩
  · exact ⟨44028663248876182079355230032865404816688146944312523354035150713512504295476466290511961850961268351709276295874664425580601939499320312714419358687552888193249488072167350259589175422391644329367958907172645374988527859711506417976693312868801134619482166862250933769193834990400775983678685564811362838261468478945083830247114706302759322273720721886767640242292794688154695728306815172612685029200135539008198945500892787023090488490152551500960439307360785451951741014595978573634268493781217479174368397088048285545535518055782786927970929903187313355477837, by decide +kernel⟩
  · exact ⟨6471849604812760222109473924231556020111816137523116002452326912062766917654637947752407959067690429942690715103791970002366631528383984737392476125106345978653047575522513592696312107066161283316809294252208915579510702774999792560944721971468309874134550195941512261802367441431143279851213569268323515102892318004013984739959132990723479742179029201471070498373791652763000688111791640008968064471545055227262727014675480979117017952091484472712023915915864835900858935408206175147975263044, by decide +kernel⟩
  · exact ⟨3779228450190882792667952026525774259043784142234341692228868991168744101578595846248236938923680656373075121220383336106540419968110316407471495278723085488645212706282670084737781316412324987419506088804256282720974367015209471097857700877880544517707311603740463065740368207064316980031940326765617311682170200578327215816486338576255034845861652592563632555800200694229407827924474598210491552705136287851960603542821271607776673035642415833415554308260761860118589751778368350251341798711998775550888163244642573661336471821360612015066769606921805152042310304720060723942181533530101365891974, by decide +kernel⟩
  · exact ⟨45655556417819782317472990140445913089265956072939100457269444878654576302244115646000067085469029162198056740626884872797841033253653678843072259299717743177448714918939406849177934211036410896315915817439200162910053937711823108650392026669850784530281242167960747623400366629130884531310931501967628820198553633857685849397513262187715593373774931172961192168887453624787044531164380665427311767481970829790379307909124320837170654555825502933377346206325075462768042291056893294624088748267322246783207161397362513640768196915510791288827853242143663897994118, by decide +kernel⟩
  · exact ⟨158971117842212780570725845579793270785521201701347237376454898575311982019185617217100265982573454846993340580891725584538800389831628855378758747403838908739350684706147834664087942992956917968956662606687643269305790134676719811079643094583269465551061883578096201818531573343192577363260391266290452870309335742510951941346273749835658894721271489469216659737006467572505784323511327488153002733805070609712653816782052643408543970371637779357338242883831715098590774173575993915325531787594089888420797766808611550742993582965199472107479878, by decide +kernel⟩
  · exact ⟨297171444875951482099570381713797701049091549630180097614686722812940461997503433578047438968178425326603607099101028160290062341795720778925673621662475703111541131221931635465836220328735291113456854485117334692999310105228213410593721677681689976728907856801736445865946372402511154311259101974527183228671284790662613330060113905135373913257934667422727867055518751950725162084721391856083155925191848368695402686369290483900317191388787943420093982096079415330005231035388741781626422833601200110286604811515213955083862804450792261, by decide +kernel⟩
  · exact ⟨10157194723534387241359432069592861539126823736827396409525859661472681229696732124292818349879024268207977673815687125133715693070338398931752261931637628455535466788032481584143263293362073722120448807316822744837347830281524892120653586872781127097386588082138961735485345669176254982378199629538129954721549252517784862213329867338229763326372161492632396463775088724307634049497200213394732256771284112072019254115567641746653340631701249994012644376421092628002538500477294677170705155317117188855643080887046159083535125278751710911928202062365507206227518096251133793223276439297850619060624283179022533519900939705350473903506488676512005099912694738025321690955543296117575123716695083328243711418145540325742193710367857786161219306030779437389404789754561111460422324505905491777694330035796541592683010121779559574483247320692902926047661081701252686061496023438201168893970181660161619510282236599196001843517070098801372942536014650286555529064889836990057542769581358663837461678233289985744340034092999624140704839090660267745170677159691772911119166382, by decide +kernel⟩
  · exact ⟨96434710390174305452034652582372932401061266086994525811021732832241057011430191343718064378026202860544145075834886133958877524413640563788629263443879629167172997037449993529765040985616094000220773302793991603124135516132496637955328400481254619937916980671722647668624989402230987364390760545454529593284819498936534597365722454752501140606589461858794775648340002089770215538564525710350487228513862815624404355559158274213104591231915911623426791577507798261883143679793402660405128390850348220023411650087874060266948248147520839740065486750062287491975804889947617274601933928138796859876311389135429042640431925662269148438742028018225861518, by decide +kernel⟩
  · exact ⟨4107711276982282436727506894323934763067667624940829039135073771183552183449149994343093407233536789422824504204843667282254012472313448475674674948108927855840190133643172543079544629919983673949179743695756866553805130084809142873677877132906854781204873723795402211563535052396217649766429984640836948659947494404779549999275636826321228198157621493304178386293533387133613694288637454018889256351688636849658433970491863650677959934083729276798491101360780470286607822136260412299589201909518106309311471492631270109938936649934552023257670481329004567838088987675931542832806785199047554917254, by decide +kernel⟩
  · exact ⟨1112284010661697760503322631699313804603415500447162302324428972712731297724844581001472434245993145263786533735091534046245975010868855695943864482550260144389520881391486841667697744874129954945452299626213305435419950924327057937106976812664478126661342054850132202717091802907046694544375040308465679518918041353409797471233760173797299210317052955180827984529113229216222808594322855371006434326836014750686306504432197642731486967402148344697898728552880164854392024191367137069092158578078175278400346624197944198, by decide +kernel⟩
  · exact ⟨49774273295260968805717204058261411139564167647452968617185275171845461592236861548242337415321863290543490752586695914318707897543817325146064935650845337959329905157108321527400124523311383512644307612319386047946008913032592457600589605627578874072310248894940173293357233630577042238421224673889003342688482954922954104692021231901593462735394391654402343708960292003847779662029379965447621724096937561764025892283051176100726398053186300510173102076223196190919876956023787474293516539026730526895327681241546768605630270716546702155329187058099860752589702, by decide +kernel⟩
  · exact ⟨48148007624204893561980403536968581119368926880182717067441418598087937508451201927905111547669604315587008749175601950894569383374629265850224351541226590932233482736744429254923927687986818103145127249618922113309862203865055047691128028888319818876680283140661066583095021058388677974075130865885249221265641216474849514680172207733721769948688254989213441574207041420463478859154169099171352293678394370853014775197385491236782144504721960634543356843021866648324, by decide +kernel⟩
  · exact ⟨2154353125412710930399919481192299790250505584412756014975722262414256117111437140145846576714692610891151712964797080881042374043025754132502933288911329943102486730886892216414281278850122134810572845665643881140007013025965241303328691236136093095381411973823758301396104432576724979444314970580610880018434358056611255420155004572791472326902289356677689697484243755575860806336158856214658625522708126744898413115306261454711002885235793838104077347686934875847958992252988209694551332810180518017512792902, by decide +kernel⟩
  · exact ⟨2161233351121371174562842743423040532656931499108903341596533267474736118548677499877257253988004921480256630765644531706119876749378008318403903194207935278542157058755637454694975303584420880199398946814771821058780761315838419672436779930314947613020138768521073055912389562770134031831405630648158828033716372094397477527344327571629704198059891037076546410859688708051561854378854092480685716293061923480279481390467246045610372285452347945742688559965041188276726988270201533772771491562489387895906657030, by decide +kernel⟩
  · exact ⟨7569896196551369184264346911632162359406716837428883237464621114640057860972029379745667384762632777683102376475856730682214806148506408438821133822489108522022132349103858931219249962522518463242150768593419479877441110489495305896536837872813280384432844964665735792807770780659799824889764029521877486354357060971386696194837564305019674845306205195447360358585988224203361153145266547921831369863469550975076146139813269856668653786839574390264577341064412547376480598127919167375082803973, by decide +kernel⟩
  · exact ⟨104300311441827250294388621830367113430486078050721733402012131110833041324515114555237332066191985180767200185449389073917458864278561824821122244804148515164410626410099069014155882158515204893256336571763283126241582105823927185933837602006045039160615680473530034039448300229605810680837913987685069013935826611209835752509759477419607083588271965116732440729575563716529258759978392050644454072967927523317718392405422709568901429769040883805674366034879241352011121711988724758367277127715681618150494220299982099987826127975824360284178375417678651174648770810671968598938659393909707642156361845989709201079704494723286608402764963574317671310, by decide +kernel⟩
  · exact ⟨633096438177432842754728312750764175555455551648354287471759886640655890610172456186448586619316029499931453618961431319327848060391025643071508054163143780553105628225906945788917515262006035604528387458663671500950734617728207602409418823734745750585994334554773363121715288647947213352270226419691748982695967006401031357552797245387811198018057423147842496393825793505665482391885846839449876936086120660398063841826984580596241885102737721906289408220573606722615917428857155340676727604696098379660250341210297398383686412, by decide +kernel⟩
  · exact ⟨1302315577393858588421533496165886569708248151875783413492529085940180563823475328829621904852940972532923826838043480263849714225438224699419071930777073002260402776917323849365976019276070269684478289090849034346798679654401807577760740190037684657312389286926150953758893979293379252004445312440656413150263459116845314219667329500825430384549203947207782638374854293235071672009898234573117934016547923078068056836468891383710032624279388818392840777064010025538012301403329696476256537300191979340360446369123354489730825842299637486017323521116255788228444320468755697713585221600535128724250170257756797821830, by decide +kernel⟩
  · exact ⟨7904084289961910108518589235108741375443845209396264479590178574865338488586989912108852848169956609697915870938486352309826011963475544793674220481040971850723802660330969639046871652816343834945124906606615329187050523948336865698369892002822770263630968035030770174051220222316698260616098906101416134649268837384920096235869266346893451482548521303496035234004718377209818503176861245047364198948667997338027823405178618701262704034478591704906983970266216077036853984067771719651454378758, by decide +kernel⟩
  · exact ⟨5221935054069833807864432284599339594888316353628482995153712023757041378030390364117594332909030996211418421080377599383010480361899906384500334292068808583966535956473106932989517917567470489608132007873008399888738360637628230001466940135563031633055932930072343769288179313835441320842793192964289109246992998033629994530226056161983020886877021911021064136763154893086585154500929484427041637279881936411371465633029799063248200076980438591901821659294629882105253480396250315831911042526046093061091005666150931269243009086648577993359558324325606637514732291128122642657370682242344740787339377081686670371494734187398156480754124479288896377379390473239406113129810379249994460061413028379722375006572844751500554581315984047671666297395328542664909108029264048397598801084729124766, by decide +kernel⟩
  · exact ⟨16251816114055925951265332575292644231560702498376917880239740660039587384463084368696996360556876020571203393500836559602709233135259580875124283795079677646649036520248036386363837216302986730153619412055089528951566952761818282239264347048093905811063993290674910376389792109861168129025165377677904808305581931914757968977184348857279615920283771635567919267776651144114509386789360361135626427818160583278029586164717847552210019553975619394069602362700607454895529946111951506963918557760136780230094999613975578808699704589292020436602764975633644956655660733238639066436494, by decide +kernel⟩
  · exact ⟨198982193047082287636944715846516205131791688034965146139083466268184566076117594928357858776614004623040946787839284926097985205616947635124036757966075081296431975087905593631703656848035913957983680863920284965339040082308302238843397851298431749882185315020184248994583193011640337709301575671445961689585216264559119419948045410032850262153207109208235929193664261852226930694575255339918505891506118553354930623626656236155646794593803200239744059326806533220687595129219247131179844436896069153016593175693237629581044947290161639853417350, by decide +kernel⟩
  · exact ⟨57867551956453345066496452625254144759226380444798314371100896993935855925743264821461888787801188367524609664306612738481293134604252176145343748343569106697876850099603674901693766340204168411638606026961627322110138258633640523239790192261584087332664474336895492000857715761074599571383585100731462703146857905556781976329517807231882903401607038864621549746716418050656384927540958943671790858289334133351597451601225855315962718716534896865593345181661597882701680327165576489396694660855227913027987496606209674800739849665697498489097602616667264959726413, by decide +kernel⟩
  · exact ⟨797042742863806755885794830121359283431267919350129762825046134886911030077102052061617083966917627050011369672432584610861011073755749357362168076789658919984918956026515599282849985503455460278355486239884847349765948049249412484435199161788877283631527562494568929873018843991984439391293151075011882732340591248418051186796888995054601368283407620599127050034927758289229144310989010190194466498202083175790422967131542617821624974327020560531030759638537122448620139653506946957262366165452561525611695877677962447734022432093675616465369652582386551833885387296908803128395876223444046505517242198986872314303682545290388015456686505575587360491224474477996915602085087241961243065486171727512246914018608089228694, by decide +kernel⟩
  · exact ⟨704239793451259382578332571876027976351936655939183375238803172838722867341491999366498485209359070077077241001751814732774990175091155547986497532304867181042674228462713420050934099003101884056884299128757303400106334255716737178542359056503510950859917176414424322288039490956830144776392330068203918302214734819915646940779956704907155063512625120885092794104755158691750105380135473091726845542607227897497806769253383747387268523721632191062922137534478668913510931122124162356471310291329366190778526728234238440440357702, by decide +kernel⟩
  · exact ⟨2450202830527353882420323786458871259634721105486439068970791129134160784553255178674928583103171208546807222213394604257064607958290770561555160047298468842132411880906224426908346710576663955224512846273736709009701711664809179741129139420895380121638611274891786418392303202572209782596487772428743085579745843362111950516894521297597137507510424830080146404432832958863539426331672896549502244650176759288496443564248241066698217426537061136559371261100898769219413895552207181931671910941684473036517958470, by decide +kernel⟩
  · exact ⟨9808465868771404894042657280958782372142963247813502691100887501303921040835048181181104161675590843979556670526847901234335282883180219066077241198779659589341440558461816318435600657685000440464827208278679948082919132269269672865399866908907511627794886736625398245584120022445933908433443600690186434100767504263058659666013431586237067864897983913919482128607157095816269603770964502573348166706986338466555802697573958930156901515231874324844513412503283234522723633567601819249151972878811123693418877990697133567766755012548784666007538968740912009871667108661472346388504812319323648177757285907307832558874492707494626628589447181987189505330007062570176097615520437571773326, by decide +kernel⟩
  · exact ⟨34207069603211156987090009888980992794154140041349181339060063750562282706217834258540719676941072349617397863448393658469383405907046810450029627222528294010155619839185614800911193026896279287798346220546735763436220566915319514237490579858799795769531197514623695955599459560518844168254964873993855770360513108391032787576830341475026446578720500721953460358409794467362277725491622517265249298593384928106470762637261514328978027642205185663946521916411009206455588139412428164923206939663738878828939571072041412212800023079942791974648548290826326803494063825363118904531119060734304738100407810574507777678176569749457066003180618611251158594019039524098171782, by decide +kernel⟩
  · exact ⟨271144008341195431741631936402102314280347118590231664854592265913732015015701453122251412821142293584328388902409033788809262613981710195593501643063677456391960656179311540405447340626665967518537362839559488314079833976257328861554113750531607873090275908193227636164100800223304166632765180832286221107662035826796078909170514853497794348802743298922958967196231339666465370248258709662187129425236634966457902842137281998283876472360054752738881786657519558191616294838375487919511611263133015690940758039015826562201606045281072876946155451177107479017816799272947221809247621832834074584026511000883242506246679654300954815382714804268443056456502809728167297337856252393136848947331320516342688490026371189613083685419896114344971179980330521652345035009228063786658917867218372575079703649614180116838958844823162356609842574219995452367390819643924593766555074542125186103769109625437399424063858468717568995859245984166, by decide +kernel⟩
  · exact ⟨30818327026648231406273575236269452178490089465304043072867894758219606541434643700826592441223656069840905634130922221857841208533919921115217299403069396894212910098295356353057915710998717633731619789813922734788968845396504125570815077297655319409894142446916814457548386137445591209677923935432434232706281197434828882886386716607554661377812897008416786028409534006236921541993669043248464325220498095087418844170892328098775969069627067911650003851698730954728292508422, by decide +kernel⟩
  · exact ⟨1492166153162017448220861686334438662585470433338497184878122522051310692424829284121583019133148881754142383592877582680495000113632700620903580816575209870293171807210516946702929578502672301563854266185149915985090875709921322523071978806230455302734535446333910450120866623254498059523934308535996848345710572901325109586181813857428434712280995166609686900021136407270807385111049401299058567359572581285984314311498937307933390988478532031997363952257180659171317253339749457824650127517581926090452578100510058066315939464993072928174278418304025281607718659279106622960480489242459336385294427771852394156942, by decide +kernel⟩
  · exact ⟨216772831833871370770381722955069223803622606986774402444932693214157282914852739877748430503017612298070722306411588018554368265603364433912491224448391435118977148240364809553035677498098061622963127082334239262924938098389518155853146785021695613941499180770353908398495912164048191798348830576642203514512356333638372156425153422865512682065767812295502686479559180097951460295646395725877402913197654561190156035500151425594394987804603466362141105200479580382845534058047808596813775053716608065409738191195759637738499100919532827381416846, by decide +kernel⟩
  · exact ⟨18050332176709013139158809021701625855227275112735268450821263296575305202419538159628977329662793100428784586253251340598197902443845696971909802971049864015941060202044653679865922516564813737420472548437357123047781052150849172330639436245774700982649045754037579503234505839256742909102240412055466403269897494465388182198781855527681867376875752243660464774212428495585177233105521839873316603601762307784429520942714587934713827948024090816888091728519658171488270107750267901642277263297788340460183204633086398359573798858517597328528482901358247867161411337995445674992518, by decide +kernel⟩
  · exact ⟨2642849150136682112254300311627959157730836189524523790289680860739041147716170571507759963929627279937413697474619193170333131289759756656606303867554930494140118867672547686248142996583929895771405488236159096316316232918980530811851218885764819465345079696436827522068550155429924623542223473435081332642253248826451170884016709528311072188276498743049150629731526576455282940671214728202457408238545896193122987406059859654971510708769740081428994066074704652148414651830326983417038097583036262118583198598, by decide +kernel⟩
  · exact ⟨42720669332301945563552267098483981855990450743952548731016057849823884990165038304211789008188017589419400203126585609733890723824908869097690804547101534105898724267639696622818942843640861662797693034203384497661244199233278244858474997459691201377212178977508196154636754341666023615826265042983521295642615648786698285197584244912754949291069681575767004943320142269919939732193891385258512986804261126267711899383780363093689330453298447020082803388724108684918254731674987775683113589751090373413028663845361506966215283584765203166331819454260486419466223078513355942540463628116059349908216641231993760005169544048856042123487493267406560023824907040074784856087594862796019896883525195944392264364591741913929291013519787772429321535785219444324380153646463560611996699302595226762005135312751598893285304504064709720767384724106166696999996526028702, by decide +kernel⟩
  · exact ⟨422801721257860274299160792906284089577323880566956641839349769710931772385888464953450559049768233101302559426505135135410213905048763714652650715704938984463626876430195389897878840637626500499376974551292911398900297670536848114776749255584941704933546997466217855219037286131942040044838767722005251859941988172187224078502432818826338230296381851901981807383855098903690940493572547467679384708043368718550776932761392867507804513554935900309245214886259463359459742646138841896586402857144230372343922749597074632427427378640999173, by decide +kernel⟩
  · exact ⟨527038588478278230584530934031556663714323639376535314320778492128401660749227618026922624937407720553260509963815031596538973335742099914851747920062310521758310940462900859866221657559414939973249128973064804405217304558879305985674343023620609932649788203572525373566663297300912717740085220573909172044854139068363754569470587054250301202770504992710130898625600481847161223651826972156358628396198159328469371312491804137141828814606990480010752494912184107052617950701473617418733276928958248379568473832392786888679897237200321064815146477435601594487948352999184823008830540261937737511167527589977553607120497280461144452067335627397275005465401477292985435192640837514441521884104059625484219388937944330243329579996757406461943379047719566930210494216698079749249994228353236525002883198233286510375626912059450774, by decide +kernel⟩
  · exact ⟨1832469618926125312800064783244453923779021039494870959270624323837638754770860205752973686224411771652535746084127991604364022848923919199842734433790050538950418621451143475447115163662317920842852109889684050536490249335215195364926194932108293173237323493300973453865300976373151931130534065830547021518820579745644496410709698187473842911402006954319996812171730637906449227212643063498722892923818897661147624784056924428062259993904401930659150689624340292944544385429617773448287049792873609394332915223460564065035270095244410469139015271675194575179335364855024881425414292341623274725651147988419693529600354782046558404996137557056854385860138313471149371459219632301459943888173844655807631229134082545315880198401132194069434363212520128555911400299445031416624538850578704840367205374794228622, by decide +kernel⟩
  · exact ⟨3420574236345090076722070052900474160511496242414010088245354436220819031341813929388415524873801341761003775468056664872496061840781370099017262231844730697576608494878848014087339587867508799410575574311245347886461747152134767091904423870048117329015045955865920311550371866049770181060440252913198716079235098683763558111614443676248798485128386321867396038154026543907142298471971661937576560075619025282938547284466516123928179173511273555166599797927642023775140517785169679063689765234513200522907593135276352265895971138983245784711840663393336053153178894991692870330043775637477235694617816722443715304233945263813287710645767276874077105590206105408277449512061677943194569632779899468392567122346288561496911399529311568196098817614615970379609094687789520908654833463627263627805352838, by decide +kernel⟩

end

private theorem smallRows (k m : ℕ) (hk : k ≤ 7) (hm : m ∈ cats k) :
    ∃ cs, row k m cs = true := by
  interval_cases k
  · exact rows0 m hm
  · exact rows1 m hm
  · exact rows2 m hm
  · exact rows3 m hm
  · exact rows4 m hm
  · exact rows5 m hm
  · exact rows6 m hm
  · exact rows7 m hm

private theorem neighborCode {k : ℕ} (p : Fin k → Bool) :
    ∃ n : Fin (2^k), ∀ i : Fin k, n.val.testBit i.val = p i := by
  induction k with
  | zero =>
    exact ⟨⟨0, by decide⟩, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨n, he⟩ := ih (fun i => p i.succ)
    let a := 2*n.val + (p 0).toNat
    have hb : (p 0).toNat ≤ 1 := by cases p 0 <;> decide
    have ha : a < 2^(k+1) := by
      unfold a
      rw [pow_succ]
      omega
    refine ⟨⟨a, ha⟩, ?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      change a.testBit 0 = p 0
      rw [Nat.testBit_zero]
      unfold a
      cases p 0 <;> simp
    | succ i =>
      change a.testBit i.val.succ = p i.succ
      rw [Nat.testBit_succ, show a/2 = n.val by unfold a; omega]
      exact he i

theorem classify {k : ℕ} (hk : k ≤ 8) (G : SimpleGraph (Fin k)) (hg : G.CliqueFree 3) :
    ∃ m ∈ cats k, ∃ e : Fin k ≃ Fin k, ∀ i j,
      G.Adj (e i) (e j) ↔ m.testBit (i.val * 8 + j.val) = true := by
  classical
  induction k with
  | zero => exact ⟨0, by simp [cats], Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ k ih =>
    let H := G.comap (Fin.castSuccEmb : Fin k ↪ Fin (k+1))
    have ht : H.CliqueFree 3 :=
      SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap Fin.castSuccEmb G).isContained hg
    obtain ⟨m, hm, e, he⟩ := ih (by omega) H ht
    obtain ⟨cs, hc⟩ := smallRows k m (by omega) hm
    obtain ⟨p, hp⟩ := neighborCode fun i : Fin k => decide (G.Adj (Fin.last k) (e i).castSucc)
    have tag (i : Fin k) : G.Adj (Fin.last k) (e i).castSucc ↔ p.val.testBit i.val = true := by
      rw [hp, decide_eq_true_eq]
    have old (i j : Fin k) :
        G.Adj (e i).castSucc (e j).castSucc ↔ m.testBit (i.val*8+j.val) = true := he i j
    obtain ⟨c, hc⟩ := fromTail hc p
    obtain ⟨b, hb, d, hd⟩ := checkExtension hc (by
      intro i j hi hj ha
      have had := (old i j).mpr ha
      exact G.isIndepSet_neighborSet_of_triangleFree hg (Fin.last k)
        ((tag i).mpr hi) ((tag j).mpr hj) had.ne had)
    let w : Fin (k+1) → Fin (k+1) :=
      Fin.lastCases (Fin.last k) (fun i => (e i).castSucc)
    have inj : Function.Injective w := by
      intro i j
      have hlast (a : Fin k) : Fin.last k ≠ a.castSucc := by
        intro h
        exact a.isLt.ne (congrArg Fin.val h.symm)
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [w, hlast]
    let W := Equiv.ofBijective w inj.bijective_of_finite
    have whole (i j : Fin (k+1)) :
        G.Adj (W i) (W j) ↔ extensionBit k m p i.val j.val = true := by
      change G.Adj (w i) (w j) ↔ _
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp [w,extensionBit]
        | cast j => simpa [w,extensionBit,j.isLt.ne] using tag j
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa [w,extensionBit,i.isLt.ne] using ((G.adj_comm _ _).trans (tag i))
        | cast j => simpa [w,extensionBit,i.isLt.ne,j.isLt.ne] using old i j
    refine ⟨b, hb, d.symm.trans W, ?_⟩
    intro i j
    change G.Adj (W (d.symm i)) (W (d.symm j)) ↔ _
    rw [whole, hd, d.apply_symm_apply, d.apply_symm_apply]

end Four

open Finset SimpleGraph
namespace Four

def options (k m : ℕ) : List ℕ :=
  (List.range (2^k)).filter fun r => (List.range k).all fun i =>
    r.testBit i == !((List.range k).any fun j => r.testBit j && m.testBit (i*8+j))

def choices (k m : ℕ) : List ℕ :=
  (options k m).filter fun r =>
    decide (((univ : Finset (Fin k)).filter (fun j => r.testBit j.val = true)).card < 12-k)

def grow (L : List ℕ) (lo : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d+1 => (L.filter fun r => decide (lo ≤ r)).flatMap fun r =>
      (grow L r d).map (fun l => r :: l)

open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean
-- The argument for packed_maximal_common by @kumagi applies on thirteen vertices as well.
/-- Diameter two follows from maximality. -/
theorem common (Q : SimpleGraph (Fin 13))
    (hm : Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q)
    {v u : Fin 13} (hne : v ≠ u) (hn : ¬ Q.Adj v u) :
    ∃ z, Q.Adj v z ∧ Q.Adj u z := by
  obtain ⟨s, hv, hu, hvf, huf⟩ := Q.exists_of_maximal_cliqueFree_not_adj (n := 2) hm hne hn
  have hs := hvf.card_eq
  rw [card_insert_of_notMem hv] at hs
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < s.card by omega)
  have link (x : Fin 13) (hx : x ∉ s) (h : Q.IsNClique 2 (insert x s)) : Q.Adj x z :=
    h.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (ne_of_mem_of_not_mem hz hx).symm
  exact ⟨z, link v hv hvf, link u hu huf⟩


end Four

namespace Four

/-- Outside vertices, neighbours in order of their masks, then the centre. -/
def matrix (k m : ℕ) (a : List ℕ) (i j : Fin 13) : Bool :=
  if i.val = 12 then decide (k ≤ j.val ∧ j.val < 12)
  else if j.val = 12 then decide (k ≤ i.val ∧ i.val < 12)
  else if i.val < k then
    if j.val < k then m.testBit (i.val * 8 + j.val)
    else (a.getD (j.val - k) 0).testBit i.val
  else if j.val < k then (a.getD (i.val - k) 0).testBit j.val else false

end Four

open Finset SimpleGraph
open scoped Classical

namespace Four

private theorem four_le_max (Q : SimpleGraph (Fin 13))
    (hm : Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q)
    (v : Fin 13) (hmax : ∀ i, (Q.neighborFinset i).card ≤ (Q.neighborFinset v).card) :
    4 ≤ (Q.neighborFinset v).card := by
  by_contra! h
  let N := Q.neighborFinset v
  let T := fun i => (Q.neighborFinset i).erase v
  have hN : N.card < 4 := h
  have hT : (N.biUnion T).card ≤ N.card * 2 := by
    apply card_biUnion_le_card_mul
    intro i hi
    have hv : v ∈ Q.neighborFinset i :=
      (Q.mem_neighborFinset i v).mpr ((Q.mem_neighborFinset v i).mp hi).symm
    dsimp only [T]
    rw [card_erase_of_mem hv]
    have := hmax i
    omega
  have hcover : (univ : Finset (Fin 13)) ⊆ insert v (N ∪ N.biUnion T) := by
    intro u _
    by_cases hu : u = v
    · exact mem_insert.mpr (Or.inl hu)
    by_cases hadj : Q.Adj v u
    · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl ((Q.mem_neighborFinset v u).mpr hadj))))
    obtain ⟨z, hz, he⟩ := common Q hm (Ne.symm hu) hadj
    have ht : u ∈ T z := mem_erase.mpr ⟨hu, (Q.mem_neighborFinset z u).mpr he.symm⟩
    exact mem_insert.mpr (Or.inr (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨z, (Q.mem_neighborFinset v z).mpr hz, ht⟩))))
  have hcount := card_le_card hcover
  rw [card_univ, Fintype.card_fin] at hcount
  have hadd := card_insert_le v (N ∪ N.biUnion T)
  have htot := card_union_le N (N.biUnion T)
  omega

/-- Order the graph with a maximum-degree vertex last and its neighbors just before it. -/
theorem ordered (Q : SimpleGraph (Fin 13))
    (hm : Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q)
    (hd : ∀ i, (Q.neighborFinset i).card ≤ 5) :
    ∃ k : ℕ, 7 ≤ k ∧ k ≤ 8 ∧ ∃ e : Fin 13 ≃ Fin 13,
      (∀ i : Fin 13, Q.Adj (e 12) (e i) ↔ k ≤ i.val ∧ i.val < 12) ∧
      ∀ i, (Q.neighborFinset i).card ≤ 12-k := by
  obtain ⟨v, _, hv⟩ := exists_max_image univ (fun i => (Q.neighborFinset i).card) univ_nonempty
  let N := Q.neighborFinset v
  have hmax (i : Fin 13) : (Q.neighborFinset i).card ≤ N.card := hv i (mem_univ _)
  have h4 : 4 ≤ N.card := four_le_max Q hm v hmax
  have hvN : v ∉ N := Q.notMem_neighborFinset_self v
  have h5 : N.card ≤ 5 := hd v
  let k := 12 - N.card
  have hk : k ≤ 8 := by omega
  let a (i : Fin 13) : Fin 3 := if i = 12 then 2 else if k ≤ i.val then 1 else 0
  let b (x : Fin 13) : Fin 3 := if x = v then 2 else if x ∈ N then 1 else 0
  have acount (j : Fin 3) :
      ((univ : Finset (Fin 13)).filter (fun i => a i = j)).card =
      (if j = 0 then k else if j = 1 then 12-k else 1) := by
    have count (r : ℕ) (hl : 7 ≤ r) (hr : r ≤ 8) (j : Fin 3) :
        ((univ : Finset (Fin 13)).filter (fun i =>
          (if i = 12 then (2 : Fin 3) else if r ≤ i.val then 1 else 0) = j)).card =
          (if j = 0 then r else if j = 1 then 12-r else 1) := by
      interval_cases r <;> fin_cases j <;> decide
    exact count k (by omega) hk j
  have bc (j : Fin 3) : ((univ : Finset (Fin 13)).filter (fun x => b x = j)).card =
      (if j = 0 then k else if j = 1 then 12-k else 1) := by
    fin_cases j
    · have h : univ.filter (fun x => b x = 0) = univ \ (insert v N) := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 0)).card = k
      rw [h, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hvN,
        card_univ, Fintype.card_fin]
      omega
    · have h : univ.filter (fun x => b x = 1) = N := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 1)).card = 12-k
      rw [h]
      omega
    · have h : univ.filter (fun x => b x = 2) = {v} := by
        ext x
        by_cases hx : x = v <;> by_cases hn : x ∈ N <;> simp [b, hx, hn, hvN]
      change (univ.filter (fun x => b x = 2)).card = 1
      rw [h, card_singleton]
  let E (j : Fin 3) : {i // a i = j} ≃ {x // b x = j} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, acount, bc])
  let e := Equiv.ofFiberEquiv E
  have he (i : Fin 13) : b (e i) = a i := Equiv.ofFiberEquiv_map E i
  have ep : e 12 = v := by
    have h := he 12
    by_contra hn
    by_cases hN : e 12 ∈ N <;> simp [b, a, hn, hN] at h
  refine ⟨k, by omega, hk, e, ?_, fun i => (hmax i).trans (by omega)⟩
  intro i
  rw [ep, ← Q.mem_neighborFinset]
  change e i ∈ N ↔ _
  by_cases hu : i = 12
  · subst i
    simp [ep, hvN]
  have hne : e i ≠ v := fun h => hu (e.injective (h.trans ep.symm))
  have hlt : i.val < 12 := by omega
  have h := he i
  by_cases hN : e i ∈ N <;> by_cases hki : k ≤ i.val <;>
    simp [a, b, hu, hne, hN, hki, hlt] at *

end Four

open Finset SimpleGraph
open scoped Classical

namespace Four

private theorem grow_mem (L : List ℕ) {d : ℕ} (f : Fin d → ℕ)
    (lo : ℕ) (hL : ∀ i, f i ∈ L) (hlo : ∀ i, lo ≤ f i) (hs : Monotone f) :
    List.ofFn f ∈ grow L lo d := by
  induction d generalizing lo with
  | zero => simp [grow]
  | succ d ih =>
    rw [List.ofFn_succ, grow]
    refine List.mem_flatMap.mpr ⟨f 0, List.mem_filter.mpr
      ⟨hL 0, decide_eq_true (hlo 0)⟩, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    apply ih (fun i : Fin d => f i.succ) (f 0)
    · exact fun i => hL i.succ
    · exact fun i => hs (Fin.zero_le i.succ)
    · exact fun i j hij => hs (show i.succ ≤ j.succ from
        Nat.succ_le_succ (show i.val ≤ j.val from hij))

/-- A neighbour of v is adjacent to an outside vertex precisely when
there is no outside vertex adjacent to both. Thus the tags come from a
short list depending only on the unweighted outside graph. -/
theorem options_mem {k m : ℕ} (r : ℕ) (hr : r < 2^k)
    (h : ∀ i : Fin k, r.testBit i.val = true ↔
      ¬∃ j : Fin k, r.testBit j.val = true ∧ m.testBit (i.val * 8 + j.val) = true) :
    r ∈ options k m := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hr, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hz := h ⟨i,List.mem_range.mp hi⟩
  change r.testBit i = true ↔ ¬∃ j : Fin k, r.testBit j.val = true ∧
    m.testBit (i*8+j.val) = true at hz
  have aux : ((List.range k).any fun j => r.testBit j && m.testBit (i*8+j)) = true ↔
      ∃ j : Fin k, r.testBit j.val = true ∧ m.testBit (i*8+j.val) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j,hj,hb⟩
      exact ⟨⟨j,List.mem_range.mp hj⟩,Bool.and_eq_true_iff.mp hb⟩
    · rintro ⟨j,hj⟩
      exact ⟨j.val,List.mem_range.mpr j.isLt,Bool.and_eq_true_iff.mpr hj⟩
  rw [beq_iff_eq]
  rw [← aux] at hz
  exact Bool.eq_iff_iff.mpr (hz.trans (by simp))

theorem incident {k m : ℕ}
    (Q : SimpleGraph (Fin 13))
    (hm : Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q)
    (hd : ∀ i, (Q.neighborFinset i).card ≤ 12-k)
    (v : Fin 13) (B : Fin k → Fin 13) (A : Fin (12-k) → Fin 13)
    (hB : ∀ i, ¬Q.Adj v (B i)) (hA : ∀ i, Q.Adj v (A i))
    (hBi : Function.Injective B)
    (hc : ∀ x, x = v ∨ (∃ i, x = B i) ∨ (∃ j, x = A j))
    (hg : ∀ i j, Q.Adj (B i) (B j) ↔ m.testBit (i.val*8+j.val) = true) :
    ∃ a ∈ grow (choices k m) 0 (12-k), ∃ t : Fin (12-k) ≃ Fin (12-k),
      ∀ i j, Q.Adj (A (t i)) (B j) ↔ (a.getD i.val 0).testBit j.val = true := by
  let r (i : Fin (12-k)) := Nat.ofBits fun j : Fin k => decide (Q.Adj (A i) (B j))
  have hr (i : Fin (12-k)) (j : Fin k) :
      Q.Adj (A i) (B j) ↔ (r i).testBit j.val = true := by
    simp [r, j.isLt]
  have sep (i j) : ¬ Q.Adj (A i) (A j) := fun h =>
    hm.1 _ (is3Clique_triple_iff.mpr ⟨hA i,hA j,h⟩)
  have mem (i) : r i ∈ options k m := by
    refine options_mem _ (Nat.ofBits_lt_two_pow _) ?_
    intro j
    rw [← hr]
    constructor
    · rintro h ⟨l,hl,hjl⟩
      exact hm.1 _ (is3Clique_triple_iff.mpr ⟨h,(hr i l).mpr hl,(hg j l).mpr hjl⟩)
    · intro h
      by_contra hn
      have ne : A i ≠ B j := fun e => hB j (e ▸ hA i)
      obtain ⟨x,hx,hy⟩ := common Q hm ne hn
      rcases hc x with rfl | ⟨l,rfl⟩ | ⟨l,rfl⟩
      · exact hB j hy.symm
      · exact h ⟨l,(hr i l).mp hx,(hg j l).mp hy⟩
      · exact sep i l hx
  have chosen (i) : r i ∈ choices k m := by
    refine List.mem_filter.mpr ⟨mem i, decide_eq_true ?_⟩
    have hne (j) : B j ≠ v := by
      intro hj
      have hsub : (univ : Finset (Fin 13)) ⊆ (univ.image B ∪ univ.image A) := by
        intro x _
        rcases hc x with rfl | ⟨p,rfl⟩ | ⟨p,rfl⟩
        · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨j, mem_univ _, hj⟩))
        · exact mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ _)))
        · exact mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ _)))
      have hc' := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le))
      simp only [card_univ, Fintype.card_fin] at hc'
      have hi := i.isLt
      omega
    let D := (univ : Finset (Fin k)).filter (fun j => (r i).testBit j.val = true)
    have hsub : D.card ≤ ((Q.neighborFinset (A i)).erase v).card := by
      apply card_le_card_of_injOn B _ hBi.injOn
      intro j hj
      exact mem_erase.mpr ⟨hne j, (Q.mem_neighborFinset _ _).mpr ((hr i j).mpr
        (mem_filter.mp hj).2)⟩
    have hv : v ∈ Q.neighborFinset (A i) := (Q.mem_neighborFinset _ _).mpr (hA i).symm
    rw [card_erase_of_mem hv] at hsub
    have hpos := card_pos.mpr ⟨v, hv⟩
    have hmax := hd (A i)
    change D.card < 12-k
    omega
  let t := Tuple.sort r
  let a := List.ofFn (r ∘ t)
  have ha : a ∈ grow (choices k m) 0 (12-k) :=
    grow_mem _ _ _ (fun i => chosen (t i)) (fun _ => Nat.zero_le _) (Tuple.monotone_sort r)
  refine ⟨a, ha, t, ?_⟩
  intro i j
  have hai : a.getD i.val 0 = r (t i) := by
    simp [a, List.getD, i.isLt]
  rw [hai, hr]

end Four

open Finset SimpleGraph
open scoped Classical

namespace Four

/-- Put the outside first, then the neighbours sorted by their tags. -/
theorem assemble {k m : ℕ} (hk : k ≤ 8)
    (Q : SimpleGraph (Fin 13)) (hm : Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q)
    (v : Fin 13) (B : Fin k → Fin 13) (A : Fin (12-k) → Fin 13)
    (hB : ∀ i, ¬Q.Adj v (B i)) (hA : ∀ i, Q.Adj v (A i))
    (hc : ∀ x, x = v ∨ (∃ i, x = B i) ∨ (∃ j, x = A j))
    (hg : ∀ i j, Q.Adj (B i) (B j) ↔ m.testBit (i.val*8+j.val) = true)
    (a : List ℕ) (t : Fin (12-k) ≃ Fin (12-k))
    (hr : ∀ i j, Q.Adj (A (t i)) (B j) ↔ (a.getD i.val 0).testBit j.val = true) :
    ∃ p : Fin 13 ≃ Fin 13, ∀ i j, Q.Adj (p i) (p j) ↔ matrix k m a i j = true := by
  let f (i : Fin 13) : Fin 13 :=
    if hi : i.val = 12 then v
    else if hj : i.val < k then B ⟨i.val,hj⟩ else A (t ⟨i.val-k,by omega⟩)
  have fc : f 12 = v := by simp [f]
  have fb (i : Fin 13) (hi : i.val < k) : f i = B ⟨i.val,hi⟩ := by
    simp only [f, dif_neg (show i.val ≠ 12 by omega), dif_pos hi]
  have fa (i : Fin 13) (hi : k ≤ i.val) (hj : i.val < 12) :
      f i = A (t ⟨i.val-k,by omega⟩) := by
    simp only [f, dif_neg hj.ne, dif_neg (not_lt.mpr hi)]
  have fs : Function.Surjective f := by
    intro x
    rcases hc x with h | ⟨j,h⟩ | ⟨j,h⟩
    · exact ⟨12,fc.trans h.symm⟩
    · exact ⟨⟨j.val,by omega⟩,(fb _ j.isLt).trans h.symm⟩
    · obtain ⟨l,rfl⟩ := t.surjective j
      let i : Fin 13 := ⟨k+l.val,by omega⟩
      have hi : k ≤ i.val := Nat.le_add_right _ _
      have hj : i.val < 12 := by dsimp [i]; omega
      have he : (⟨i.val-k,by omega⟩ : Fin (12-k)) = l := by
        ext; dsimp [i]; omega
      exact ⟨i, by rw [fa i hi hj, he, h]⟩
  have root (i : Fin 13) : Q.Adj v (f i) ↔ k ≤ i.val ∧ i.val < 12 := by
    by_cases hi : i.val = 12
    · rw [show i = 12 by exact Fin.ext hi, fc]
      simp
    by_cases hj : i.val < k
    · rw [fb i hj]
      exact iff_of_false (hB _) (by omega)
    rw [fa i (by omega) (by omega)]
    exact iff_of_true (hA _) (by omega)
  refine ⟨Equiv.ofBijective f fs.bijective_of_finite, ?_⟩
  intro i j
  change Q.Adj (f i) (f j) ↔ _
  unfold matrix
  by_cases hi : i.val = 12
  · rw [if_pos hi, show i = 12 from Fin.ext hi, fc, decide_eq_true_eq, root]
  rw [if_neg hi]
  by_cases hj : j.val = 12
  · rw [if_pos hj, show j = 12 from Fin.ext hj, fc, decide_eq_true_eq, Q.adj_comm, root]
  rw [if_neg hj]
  by_cases hx : i.val < k
  · rw [if_pos hx, fb i hx]
    by_cases hy : j.val < k
    · rw [if_pos hy, fb j hy]
      exact hg _ _
    rw [if_neg hy, fa j (by omega) (by omega), Q.adj_comm]
    exact hr _ _
  rw [if_neg hx, fa i (by omega) (by omega)]
  by_cases hy : j.val < k
  · rw [if_pos hy, fb j hy]
    exact hr _ _
  rw [if_neg hy, fa j (by omega) (by omega)]
  exact iff_of_false (fun h => hm.1 _ (is3Clique_triple_iff.mpr ⟨hA _, hA _, h⟩))
    Bool.false_ne_true

end Four

open Finset SimpleGraph
namespace Four

/- A certificate byte below 13 marks a degree violation. The next
values specify a nonedge without a common neighbour. Byte 255 starts
a 169-bit adjacency matrix and a single tree leaf for that graph. -/
private def leaf (c : ℕ) : Tree :=
  if c%4 = 0 then .H (c >>> 2)
  else if c%4 = 1 then .A (c >>> 2)
  else .D ((c >>> 2)%256) (c >>> 10)

private def audit (k m : ℕ) (a : List ℕ) (z : ℕ) : Bool :=
  let F := matrix k m a
  let c := z%256
  if c < 13 then
    decide (12-k < ((univ : Finset (Fin 13)).filter fun i => F (Fin.ofNat 13 c) i = true).card)
  else if c < 255 then
    let i := Fin.ofNat 13 ((c-13)/13)
    let j := Fin.ofNat 13 (c-13)
    decide (i ≠ j ∧ F i j = false ∧ ∀ x, ¬(F i x = true ∧ F j x = true))
  else
    let b := (z >>> 8) % (2^169)
    decide (∀ i j, F i j = true → b.testBit (i.val*13+j.val) = true) &&
      verify M 73 b 0 (leaf ((z >>> 177) % (2^63)))

private def scan (k m : ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | a :: l, z => audit k m a z && scan k m l (z >>> (if z%256 = 255 then 240 else 8))

private theorem scanned {k m z : ℕ} {a : List ℕ} {l : List (List ℕ)}
    (h : scan k m l z = true) (ha : a ∈ l) : ∃ c, audit k m a c = true := by
  induction l generalizing z with
  | nil => simp at ha
  | cons b t ih =>
    simp only [scan, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨_,h.1⟩
    · exact ih h.2 ht

private def runRow (k m z : ℕ) : Bool :=
  scan k m (grow (choices k m) 0 (12-k)) z

private def evidence (k : ℕ) : List ℕ :=
  if k = 7 then
    [0x0,
    0x4050505050304060606060406060604060604060206060606030606060606060606060206060603060606060602060603060602060302020405050505041c1c1c041c1c041c041c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c04050505041c1c041c041c1c1c1c1c1c1c1c1c1c040505041c041c1c1c1c0405041c0105050505031c1c1c1c1c1c1c1c1c1c1c1c1c031c1c1c1c1c1c1c1c031c1c1c1c031c03050505051c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c0505051c1c1c1c1c1c1c05051c1c01050505031c1c1c1c1c1c1c1c031c1c1c1c031c030505051c1c1c1c1c1c1c05051c1c010505031c1c1c1c031c0305051c1c0105031c030101041d1d1d1d041d1d1d041d1d041d021d1d1d1d1d1d1d1d1d021d1d1d1d1d021d1d0202041d1d1d041d1d041d041d1d1d1d1d1d1d1d1d1d041d1d041d041d1d1d1d041d041d012a2a2a2a2a2a2a2a2a2a000003a85cad3538f80838c1c609b02b80bb809a08c881880a80380f80ff3dcc5601ab09215cf80838c1a609b02b80bb809a088883880a80380f80ff4645cbd6012309a95cf80838c15609b02b80bb809208c881881a80380f80ff4646000003a909c206d8f80838c13609b02b80bb8092088883881a80380f80ff4646462a2a2a2a2a2a55c3ce00a291b15cf80838c13606702b80bb009608a882881280780f80ff4754472a2a2a47012a2a2a2a2a2a000003add4e83bf0f80838c13605702b80bb0096088883881280780f80ff4646462a2a2a47012a2a2a460101041d1d1d041d1d041d021d1d1d1d1d021d1d0202041d1d041d041d1d1d1d041d041d012a2a2a2a2a2a000003b2ec758978f80838c13605701780bb0094089883081680780f80ff4646462a2a2a47012a2a2a460101041d1d041d021d1d0202041d041d012a2a2a460101041d02020101011e1e1e1e031e1e1e1e1e1e1e1e1e021e1e1e031e1e1e1e1e021e1e031e1e021e0302022b2b2b2b393d4c5e022b09195cf80838c1a60ab033807b809a08b082480a80380f80ff000003a861bef7c8f80834c1a60ab033807b809a083086480a80380f80ff39000003a8b8492bd8f80834c1560ab033807b8092087084481a80380f80ff392b2b2b3945d3ce011b0a295cf80834c15609b033807b8092085085481a80380f80ff392b2b392b2b2b2b39000003ad836f60f0f80834c156067033807b0096087084481280780f80ff392b2b392b2b2b392b011e1e1e031e1e1e1e1e1e1e1e031e1e1e1e031e032b2b2b3a55cbc6009a92315cf80834c15606702b807b0096086084c81280780f80ff3a2b2b542b2b2b3a2b011e1e031e1e1e1e031e032b2b3a2b011e031e0301011f1f1f1f1f1f1f1f1f021f1f1f1f1f021f1f02022d2d2d395d4bc600921ab15cf80834c156067017807b0094087084481680780f80ff39394739392d2d3939012d2d2d3a463a5d4c3e0091a2b15cf80838c136057017807b0094089083481680780f80ff4646462d2d3a47012d2d3a4601011f1f1f1f1f021f1f02022d2d3939012d2d3a4601011f1f02020101011e1e1e031e1e1e1e1e021e1e031e1e021e0302022b2b2b39000003b7b28a6580f80834c15606700f807b0094086084c81680780f80ff392b2b392b2b2b392b011e1e031e1e1e1e031e032b2b3a2b011e031e0301011f1f1f1f1f021f1f02022d2d3939012d2d3a4601011f1f02020101011e1e031e1e021e0302022b2b392b011e031e0301011f1f02020101011e03020201010101,
    0x405050505030406060606040606060406060406020606060603060606060606060606020606060306060606060206060306060206030202040505050504060606040606040604060606060606060606060606060606060606060604050505040f0f040f040f0f0f0f0f0f0f0f0f0f040505040f040f0f0f0f0405040f000505050503060606060606060606060606060306060606060606060306060606030603050505050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0505050f0f0f0f0f0f0f05050f0f00050505030f0f0f0f0f0f0f0f030f0f0f0f030f030505050f0f0f0f0f0f0f05050f0f000505030f0f0f0f030f0305050f0f0005030f030000040606060604060606040606040602060606060606060606020606060606020606020204101010041010041004101010101010101010100410100410041010101004100410002a2a2a2a2a2a2a2a2a2a000000000000607af8083841c209902b80bb80da08c881880a803801c0ff0000004bd257d078f8083841a209902b80bb80da088883880a803801c0ff460000004bd53c5980f80838415209902b80bb80d208c881881a803801c0ff4646000000000000319af80838413209902b80bb80d2088883881a803801c0ff4646462a2a2a2a2a2a0000004bd53cc2f8f80838413206702b80bb00d608a8828812807803c0ff4754472a2a2a47002a2a2a2a2a2a0000004bd53cc2f8f80838413205702b80bb00d60888838812807803c0ff4646462a2a2a47002a2a2a46000004101010041010041002101010101002101002020410100410041010101004100410002a2a2a2a2a2a0000004bd53cc2f8f80838413205701780bb00d40898830816807803c0ff4646462a2a2a47002a2a2a4600000410100410021010020204100410002a2a2a4600000410020200000006060606030606060606060606060206060603060606060602060603060602060302022b2b2b2b390000004bd02a8fe8f8083841a20a9033807b80da08b082480a803801c0ff00000000000060baf8083441a20a9033807b80da083086480a803801c0ff39000000000000315af8083441520a9033807b80d2087084481a803801c0ff392b2b2b390000004bd02b0068f808344152099033807b80d2085085481a803801c0ff392b2b392b2b2b2b390000004bd02b0068f808344152067033807b00d60870844812807803c0ff392b2b392b2b2b392b0011111103111111111111111103111111110311032b2b2b3a0000004bd02b0068f80834415206702b807b00d6086084c812807803c0ff3a2b2b542b2b2b3a2b00111103111111110311032b2b3a2b0011031103000012121212121212121202121212121202121202022d2d2d390000004bd02b0068f808344152067017807b00d40870844816807803c0ff39394739392d2d3939002d2d2d3a463a0000004bd53cc2f8f808384132057017807b00d40890834816807803c0ff4646462d2d3a47002d2d3a460000121212121202121202022d2d3939002d2d3a4600001212020200000011111103111111111102111103111102110302022b2b2b390000004bd02b0068f80834415206700f807b00d4086084c816807803c0ff392b2b392b2b2b392b00111103111111110311032b2b3a2b00110311030000121212121202121202022d2d3939002d2d3a46000012120202000000111103111102110302022b2b392b00110311030000121202020000001103020200000000,
    0x404050503030404050503040406060404060202020405050303040505030406060406020505030305050310101005030305031001010101040405050304040606040406020202040505030410100410020505031010100503100104041010040410020202041010041002101010100404100202020410021000000000000405050303040606030406060406020505030311110311111105030311031101010101041c1c03041c1c041c021c1c031c1c1c1c031c01041c1c041c021c1c1c1c000000000011110303111103111111110303110311010101011c1c031c1c1c1c031c0100000000001103031103110101010100000000000000000000000405050503040606060406060202020505050310101010100205050310101001010101041010100410100202021010101010021010100104101002020210100210000000000011111103111111111102111103111111010101011f1f1f1f1f022d2d3a010000000000111103111111010101010000000000000000000000101010101010100202021010101010020101010110101002020210100201000000000011111111110201010101000000000000000000000010101002020201010101000000000000000000000000000000000000,
    0x40406060202040406060204040f0f04040f040400040606020204000000000000607af8083841c2099033807b80da18d0c1580ac03801c0ff000000000000319af808384132099033807b80d21890c3581ac03801c0ff02043aa4c63519085804f808384132067033807b00d618b0c25812c07803c0ff47044700111102022d49943e35aa085004f80838413206700f807b00d418a0c2d816c07803c0ff022d47001102022d020002020000,
    0x3050606040203060606020306060203060203020203050606040306060603060603060303050f0f030f0f030f0303050f030f0303050300050606040206060602060602060202052a2a04470000004bd02b0068f80834415209902b80bb80d2284a85881a803801c0ff54475447052a2a475447052a4700101004021010021002022a2a044754472a2a47001004021002022a04470004020200000306060602030606020306020302020311111103111103110303111103110303110300121212021212021202022d0000004bd02b0068f808344152057017807b00d42852854816807803c0ff3a4754472d3a47001212021202022d3a4700120202000003111102031102030202031111031103031103001212021202022d3a47001202020000031102030202031103001202020000030202000000,
    0x40404040401040404040106060601060601030101040404040404040404060606060603040404040404040e0e0e04040404040e0404040004040404040506060606060606060304040404050e0e0e0e0e040404050e0e0404050005050e0e050e0e0e0e0e05050e050e0e0505050005050e050e0e050505000202020000040404040104040401060601060101040404040404041010100404040404100404040004040404101010101010040404101010040410000510101010100510100005101000000404040104040110010104040404041004040400040404101010040410001010100000040401040101040404000404100000040101000000040404040106060601060601030101040404041e2c2c1e2c030404041e2c1e04041e0005111111111111111103053a3a1e541e053a1e00051111111111053a1e000202020000040404011212011201010404042c2c2c04042c00203a3a63a32cd408195854f80838412a04b013807b01541490c2580b40b403c0ff5454203a5400203a54000004040112010104042c00203a540000040101000000111111011111010301011e2c2c1e2c031e2c1e001111111111031e3a1e000202020000121201120101202c2c00203a5400001201010000001111010301011e2c0300020202000012010100000002010100000000,
    0x40406060303040506060305050e0e05050e020202040406060304000003a85ebae168f80838c1c6093025809b819a14c8c11805401c0f80ff000003a85ec10868f80838c126093025809b81921488c31805401c0f80ff0000000000007892f80824c126093025809b81821408c71805401c0f80ff05000003a8aa6eb648f80838c12604b025809b01961488c2180d401c0f80ff0000000000007892f80824c12604b025809b01861408c6180d401c0f80ff050000000000007892f80824c09604b025809a018e1408c4181d401c0f80ff0204040f0f04000003ad6ab863c8f80838c12604b013809b01941498c21809403c0f80ff0000000000006d22f80824c12604b013809b01841418c61809403c0f80ff100000000000003e42f80824c09604b013809a018c1418c41819403c0f80ff1004040f040000000000005d22f80824c096027013809a01881438c41811407c0f80ff10010101010406060303051e1e03051e11020202042c2c033a605b891a2b54c16cf80838c12604b013807b01941490c2580b403c0f80ff000003b7b5f98fd8f80824c12604b013807b01841410c6580b403c0f80ff3a000003b801a73db8f80824c09604b013807a018c1410c4581b403c0f80ff02042c123a000003bcc1f0eb38f80824c096027013807a01881430c45813407c0f80ff13010101011e1e03031e1e030202022c2c033a000003b7b5402b60f80824c09602700f807a01881420c4d817407c0f80ff02010101011e0303020202010101010101010101,
    0x50506060603050506060605051d1d05051d050501,
    0x40406060303040406060304040606040410040400040506060304050606040510040500050506060505100505000505100505000202000004040606030404060604041004040004060606041010041000051010051000051000000404060604041004040004101004100010100000040410040400041000000101000000040606030304060603041e1e041e0005060603051e1e051e00051111051e000202000004060603042c2c042c003a000003d64fd147c8f80838412204b013807b01d41490c2580b403c03c0ff000003a36e166148f80824412204b013807b01c41410c6580b403c03c0ff3a603b1a2894c55814f8082440c604b013807a01cc1450c4580b403c07c0ff003a000002fb4ec645b0f80824409604b013807a01cc1410c4581b403c07c0ff0000041212042c003a000002aeed7f8d30f808244096027013807a01c81430c45813407c07c0ff00000101000000060603031e1e031e1e001111031e1e00020200001212032c2c003a1e10843b4d2a595cf80824409602700f807a01c81420c4d817407c07c0ff000001010000001103031e0300020200000101000000010100000000,
    0x404050603030405050603050505060505050202020404060603040506060505000000000000389af808244122049024809b01c61608c6180d401c00e0ff05050204040606040000004bf5d31e38f808384122049013809b01d41698c21809403c01e0ff000000000000709af808244122049013809b01c41618c61809403c01e0ff05000000000000709af808244092049013809a01cc1618c41819403c01e0ff0504042c040000000000005d22f808244092027013809a01c81638c41811407c03e0ff3a0000000004050603030505060305051102020204060603050000004bf5d31e38f808384122049013807b01d41690c2580b403c01e0ff000000000000709af808244122049013807b01c41610c6580b403c01e0ff05000000000000709af808244092049013807a01cc1610c4581b403c01e0ff02042c2c3a000002aeed7f8d30f808244092027013807a01c81630c45813407c03e0ff3a00000000050603030511030202022c2c033a000003b96706b958f80824409202700f807a01c81620c4d817407c03e0ff0200000000110303020202000000000000000000,
    0x50506060603050506060605050606050510050500,
    0x5050506030305050506030505050605050501010105050603030505060305051d05050105060303051d03051d051d03031d031d0000000005050604030505060405051d02020105060403051d04051d021d04031d041d0000000005060404051d040202021d04041d0402000000001d040402020200000000000000000005050603030505060305052b01010105060303052b03052b012b03032b032b000000000506060305000003a67323fb98f80830416204d015805b01d4325222520d205a01e0ff00000347b79c8190f8082c416204d015805b01c432d226520d205a01e0ff05000002fb57155578f8082c409a04d015805a01cc329224521d20da01e0ff01000003d031c48e50f808304182033015805b01d83232215205201a03e0ff000003aaf1e9b678f808304162033015805b01d03272235205201a03e0ff03000003d64be25508f80830409a033015805a01d83232215215209a03e0ff000003cfae132800f8082c409a033015805a01c832b2255215209a03e0ff67000000000000000000007852f80830418202b015805b01d8323220520d201a03e0ff000003aaf1e9b678f80830416202b015805b01d0327222520d201a03e0ff04000003b4838e3fa0f80830409a02b015805a01d8323220521d209a03e0ff000002aeed7f8628f8082c409a02b015805a01c832b224521d209a03e0ff0200000000000000000005060303052b030101012b03032b0301000000000000000000006ca2f80830418202b00b805b01d8322220d209203a03e0ff000003afb7f7faf8f80830416202b00b805b01d0326222d209203a03e0ff03000003b9499c8420f80830409a02b00b805a01d8322220d21920ba03e0ff000002628c31cda8f8082c409a02b00b805a01c832a224d21920ba03e0ff010000000000000000002b030301010100000000000000000000000000000005050606030505060605051d01010105060603051d1d051d011d1d031d1d1d0000000005060604051d1d0202011d1d041d1d02000000001d1d0402020200000000000000000005060603052b2b0101012b2b032b2b0100000000000003c6fc8eed30f80830418202b00b803b01d8322220920b203a03e0ff000003d6508a9f20f80830416202b00b803b01d0326222920b203a03e0ff5a000003b4838e3f98f80830409a02b00b803a01d8322220921b20ba03e0ff000003c66d9e2c70f8082c409a02b00b803a01c832a224921b20ba03e0ff010000000000000000002b2b0301010100000000000000000000000000000005060606051d1d0101011d1d1d1d1d01000000001d1d1d0202010000000000000000002b2b2b0101010000000000000000000000000000001d1d1d01010100000000000000000000000000000000000000000000,
    0x5050503030305050503030505050301010101010105050303030505030305050301010105030303050303050301030303030303000000000505060303050506030101010101010506030305000003c74e1e7250f80830416204d019803b01d4325262930b605b01e0ff030101010000000000007832f808304182033019803b01d83232619303601b03e0ff0303000003c66f10da30f80830409a033019803a01d83232619313609b03e0ff030100000000050606030101010101010000000000006cc2f808304182033007803b01d83222611307603b03e0ff000002628beb97e0f808304162033007803b01d03262631307603b03e0ff0301010100000000010101010101000000000000000000,
    0x0,
    0x50506060402050506060405051c1c05051c0303010506060402052a2a04052a2a052a01101004022a2a042a2a011004022a0401040201010506060602051e1e1e051e1e0303011f1f1f022d43d4e02b1a5891fcf80830c156057017807b0294285281681680780f80ff542d54011f1f022d54011f020101111e1e02111e1e0303011f1f022d54011f020101111e020303011f0201010302010101,
    0x4040406020204040506020405050605050501010104040406020404060604054005050104040406040440044005040404040404000000000404060202040506020505110101010404060204000003b16b373408f808384112045011807b02d41a90e07812c05a01e0ff000003b16b373408f808224112045011807b02c41a10e07832c05a01e0ff05000003b170a53f98f80822408a045011807a02cc1a10e07822c0da01e0ff0104041f04000003b1c2178478f80822408a023011807a02c81a30e07822c09a03e0ff2d0000000004060202051102010101041f022d61081c3b2a4d595cf80822408a02300f807a02c81a20e0f826c0ba03e0ff0100000000030202010101000000000000000000,
    0x5050606040205050606040505060605050f030300050606040205060604052a2a052a00060604022a2a042a2a001204022a040004020000050606060205060606051111030300060606022d0000004bd02b0068f808304152057017807b02d42852816816807803c0ff542d54001212022d540012020000060606021111110303001212022d540012020000111102030300120200000302000000,
    0x50505040202050505040205050504030303010101050504020205050402050504030301050402020504020504030402020402040000000005050604020505060403030301010105060402051c040303011c04021c040300000000050606040303030101011c1c04030301000000000303030101010000000000000000000505060202050506020505000002aecb13af20f8082a415205502a803b02c62ac2a1aa32a07a00e0ff0101010506020205000003a66e123908f808304152055015803b02d42a52a12a16a05a01e0ff0205000003ccb1533fa8f8082a40aa055015803a02cc2a92a32a26a0da01e0ff01400202000002aeef42c488f8083040aa02b015803a02d82a32a22a0ea09a03e0ff0267000000000506060205000003a66e123908f80830415205500b803b02d42a42a1aa12a07a01e0ff000003cc142d2048f8082a415205500b803b02c42ac2a1aa32a07a01e0ff010101000003c71098dae0f80830418202b00b803b02d82a22a0aa0aa03a03e0ff000003b47e0d4078f80830415202b00b803b02d02a62a0aa1aa03a03e0ff02000003b949965618f8083040aa02b00b803a02d82a22a2aa0aa0ba03e0ff000003cb33acda68f8082a40aa02b00b803a02c82aa2a2aa2aa0ba03e0ff01000000004d000002aeefa5ac08f80830415201700b803b02d02a42a1aa12a07a03e0ff5a0101010000000000000000000506020205000003a66e123908f808304152055007803b02d42a42a12a16a07a01e0ff02010101400202000003b949965618f8083040aa02b007803a02d82a22a22a0ea0ba03e0ff0201000000004d000003b47e0cd700f808304152017007803b02d02a42a12a16a07a03e0ff02010101000000000000000000400202010101000000000000000000000000000000,
    0x50606060604,
    0x50506060404050506060405050f0f05050f03030305060604040533ac4dd6082191d4f80831c18e0a702b80bb831a282a80a80381f00f80ff3423dd4e082919d4f80831c14e0a702b80bb8312286a80a80381f00f80ff04053ad4c5e0831a1084f80831c14e05702b80bb0316284a81a80381f00f80ff3cc25d608329900cf80829c14e05702b80bb030628ca81a80381f00f80ff053ad9d4c608231064f80829c0ae05702b80ba030e288a83a80381f00f80ff03101004044c3add608321180cf80831c18e05701780bb031c281a81280781f00f80ff4a5c3d6083129884f80831c14e05701780bb0314285a81280781f00f80ff045c3ad4e08192300cf80831c0ae05701780ba031c281a83280781f00f80ff5d4a43e0811ab00cf80829c0ae05701780ba030c289a83280781f00f80ff1310040452594c3e082b1864f80831c0ae02f01780ba0318283a82280f81f00f80ff0413020202020506060604052bb4c5d6081a11d4f80831c18e0a702b807b831a282280e80381f00f80ff3b454de082a19084f80831c14e0a702b807b8312286280e80381f00f80ff3b425d4e081a9064f80829c14e0a702b807b830228e280e80381f00f80ff052d1bdcc6083121d4f80831c14e05702b807b0316284281e80381f00f80ff3dd1cc6082b2100cf80829c14e05702b807b030628c281e80381f00f80ff0303033b42dd4e08121864f80831c18e0c7017807b831c281280680781f00f80ff3b45d4e082291884f80831c18e0a7017807b8318283280680781f00f80ff23b5c54e081299d4f80831c14e0a7017807b8310287280680781f00f80ff0442bdd4e081b12084f80831c18e057017807b031c281281680781f00f80ff5d4c3e0811a2b154f80831c14e057017807b0314285281680781f00f80ff4a3dd4608131a884f80829c14e057017807b030428d281680781f00f80ff1c2dbd4e081321d4f80831c0ae057017807a031c281283680781f00f80ff59c54be0812a3084f80829c0ae057017807a030c289283680781f00f80ff033dd14c608232980cf80831c18e02f017807b0318283280680f81f00f80ff2593d4c60831a9d4f80831c14e02f017807b0310287280680f81f00f80ff045954c3e081a2b084f80831c0ae02f017807a0318283282680f81f00f80ff1525bcc6081b29d4f80829c0ae02f017807a030828b282680f81f00f80ff1302020202114c3b5d608299200cf80831c18e0a700f807b8318282280e80781f00f80ff5c3b54e08211a80cf80831c14e0a700f807b8310286280e80781f00f80ff121151dc3ce082932084f80831c14e05700f807b0314284281e80781f00f80ff4dd1c3e08123280cf80829c14e05700f807b030428c281e80781f00f80ff0303034dd143e081ab200cf80831c18e02f00f807b0318282280e80f81f00f80ff59543ce0821b2884f80831c14e02f00f807b0310286280e80f81f00f80ff121d94d43e082a31d4f80831c0ae02f00f807a0318282282e80f81f00f80ff159d4c3e0822b1d4f80829c0ae02f00f807a030828a282e80f81f00f80ff03020202021151d94c3e0832a064f80831c14e01f00f807b0310284281e80f81f00f80ff12030303020202020202020202,
    0x105050505000105050505010606060106060104010505050500060606060606060404040606060006060604040406060004040404000400010505050501050505010606010601050505050606060606040606060606040606040401050505010505010f010505050f0f0f0f0f0f0f01050501050105050f0f01030103010505050500050505050606060606040505050006060606060406060006060406000400050505050505050f0f0f0505050f0f0f0f0f0f0f05050505050f05050f0f0303030303050505000505050f0f0f0505000f0f0f0f000f0005050505050f05050f0f030303030305050005050f05000f000303030303030003000300010505050501060606010606010401060606060606060404040606060404040404040401050505010f0f010f010f0f0f0f0f040f0f0404010505010f010f0f0f0f0105010f01050505050f0f0f0f0f040f0f0f0f0f040f0f04040505050f0f0f0f0f0f0f05050f0f030505050f0f0f0f0f0f0f05050f0f0305050f0f0303010f0f0f010f0f0104010f0f0f04040404040404010f0f010f010f0f0404010f010f010f0f0f0f0f040f0f04040f0f0f0f0f0f0f0f0f0f0f010f0f01040104040404010f0104010f0f04040f0f010201020102010505050500060606060606060404040606060006060604040406060004040404000400050505051010101010041010101010041010040405050510101010101010050510100305050500131c1c131c041c1c001c1c041c000400050505131c131c1c1c1c0505131c03050500131c131c001c000505131c030500130003001010101010101004040410101004040404040404101010101004101004041010101010131d1d131d041d1d04041320132013131d131d1313101010040404040404041010040410131d04041313020202020202021010100010101004040410100004040404000400101010101004101004041010101010131c00131c041c000400131c131c13130013001300101010040404040404041010040410131d0404131302020202020202101000040404040004001010040410130004001300020202020202020200020002000200010505050501060606010606010601060606060606060606040606060606040606040401050505010f0f010f010f0f0f0f0f0f0f0f0f0f010505010f010f0f0f0f0103010301050505050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0505050f0f0f0f0f0f0f03030303030505050f0f0f0f0f0f0f0303030303030303030303010f0f0f010f0f010f010f0f0f0f0f040f0f0404010f0f010f010f0f0f0f010f010f010f0f0f0f0f0f0f0f0f0f0f0f0f0f030f0f0f0f0303010f0f010f010f0f0404010f010f010f0f0f0f0f0f010201020102011010101010101010100410101010100410100404101010101010101010101010101003131e1e131f131e1e1f1e131e131e03131e131e0303101010101004101004041010101010131f131f131302020202020202101010101004101004041010101010131e131e1313020202020202020202020202020202010f0f0f010f0f010f010f0f0f0f0f0f0f0f0f0f010f0f010f010f0f0f0f01030103010f0f0f0f0f0f0f0f0f0f0303030303030303030303010f0f010f010f0f0f0f010f010f010f0f0f0f030301020102010201101010101010101010101010101003131e131e0303020202020202020202020202020202010f0f010f010f0f0f0f0103010301030303030303010201020102010202020202020202010201020102010201050505050006060606060606060604060606000606060606040606000606040600040005050505111111111111121c1c121c12121c1212050505111111121c12120303030303050505001111111111111c1c001c1c1c1c001c000505051111111c1c1c1c03030303030505001111111c001c00030303030303000300030011111111111111111104121d1d121d04121d04041111111111111220121211111112031111111111111d1d1d1d11111120031111111d0303111111111104121d040411111112111111111d111102020202020202121c1c00121c1c121c04121c00121c0412000400121c1c121c12121c1212121c121203131c00131c131c001c00131c131c03130013000300121d1d121d04121d04041220121212131d131d131302020202020202121c00121c0412000400121c12121213001300130002020202020202020002000200020011111111111111111111121e1e121f12121e1212111111111111121e121203030303031111111111111e1e1f1e0303030303030303030303111111111111121f121211111112031111111f030302020202020202121e1e121f12121e1212121e121203131e131e0303020202020202020202020202020202111111111111121e1212030303030303030303030302020202020202020202020202020202020202020202020211111100111111111111121c00121c1212001200111111111111121c121203030303031111001111111c001c000303030303030003000300111111111111121d121211111112031111111d030302020202020202121c00121c1212001200121c121203130013000300020202020202020200020002000200111111111111121e1212030303030303030303030302020202020202020202020202020202020202020202020211110011111112001200030303030303000300030002020202020202020002000200020002020202020202020202000200020002000200,
    0x4040406010104040406010404040604040404040004040601010404060104040000000000007862f80821410a063031807b03461c30e07803c19603c0ff0404000406010104000003da78c5c790f80838410a06300f807b03541ca0e0f807c0b603c0ff01046082a1943b54d87cf8082140c606300f807a034c1c60e0f807c13607c0ff0002010102010001010000,
    0x5050506040105050506040505050605050503030005050604010505060405051d05050005060401051d04051d001204011d0400020100000505060601050506060505110303000506060105000003a3c9b645c8f80830414a053017807b03542c5281680780b403c0ff000003a3c9b645c8f80829414a053017807b03442cd281680781b403c0ff05000003a88f742d50f8082940a6053017807a034c2c92836807813407c0ff001212012020e103cc351ad9f4f8082940a602f017807a03482cb282680f817407c0ff0002010000050606010511110303001212012018610cc3ada351f4f8082940a602f00f807a03482ca282e80f817407c0ff0002010000111101030300020100000201000000,
    0x1050506040401050506040105050601050501050005050604040505060405051c05050005060404051c04051c000e04041c0400020200000105060604010506060105110105000506060405000000e49712e588f80831414204701d807b0354385220f007815203c0ff20052000121204472000020200000106060601111101110012121247200002020000011111011100020200000102000000,
    0x4040404040004040404040505060605050f020202040404040004040404050f0f050f02040404000404040f0f0f04040004040f01000100040404040005060606051e1e0202020404040013000000e4b751f058f808384146059013807b039406d0c1680b403c05a0ff461346020404001346130100010006060600111e1e020202132c0013460201000100111e00020202010001000100010000,
    0x40404010101,
    0x50606060604,
    0x5050606040405050606040505060605050f03030105060604040506060405000003a85f9290b8f80830c14605702b80bb0396284a81a80380780f80ff000003a85f9290b8f80828c14605702b80bb038628ca81a80380780f80ff052b9e00d4c35a1084f80828c0ae05702b80ba038e288a83a80380f80f80ff0106060404000003a85f9290b8f80830c18605701780bb039c281a81280780780f80ff000003a85f9290b8f80830c14605701780bb0394285a81280780780f80ff04000003adefba6a28f80830c0ae05701780ba039c281a83280780f80f80ff000003b307474e30f80828c0ae05701780ba038c289a83280780f80f80ff01100404251600cc3b5a9884f80830c0ae02f01780ba0398283a82280f80f80f80ff040102020101050606060405060606051e1e03030106060604000003a85f9290b8f80830c186057017807b039c281281680780780f80ff000003a85f9290b8f80830c146057017807b0394285281680780780f80ff000003a85f9290b8f80828c146057017807b038428d281680780780f80ff000003adefba6a28f80830c0ae057017807a039c281283680780f80f80ff1c0bd4e05a93210cf80828c0ae057017807a038c289283680780f80f80ff011f1f04150bcc605a1b290cf80830c0ae02f017807a0398283282680f80f80f80ff000003b30747b7b0f80828c0ae02f017807a038828b282680f80f80f80ff010202010106060606111e1e0303011f1f121c90e0543adb2074f80830c0ae02f00f807a0398282282e80f80f80f80ff1518e04c3a5b2874f80828c0ae02f00f807a038828a282e80f80f80f80ff0102020101111e12030301020201010202010101,
    0x5050506040405050506040505050605050503030305050604040505060405050000000000007832f80828c14605302980bb03862cca81a803801c0f80ff05050305060404050000009833807c28f80830c14605301780bb03942c5a812807803c0f80ff04052e043a31d490d804f80828c0a605301780ba038c2c9a832807803c0f80ff05100404260290cc3b55980cf80830c0a602f01780ba03982c3a82280f807c0f80ff04130101010105050606040505060605050000000000007832f80828c146053029807b03862cc281e803801c0f80ff03030305060604050000009833807c28f80830c146053017807b03942c52816807803c0f80ff000003479e6c53c8f80828c146053017807b03842cd2816807803c0f80ff05000002fb42e39b48f80828c0a6053017807a038c2c92836807803c0f80ff0333ae04c10a5d187cf80830c18602f017807b03982c3280680f807c0f80ff000003d3d0dfce48f80830c14602f017807b03902c7280680f807c0f80ff04000003d637b15fb8f80830c0a602f017807a03982c3282680f807c0f80ff210e03cc531da9e4f80828c0a602f017807a03882cb282680f807c0f80ff130101010105060606050000009833807c28f80830c14605300f807b03942c4281e807803c0f80ff360439aa5d10c804f80828c14605300f807b03842cc281e807803c0f80ff0303032cb6043909dd207cf80830c18602f00f807b03982c2280e80f807c0f80ff000003d631f28cc8f80830c14602f00f807b03902c6280e80f807c0f80ff12000003d422af2818f80830c0a602f00f807a03982c2282e80f807c0f80ff190e04c3daa531e4f80828c0a602f00f807a03882ca282e80f807c0f80ff0301010101111e0310cc3ad5a00cf80830c14601f00f807b03902c4281e80f807c0f80ff12030303010101010101010101,
    0x40405050202040405050204042e3219438854da1cf8083840b2059013809a03dc0698c32819403c01e0ff4604044600000004050502020406000002fb42e331c8f8083840b2059013807a03dc0690c3681b403c01e0ff0204000002aee7be1e40f8083840b2027013807a03d806b0c26813407c03e0ff46000000060602020661908343aa5cd1e4f8083840b202700f807a03d806a0c2e817407c03e0ff0200000006020200000000000000,
    0x404040501010404040501040404050404040000000404050101040405010404670000000405010104000003da78c5c790f80838408a02300f807a03d81aa0e0f807c0ba03e0ff0100000002010100000000000000,
    0x40404040400040404040004040400010100010000,
    0x40404040000040404000004040000010000000000,
    0x40404000000,
    0x50606060604,
    0x5050504040405050504040505050405050502020205050404040505040405050405050205040404050404050405040404040404000000000505060404050506040505060202020506040405060405000003ccb1533fb0f8082840b2059013807a03cc2692c3681b403c01e0ff02060404000002aee7be1e40f8083040b2027013807a03d82632c26813407c03e0ff04670000000005060604050606020202060604000003d422aebe98f8083040b202700f807a03d82622c2e817407c03e0ff000003cfae139180f8082840b202700f807a03c826a2c2e817407c03e0ff0200000000060606020202000000000000000000,
    0x505060604040505060604050506060505060303000506060404050606040506060532be18854c2591d4f8082840ae05702b80ba03ce288a83a80380f807c0ff0006060404060604000003adf010ee98f8083040ae05701780ba03dc281a83280780f807c0ff000003b3079dd2a0f8082840ae05701780ba03cc289a83280780f807c0ff0006040432561084c3ad99d4f8083040ae02f01780ba03d8283a82280f80f807c0ff04000202000005060606040506060605060603030006060604060606000003adf010ee98f8083040ae057017807a03dc281283680780f807c0ff3643d49882295874f8082840ae057017807a03cc289283680780f807c0ff000606043653cc1082a1d874f8083040ae02f017807a03d8283282680f80f807c0ff000003b3079e3c20f8082840ae02f017807a03c828b282680f80f807c0ff0002020000060606060606060303000606063649d143882a586cf8083040ae02f00f807a03d8282282e80f80f807c0ff365149c38822d86cf8082840ae02f00f807a03c828a282e80f80f807c0ff0002020000060606030300020200000202000000,
    0x50505060404050505060405050506050505030300050506040405050604050506050500050604040506040500000098367e2788f8082840a605301780ba03cc2c9a832807803c07c0ff00060404362a010cc3d1d9d4f8083040a602f01780ba03d82c3a82280f807c07c0ff040001010000050506060405050606050506030300050606040506060500000098367e2788f8082840a6053017807a03cc2c92836807803c07c0ff00060604000003d637b15fb8f8083040a602f017807a03d82c3282680f807c07c0ff000003b4cfdc6120f8082840a602f017807a03c82cb282680f807c07c0ff000101000005060606050606030300060606000003d422af2818f8083040a602f00f807a03d82c2282e80f807c07c0ff631810cc3a2d5874f8082840a602f00f807a03c82ca282e80f807c07c0ff0001010000060606030300010100000101000000,
    0x50505050404050505050405050505050505030303050505040405050504050505050503050504040505040505050504040504050000000005050506040505050605050503030305050604050506050503050604056322bcc1081d59d4f8082840a202f017807a03c82eb282680f807c03e0ff05000000000505060605050603030305060605629b4c390825d1d4f8082840a202f00f807a03c82ea282e80f807c03e0ff0300000000050606030303000000000000000000,
    0x305050505020305050505030606060306060306010505050502060606060606060606010606060206060606060106060206060106020101030505050503050505030606030603050505050606060606060606060606060606060603050505030505030e030505050e0e0e0e0e0e0e03050503050305050e0e03050305000505050502050505050606060606060505050206060606060606060206060606020602050505050505050e0e0e0505050e0e0e0e0e0e0e05050505050e05050e0e0505050500050505020505050e0e0e0505020e0e0e0e020e0205050505050e05050e0e050505050005050205050e05020e020505050500050205020000030505050503060606030606030601060606060606060606010606060606010606010103050505030f0f030f030f0f0f0f0f0f0f0f0f0f030505030f030f0f0f0f0305030f00050505051c1c1c1c1c1c2b2b2b2b2b2b2b2b2b2b0505051c1c1c2b2b2b2b05051c2b000505051c1c1c2b2b2b2b05051c2b0005051c2b0000030f0f0f030f0f030f010f0f0f0f0f010f0f0101030f0f030f030f0f0f0f030f030f001c1c1c1c1c1c2b2b2b2b1c1c1c2b001c1c1c2b0000030f0f030f010f0f0101030f030f001c1c1c2b0000030401010000000505050502060606060606060606010606060206060606060106060206060106020101050505052c38382c382c1d1d1d2c382c1d1d2c1d0505052c382c1d1d2c1d05052c1d0005050502101010101010101002101010100210020505052d382d1d1d381d05052d1d000505021010101002100205052d1d0005021002000012121212121212121201121212121201121201012020202c3c61db2cd0821014f80832412a05301b80bb0454241e03822220b403c0ff2c2c3a2c2c20202c2c002020202d392d43e15b2cd0821814f80834411a04b01b80bb0454241e04821a20b403c0ff39393920202d3a0020202d3900001212121212011212010120202c2c0020202d3900000404010100000010101002101010101001101002101001100201011d1d1d2c382c1d1d2c1d1d1d2c1d00101002101010100210021d1d2d1d001002100200001212121212011212010120202c2c0020202d39000004040101000000101002101001100201011d1d2c1d00100210020000040401010000000402010100000000,
    0x5050506020205050506020505050604040404040005050606020505060604040404040005060606040404040400040404040400010100000505060202050506020505000003a378432ee8f808264132063031807b04c61c34c65832c01c03c0ff0404000506060205000003a378432ee8f808304132063013807b04d41c34c25812c03c03c0ff000003a378432ee8f808264132063013807b04c41c34c65832c03c03c0ff040400121212040400010100000506020205000003a378432ee8f80830413206300f807b04d41c24c2d816c03c03c0ff02052e204399358d4a44f8082640c606300f807a04cc1c64c4d826c03c07c0ff00121202000000e4b75259d8f8083040c602700f807a04d81c64c0d806c07c07c0ff000003cff9c145f0f8082640c602700f807a04c81c64c4d826c07c07c0ff0001010000120202628190cc3b255884f8083040c601f00f807a04d81c44c1d80ec07c07c0ff0200010100000101000000,
    0x3030506020203030506020303050603030503030003050602020305060203051d03050005060202051d02051d000402020402000101000003030606020303060603030f0303000306060203000003a928896bd8f808344112053017805b04d42c16854a14a03c03c0ff000003a3783d6a58f808224112053017805b04c42c16814a34a03c03c0ff03000003a92df77768f8082240a6053017805a04cc2c16834a24a03c07c0ff001212022d160a04c351bad964f8082240a602f017805a04c82c36824a2ca07c07c0ff00010100000303060603030f03030003121203000003b6d3832700f8082240a602f00b805a04c82c2682ca28a07c07c0ff000101000003030f030300010100000101000000,
    0x50505060602050505060605050506050505050500,
    0x50506060603050506060605051111050511050502,
    0x3030505050003050505000505050004040001000003030505050305050512000003daba000278f80834418602f017807305982c3684488f807c0708ff0263290cc3dd187cf80830c18602f017807305982c3680488f807c0f08ff0101010303050503000003b636b94990f80834418602f00e807305982c2684c88f807c0608ff63290c985d43a004f80830c18602f00e807305982c2680c88f807c0e08ff01010103030e01010101010101,
    0x50506060603050506060605050606050511050501,
    0x3030505020203050502020505020204020200000003030505020305050206000003dab9a349e8f80834409202f017805a05d82636844a1d207c03e0ff020000000303050503000003b6d9482000f80834409202f00b805a05d8262684ca19207c03e0ff6700000003034d00000000000000,
    0x50506060603050506060605050606050506050500,
    0x0,
    0x205050505010205050505021d1d1d021d1d02030205050505011f3cc32dd60121887cf80832c1960c701d80db861c301e00f03408508f80ff45bb2d4e00a1907cf80832c18e0c701d80db861c301e00f02408d08f80ff2c1f53da1cc60132887cf80832c18e03b01d80db0618303e01f02c08908f80ff2c0303031f2a2a011f5cd21c3e00b2907cf80832c18e03b01b80db0618303e01f02808b08f80ff2c0303031f2a0103030303010301,
    0x2020202020105050606060505060605050e04040002020202020505060605050e0505000202020205050e05050002020205050002020000050606060105060606050f0f04040005060606052a2a052a00052a2a052a00052a0000060606010f0f0f0404001c2a2a1c2a001c2a00000f0f010404001c2a00000301000000020202020105060606051e1e051e0002020202051e1e051e00020202051e00020200000606060120000003a41b347c58f80832411a06301b807b0654143440f03240b403c0ff2c202c002046462043e02b15a54899ccf8082340c604b01b807a064c145440f02a413407c0ff0020460000121201202c00204600000301000000020202011e1e1e1e1e000202021e1e0002020000121201202c002046000003010000000202011e1e00020200000301000000020100000000,
    0x205050505010205050505020505050205050205000505050501050505050505050505000505050105050505050005050105050005010000020505050502050505020505020500050505050505050505000505050505000505000002060606020e0e020e001d1d1d1d1d001d1d0000020e0e020e001d1d000002030000000505050501050505050505050505000505050105050505050005050105050005010000060606061f00000130e871f968f80832418a04b01d80db065c301e00f02c089083c0ff2d1f2d002000000130ed835988f80832418a04701d80db065c301e00f02408d083c0ff2c202d00202c00001212121f2d00202c00000303000000060606011f2a2a1f2a000f0f01202a000f0100001212121f2d00202c000003030000000f0f011f2a000f0100000303000000030100000000,
    0x20205050101020505050105050505030303000000020205050102050505040404000000020205050204040000000202040000000000000002050501010505050103030300000002050501000003c99c5fb878f808324192033015805b06583236217234281283e0ff000003c738ce6a28f80832418a033015805b06583236217224289283e0ff000003c527c3b868f80831418a033015805b06583236217204299283e0ff00000002000003b4bb38dca8f80832418a02b015805b0658323620722c289283e0ff000003479c86f168f80831418a02b015805b0658323620720c299283e0ff000000000000000505010103030100000000000347a1922a80f80832419202b00b805b0658322620f238283283e0ff000003b934e63d50f80832418a02b00b805b0658322620f22828b283e0ff0100000000000000030101000000000000000000000000,
    0x2020202020102020202020202020202020202020005050606010505060605052a05050005060601052a2a052a00040401040400030100000202020201020202020202020202000506060105000003b13d4d9748f80832411a04b01b807b0654341640f03a40b403c0ff000003b13d4d9748f80823411a04b01b807b0644341640f03a41b403c0ff05000003b188fb4528f80823409604b01b807a064c341640f03a413407c0ff0012120120218863cc559329f4f80823409603701b807a0648343641f032417407c0ff0003010000020202010202020202001212012016081cc3b2a559f4f80823409603700f807a0648342641f036417407c0ff0003010000020201020200030100000201000000,
    0x202020202010202020202020202020202020202000202020201020202020202020202000506060105000003da78cbfca0f80832411a04b01b80db0654341e40f23860b403c0ff309643a1ca85d244f80823411a04b01b80db0644341e40f23861b403c0ff05281643a1db0d4a44f80823409604b01b80da064c341e40f238613407c0ff00030301030300030100000202020201020202020202020202000202020102020202020012120120000003c7b94cbf00f80823409603701b803a0648343641b232617407c0ff00030100000202020102020202020002020102020012010000020201020200020100000201000000,
    0x202050301010202600921b2dd4c3a3cf80832c19603701b803b0698343641b232607c0f80ff010102020101020101010101,
    0x50505060602050505060605050506050505050501,
    0x2020202020002020202000505050003030001000002020202000202020006162830cc21bdd234f80832409603701b803a06d8343641b232607c07c0ff000100000202020002020001000002020001000001000000,
    0x20205030000020205000002020000020000000000,
    0x50505060602050505060605050506050505050500,
    0x50505050502,
    0x5,
    0x10505050500010505050501050505010f0f010201050505050005050505123b2e4c2190d5800cf80831418603d01e80eb0718383e01f00f81602482ff1f02020205050500124b2e43a1905d080cf80831418603d01d80eb0718383e01f00f81402582ff1f020202121c0002020202000200,
    0x50505050601050505050605050505050505050500,
    0x5050504040505050404050504040604040101010005050504050505040622e3b4c190d851d4f80830c0c203d01e807a07981c7411f00f807c0890ff0401010100050505062e343c990a05d084f80830c0c203d00f807a07981c6411f00f807c0990ff12010101002e304c3990da5064f80830c0c201f00f807a07981c4411f00f807c0b90ff1201010100010100,
    0x50505050501,
    0x50505050501,
    0x5,
    0x505040101000505010100050101000101000100,
    0x50505050500,
    0x50505050500,
    0x50505050500,
    0x5,
    0x0,
    0x202020202020406060606041c1c1c041c1c04050106060606031c1c1c1c1c1c1c0505011c1c1c031c1c1c0505011c1c03050501050301010202020202041d1d1d041d1d041d012a4646462a543dce022b091964f8082ac13606702b80bb088688a882883280780f80ff472a47012a46462a47012a46010102020202041d1d041d012a46462a47012a460101020202041d012a460101020201010102020202023939392b39392b392b011e1e1e033a5cbd4601ab092164f8082ac13606702b807b088688a082c83280780f80ff2b3a2b011e1e033a2b011e030101020202023939393939013a46463a47013a4601010202023939013a46010102020101010202020239392b392b011e1e033a2b011e0301010202023939013a4601010202010101020202392b011e0301010202010101020201010101,
    0x20202020202040606060604060606040f0f0405000606060603060606060f0f0f050500060606030f0f0f0505000f0f0305050005030000020202020204060606041010041000060606062a0000004bd26a5a78f8082a413206702b80bb08c688a8828832807803c0ff472a47002a46462a47002a460000020202020410100410002a46462a47002a4600000202020410002a460000020200000002020202020606060639392b392b00060606033a0000004bd26a5a78f8082a413206702b807b08c688a082c832807803c0ff2b3a2b001111033a2b0011030000020202023939393939003a46463a47003a4600000202023939003a46000002020000000202020239392b392b001111033a2b00110300000202023939003a4600000202000000020202392b00110300000202000000020200000000,
    0x40406060202040406060204040606040405040400040606020204060602040000004bfbae5678f808284132067033807b08c698b0c25812c07803c0ff4704050006060202000000000000607af80828414206700f807b08c498e0c0d806c07803c0ff0000004bfbae5678f80828413206700f807b08c498a0c2d816c07803c0ff02262c38854b19587cf8082840ce06700f807a08cc98e0c0d806c0f807c0ff47001102026195084c3b22d80cf8082840ce01f00f807a08c898c0c1d80ec0f807c0ff020002020000,
    0x202020202020406060603060606030505030503000202020202040606062a0000004c03a604e8f8082a413205702b80bb08c6a88a838832807803c0ff0000004bd57aca08f80826413205702b80bb08c6a80a878832807803c0ff05050002020202040000004c03a604e8f8082a413205701780bb08c4a89a830836807803c0ff0000004bd57aca08f80826413205701780bb08c4a81a870836807803c0ff2a000003add4d5ce00f8082640ae05701780ba08cca81a87082680f807c0ff00020202042510864c3db29884f8082640ae02f01780ba08c8a83a86082e80f807c0ff0002020000020202020206060603111103050300020202023a0000004c03a604e8f8082a4132057017807b08c4a892834836807803c0ff0000004bd57aca08f808264132057017807b08c4a812874836807803c0ff3a000003add4d5ce00f8082640ae057017807a08cca81287482680f807c0ff000202023a1563cc08321da90cf8082640ae02f017807a08c8a83286482e80f807c0ff0002020000020202021111031103000202023a1c9608543ab5a074f8082640ae02f00f807a08c8a82286c82e80f807c0ff0002020000020202110300020200000202000000,
    0x303030301010303030301040406060404050202020303030301040606060405050202020606060605050502020205050502020200000000030303010103030301041c1c040502030303011c1c1c0505021c1c1c05050200000000030301010303011c1c050303011c1c050000000003010103011c00000000000000000003030301010406060104101002020206060601101010020202101010020202000000000303010100000347a6ee1660f8082c416206900b803b094494e036920b203601d0ff000003be04ce4810f8082c412a06900b803b094494a036920b20b601d0ff01000002fb4ab85500f8082c40d206900b803a094c94e034921b203601d0ff38022b2b01000003c279cd2218f8082c40d204b00b803a094c94c034921b203603d0ff380200000000030101000002aeefabcc08f8082c40d201700b803a094894c0359213207603d0ff013800000000000000000006060101101001020202101001020202000000002b010100000262999e3f10f8082c40d2017007803a094894c0351217207603d0ff0102000000000000000000100101020102000000000000000000000000000000,
    0x1010101010104040606030404060604040504040004060606030406060604050504050006060606050505050500050505050500020200000101010101040406060404100404000406060604101004050010101005050005050000010101010404100404000410100410001010000001010104040004100000010100000001010101010406060304000003a3c9c237e8f80829412a063031807b094694b0c25803419403c0ff1e04050006060603000003a3a0a91478f80829414a063025807b094694e0c05807419403c0ff000003a3c9c237e8f80829412a063025807b094694a0c25807419403c0ff1e050500111111050500020200000101010104000003a3c9c237e8f80829412a063013807b094494b0c2580341b403c0ff000003a3c9c237e8f80825412a063013807b09449430c6580341b403c0ff04000003a8bd481e00f8082540c6063013807a094c9470c45803413407c0ff00000003a3a0a91478f80829414a04b013807b094494d0c0580b41b403c0ff000003a3c9c237e8f80829412a04b013807b09449490c2580b41b403c0ff000003a3c9c237e8f80825412a04b013807b09449410c6580b41b403c0ff000003a8e0f8fa70f8082940c604b013807a094c94d0c0580b413407c0ff000003a8e0f8fa70f8082540c604b013807a094c9450c4580b413407c0ff00000003a8e0f8fa70f80829409604b013807a094c9490c0581b413407c0ff000003a8e0f8fa70f80825409604b013807a094c9410c4581b413407c0ff000001010104000003b211c6bb60f8082540c6027013807a09489470c45803417407c0ff00000003ada2930860f808294096027013807a094894b0c05813417407c0ff000002af06f537d0f808254096027013807a09489430c45813417407c0ff0000010100000001010101000003a3a0a91478f80829414a06300f807b094494e0c0d80741b403c0ff000003a3c9c237e8f80829412a06300f807b094494a0c2d80741b403c0ff03000003a8bd481e00f8082940c606300f807a094c94e0c0d807413407c0ff1e00111103000003a8e0f8fa70f8082940c604b00f807a094c94c0c0d80f413407c0ff1e0002020000010101000003ada29371e0f8082940c602700f807a094894e0c0d807417407c0ff0e1843b25294d9fcf8082540c602700f807a09489460c4d807417407c0ff000610c3aa5b1cd1fcf80829409602700f807a094894a0c0d817417407c0ff1960843cb2d5a164f80825409602700f807a09489420c4d817417407c0ff0000010100000001010109e104c3b525a954f8082940c601f00f807a094894c0c1d80f417407c0ff0300020200000101000000010100000000,
    0x303030303010303030301060606010505010201000303030303030303031d2b2b050500030303030303031d2b00030303030300030300000303030303040606061010100202000303030304000003ae40171cc0f8082c412a04f01980ab0944b09a26920b20c203c0ff000003a39b3aad08f80825412a04f01980ab0944b01a26920b21c203c0ff1d0162d4a59c0b39fcf80825409e04f01980aa094cb01a24921b21c207c0ff0003030304000003ae4584bed8f80825409e03301980aa0948b03a259213218207c0ff00030300000404060604101002020004040e04000003bb42b6e090f80825409e03301580aa0948b03a251217218207c0ff000404000004040e02020004040000020200000003030303010303030111110105010003030303030303202b00030303030300030300000303030320000003ae40171cb8f8082c412a04f015805b0944b09226520d20d203c0ff000003a39b3aad08f80825412a04f015805b0944b01226520d21d203c0ff200a86154c1db3a164f80825409e04f015805a094cb01224521d21d207c0ff0003030320000003ae4584bed0f80825409e033015805a0948b032255215219207c0ff0003030000041c1c20000002aef00f0068f80825409e02b015805a0948b03224521d219207c0ff00041c0000041c000000030303010303011101000303030303000303000003030320000003ae45845558f80825409e02b00b805a0948b02224d21921b207c0ff00030300001c1c000000030301030100030300000303000000030100000000,
    0x4040606030404060604040e020202040606030304060603040e0e040502060603030e0e030505050e030305030501010101040606060304060606040e0e020202060606030e0e0e0505020e0e0305050501010101060606060e0e0e0202020e0e0e050502010101010e0e0e02020201010101010101010100000000000404060604040e02020204060603040e0e040e020e0e030e0e050e03050104060606040e0e0202020e0e0e0e0e020e0e05010e0e0e0202020e0e020102020201010000000004040e020202040e0e040e020e0e0e0e040e0e0202020e0e020e0202020202000000020202040e020e0202020202000002020200000000000004060603040f0f040f02060603030f0f030f0f050f03030f030501010101060606030f0f0f0f0f020f0f030f0f05010101010f0f0f0f0f0201010101010101010100000000043939043902464603000003cc67ecb9e8f80828c0d2055015805a098c82d0a14a15205a09a0ff000003c7562a9a68f80824c0d2055015805a098c8250a54a15205a09a0ff6746036701393939393902464667013939020101000000043902464667463939024602000002460200000000000f0f030f0f0f0f03030f030f010101010f0f030f0f0f0101010101010101010000003939394603670139393901010000394639000000000f030f010101010101010101000039010100000001010100000000000000040606060439110202020606060310000003d64c38df90f80828c12606902a803b098682a0a28a0b203a0ca0ff11101102104603101105010101010606060610391102020210461110110201010101103911020202010101010101010101000000000439390202021046461061020a9db4d3c22cf80824c0d2055015803a098c8250a50a17205a09a0ff021046100110393902020210460201020202010100000002020210460210020202020200000202020000000000393911391102464603608192a5b54bc22cf80828c0d205500b803a098c82c0a18a13207a09a0ff11110101010139391139110201010101010101010100000039390246466701393902010100000246020000000039111101010101010101010100003901010000000101010000000000001039110202021046111011020101010110391102020201010101010101010100000002020210460201020202010100000202020000000039110201010101010101010100000201010000000101010000000000020202010101010101010101000002010100000001010100000000010101000000,
    0x30606050501,
    0x3030605010103041d02010404020204020202020203032b010103000003bb1fca4e18f8082cc16604f015805b0984b0d226520d205a0f80ff000003c093a79610f8082cc09e04f015805a098cb09224521d20da0f80ff0104000003bb1fd06e10f8082cc09e02b015805a0988b0b224521d209a0f80ff020402020303010103000003bb6b7e1bf0f8082cc09e02b00b805a0988b0a224d21920ba0f80ff0112131203010103011201010101,
    0x30606050500,
    0x30306050100030306050003031d00030300030000030406020003041d000304000300000404020004040004000004020004000002000000030306010003032b0003030003000003066010ab54a1dbc1f4f8082c409e04f015805a09ccb09224521d20da07c0ff0003000003bb1fc42010f8082c409e033015805a09c8b0b2255215209a07c0ff0003000004000003bb1fd06e10f8082c409e02b015805a09c8b0b224521d209a07c0ff00040000040000000303010003030003000003000003bb6b7e1bf0f8082c409e02b00b805a09c8b0a224d21920ba07c0ff000300005a000000030100030000030000000100000000,
    0x0,
    0x2040605030102042a050102042a0102040102010102061e0301024b3a415d60289a34f8082ac156057017807b0a84a8d281683680780f80ff5ac1b8d4e0312234f8082ac0ae057017807a0a8ca89283682680f80f80ff0102523958cc603299dcf8082ac0ae02f017807a0a88a8b282682e80f80f80ff01020101021e03010259c8d143e02b21dcf8082ac0ae02f00f807a0a88a8a282e82e80f80f80ff0102010102030102010102010101,
    0x20406050300020406050002042a000204000200000206060300020642b9b654885a11dcf8082a40ae057017807a0acca89283682680f807c0ff000232513e4c0859aa34f8082a40ae02f017807a0ac8a8b282682e80f807c0ff000200000206030002315649c38825a9dcf8082a40ae02f00f807a0ac8a8a282e82e80f807c0ff0002000002030002000002000000,
    0x104040404040404040404061c05051c05050202020104040404063a435d602c899244f80829c14e06302d807b0b0684e0c0e80741940f80ff000003bff10c6390f80829c0c606302d807a0b0e84e0c0e80741140f80ff0546000003bff10c6390f80829c0c605b02d807a0b0e84c0c1e80f41140f80ff050202020130a43e05d499287cf80829c14e06300f807b0b0484e0c0e80741b40f80ff243e05ab19548804f80829c0c606300f807a0b0c84e0c0e80741340f80ff1346000003c0d4785350f80829c0c605b00f807a0b0c84c0c1e80f41340f80ff13020202010995e04c3d32280cf80829c0c601f00f807a0b0884c0c1e80f41740f80ff1302020201020201,
    0x4,
    0x10404040400040404040006060500060500020000010404040004040400061c001c0000010404000404001c00000104000400000100000001040404000606000000e48839ede0f8082940c606302d807a0b4e84e0c0e807411407c0ff00062be01934c5a50874f8082940c605b02d807a0b4e84c0c1e80f411407c0ff000200000104040006000000e4c11317d8f8082940c605b013807a0b4c84d0c1680b413407c0ff00460000010400460000010000000106000000e48839ede0f8082940c606300f807a0b4c84e0c0e807413407c0ff00066304c39920ad590cf8082940c605b00f807a0b4c84c0c1e80f413407c0ff0002000001000000e4c11317e0f8082940c602700f807a0b4884e0c0e807417407c0ff0046000001000000010b61904c3d25a884f8082940c601f00f807a0b4884c0c1e80f417407c0ff00020000010000000100000000,
    0x104040502000104040500010404000104000100000104060200010426303ad4990c59dcf8082940b605b013807a0b4ca492c3681b413407c0ff00010400010000010602000120b65043994ada34f8082940b602700f807a0b48a4a2c2e817417407c0ff0001000001020001000001000000,
    0x4,
    0x4,
    0x0,
    0x101010101010101010101060606060404040404000101010101030606060505050404000303060603050505050003030503050003030000010101010106060602040404040400030606020e0e0e040400030e0e05050003050000060602020404020404000e0e020404000e0e00000402020402000402000002020000000101010101010101010f0f0f04040001010101030f0f05050003030f0305000303000001010101000003d08af1ca80f80825412a063015805b0c448c34a64a04a19603c0ff000003cc02df06c8f80825411a063015805b0c448c34a44a14a19603c0ff000003ca3fadfec8f80823411a063015805b0c448c34a04a34a19603c0ff04040003000003b98718e028f80825411a053015805b0c448c14a54a14a19603c0ff00000347a2584df0f80823411a053015805b0c448c14a14a34a19603c0ff000003c2c11677c8f8082540c6053015805a0c4c8c54a54a04a11607c0ff000003c2c11677c8f8082340c6053015805a0c4c8c54a14a24a11607c0ff0003000002fb50a36208f8082340a6053015805a0c4c8c14a34a24a11607c0ff00005a5a02040400000003c7ba62c148f8082540a602b015805a0c488c34a64a0ca11607c0ff000002aedcde3388f8082340a602b015805a0c488c34a24a2ca11607c0ff00000402000000010101010101010f0f00010101030f0003030000010101000003c2c1161558f8082540c602b00b805a0c488c64a4ca08a13607c0ff000003c2c1161558f8082340c602b00b805a0c488c64a0ca28a13607c0ff0003000002627fa4e4d8f8082340a602b00b805a0c488c24a2ca28a13607c0ff00005a5a00000001010101010001010000010100000001010000000001010101010101010110101004040001010101000003c9ee352348f80825412a063029803b0c468c24a68a02a19603c0ff000003cbfd76b848f80825411a063029803b0c468c24a48a12a19603c0ff000003d08af1c3f0f80823411a063029803b0c468c24a08a32a19603c0ff050500034d4d050500030500000101010110100204040000000347a7638008f80825412a053015803b0c448c14a70a06a19603c0ff000003be00c640d8f80825411a053015803b0c448c14a50a16a19603c0ff02000003c2c627d7e8f8082540c6053015803a0c4c8c54a50a06a11607c0ff000003c2c627d7e8f8082340c6053015803a0c4c8c54a10a26a11607c0ff00000002fb38041a08f8082540a6053015803a0c4c8c14a70a06a11607c0ff000003c717d453e0f8082340a6053015803a0c4c8c14a30a26a11607c0ff0000100202040200000002aeef55a988f8082540a602b015803a0c488c34a60a0ea11607c0ff020000020200000001010101010101000003cb8afda5c8f8082540c606300b803a0c4c8c64a48a02a13607c0ff000003c71661a5b0f8082340c606300b803a0c4c8c64a08a22a13607c0ff00010101000003cb81d33e28f8082540c605300b803a0c4c8c44a58a02a13607c0ff000003c71667ccb0f8082340c605300b803a0c4c8c44a18a22a13607c0ff00034d0000010101000003c6f5cd6050f8082540c602b00b803a0c488c64a48a0aa13607c0ff000003c70d3d6510f8082340c602b00b803a0c488c64a08a2aa13607c0ff00000003c6f5cd6050f8082540a602b00b803a0c488c24a68a0aa13607c0ff000003c70d3d6510f8082340a602b00b803a0c488c24a28a2aa13607c0ff00005a0200000001010101010001010000010100000001010000000001010101010101101000010101000003c2c627d7e8f8082540c6053007803a0c4c8c44a50a06a13607c0ff000003c2c627d7e8f8082340c6053007803a0c4c8c44a10a26a13607c0ff004d4d000001010110020000000262850d3350f8082540a602b007803a0c488c24a60a0ea13607c0ff020000020200000001010101010001010000010100000001010000000001010101010001010000010100000001010000000001010000000000,
    0x206061c040103061c0501031c050103050103010102061d040106000003a909c27058f80826c13606702b80bb0c86882c86883280780f80ff000003c03cc04590f80826c0ce06702b80ba0c8e886c84882280f80f80ff01000003a909c27058f80826c13605702b80bb0c86880c87883280780f80ff000003c03cc66c90f80826c0ce05702b80ba0c8e884c85882280f80f80ff013ad98e054c3211d4f80826c0ae05702b80ba0c8e880c87882280f80f80ff0101021d0401000003a909c27058f80826c13605701780bb0c84881c87083680780f80ff000003c088741a70f80826c0ce05701780ba0c8c885c85082680f80f80ff015d4c38e022b119e4f80826c0ae05701780ba0c8c881c87082680f80f80ff010102040152590e04c3b299d4f80826c0ae02f01780ba0c88883c86082e80f80f80ff01010201010102062b2b01032b2b01032b0103010102393901000003a909c27058f80826c136057017807b0c84881487483680780f80ff5bcc50e022b119f4f80826c0ce057017807a0c8c885485482680f80f80ff0141dbd48e03292074f80826c0ae057017807a0c8c881487482680f80f80ff0101023901515bcc0e0321a874f80826c0ae02f017807a0c88883486482e80f80f80ff010102010101022b2b01032b0103010102390149d158c3e032a06cf80826c0ae02f00f807a0c88882486c82e80f80f80ff010102010101022b01030101020101010201010101,
    0x2020604040102024c3b5d192a600a3cf80826c136067033807b0c869834c65832c0780f80ff040102022a58c3e05499323cf80826c0ce06700f807a0c8c9864c4d826c0f80f80ff01020201020101,
    0x20606060400030606050003060500030500030000020606040006063ac236548859906cf8082640ce06702b80ba0cce886c84882280f807c0ff00063ab54c60859a1074f8082640ce05702b80ba0cce884c85882280f807c0ff0039b2e0854c5921d4f8082640ae05702b80ba0cce880c87882280f807c0ff000002060400064a3543e085929874f8082640ce05701780ba0ccc885c85082680f807c0ff00354c3e0811da29e4f8082640ae05701780ba0ccc881c87082680f807c0ff000002040051326084c3d9a9d4f8082640ae02f01780ba0cc8883c86082e80f807c0ff0000020000000206062b0003062b00032b000300000206390006354c3e0811da29f4f8082640ce057017807a0ccc885485482680f807c0ff00000003d8c9430170f8082640ae057017807a0ccc881487482680f807c0ff0000023900000003d914f0af50f8082640ae02f017807a0cc8883486482e80f807c0ff00000200000002062b00032b00030000023900000003d8c8e64f70f8082640ae02f00f807a0cc8882486c82e80f807c0ff000002000000022b00030000020000000200000000,
    0x20206040400020206040002021936548843aa5a3cf8082640ce06700f807a0ccc9864c4d826c0f807c0ff00020200020000,
    0x6,
    0x60610030302061004030210040402040402040201061003030610050310050405040401100303100503050505010303050305010303010106100503021005040205040204020110050310050505050501050305050501030501011005050205050205020105050505050105050101050502050201050501010502010100061d0303061d04031d0404040404062b03035d632a1bc490816cf80823c11e06902a80cb0e06822c20e23821a20ca0ff000003a4fffd9640f80823c0e206902a80ca0e0e826c22e228212208a0ff03000003a3652182e0f80823c0d206902a80ca0e0e826c20e238212208a0ff04042b0303000003a3b0cece58f80823c0d205502a80ca0e0e824c21e230216208a0ff030503030303061d1d031d1d041d04042b2b03000003a5056ba1d0f80823c0d205502680ca0e0e824c216234216208a0ff05052b0305031d1d051d05052b0505051d05050505001d03031d04030404042b0303000003a871181970f80823c0d205501980ca0e0c825c21e230214209a0ff0304030303031d1d031d04042b030e031d0e0e0e0e000303040304030303031d0304030e00030303030000061004030210040402040402040206101003101004100404101003100505100305030210100402100402040210100510050510050505021005020502100505050205020502001d04031d04040404042c2c03000003a9cb79e650f80823c0d205501980aa0e0c825c21a232214209a0ff04042c030e031d1d041d04045e1a28094bd43054f80823c0aa04d01980aa0e0c821c22a22a21c209a0ff0e0e0e1d0e0e0e0e0004030404042c0304031d04040e0e00030403040000100404020404020402101004100404100e0e0e021004020402100e0e0e020e020e020004040404042c04040e1d04040e0e0004040404000004040204021004040e0204020e020004040404000004020402000000061103030611110311110411040401110303111103110505010303110305010303010111110311110511050501110311050501030501011105110505010505010105050101001f03031f1f031f04042b0303000003ae8c2046c0f80823c0d2055019805a0e0c825421e230215209a0ff030f030303032b2b035e21a810cbd43054f80823c0d204d019805a0e0c825420e238215209a0ff0f0f2b030f032b0f0f0f0f0003031f0304030303032b030f030f000303030300001f1f031f1f041f04042c2c035e29a09043d4b054f80823c0d2055015805a0e0c8254216234215209a0ff1c1c2c031c03310865d3c4aa195cf80823c11e04d015805b0e04821420623c21d20da0ff659a28094c3b505cf80823c0e204d015805a0e0c825422622c215209a0ff67165bb2280cc51814f80823c0d204d015805a0e0c825420623c215209a0ff67670e5c31a814bd2014f80823c0aa04d015805a0e0c821422622c21d209a0ff676767000002fb5713b1e8f80823c09a04d015805a0e0c821420623c21d209a0ff67676767001f031f04042c031c03065d31a0943ca814f80823c09a033015805a0e08823421623421920ba0ff67676767000304036700001f041f04042c1c1c1c000002af00ff94f8f80823c09a02b015805a0e08823420623c21920ba0ff676767670004041c67000004041c67000000110303111103110f0f01030311030f01030301011103110f0f01030f01010f0f01010003031f030f030303032b030f030f000303030300001f031f1c1c2c031c03000002629fb8dc78f80823c09a02b00b805a0e08822420e23821b20ba0ff6767676700031c036700001c1c1c67000000030311030f0103030101030f010100030303030000031c036700000003030101000000,
    0x6,
    0x6,
    0x6]
  else
    [0x0,
    0x0,
    0x0,
    0x30307020203030202030202020202030607020307020302020606100610100101010103030702030302030202030610031003010101010303100303030101010101010101010307050203070203020206100510101004040401031005031003061010010310030101100505100510040404041005100410000000000000030702020302020202020610021002020610100103100203020206101001031003010110050210020210051004100510101000000000000010020202020210020210100202101000000000000000000000000000030707020307020302020610101010100101010103101003100301010101010101010110100510101004040401101010010100000000000010100210020210101001101010010100000000000000000000000000101010101010010101010101010101000000000000000000000000000000000000000000,
    0x506060604,
    0x5050604040505060405050703030305060404050704050703070404070407020202020506060405070703030307070407070302020202070707030303020202020202020202,
    0x50506060305050606050507050502,
    0x0,
    0x505060404050604040704040404010505060405060407040405050605060e05050500,
    0x0,
    0x0,
    0x0,
    0x0,
    0x506060604050707070507070507030707070407070707070307070407070307040303,
    0x505060404050506040505070303030505060405050605050305050605050505050500,
    0x303020202030302020101010101010303020203000003cc0421e170f008444112045011403902c41a10e43812c05a01e0ff0201010100000000000000000000,
    0x505060404050506040505060303030506040405060405060306040406040602020202,
    0x50504040405050404030303030303050404040504040303030202020202020202020205050404030303030303050404030303020202020101010101010101010101010101010504040405040403030302020202020202020202050404030303020202020101010101000000000000000000000000000000000000000000050504040303030303030504040303030202020201010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050504040505040303030202020202020202020201010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x505070303,
    0x50503030305050303010101010100,
    0x5050503030505050305050505050005050603050506050500050606050600020200000505050305050505050005050705050005060000050505050500050500000101000000,
    0x505060303,
    0x40607050304070703040703040303,
    0x404050303,
    0x6,
    0x6060602020606050206050501010106060202060502010101060202010101010101010606040206000003a371587f28f0086040d2055019403a0e0c825421a212205201a0ff04030301061d022b05011d0201010604040303031d04031d000000000006060202061002100501060202100201020201010604022c04031d02620200000000000602021002100202020200000000000000000000000606110206110501010106110201010101010101061f040303012b6201010000000000061f022c6201000003b2bf31ecd0f00860409a02b00b403a0e08822420a21a20b203a0ff020101000000000000000000000006111101010101010101000000000000000000000000000000000000,
    0x0,
    0x50505050205050502070702040202,
    0x5050504040505040406040402020205050504050504060402050505050506030303030505050406060406040205050506060603030303060606060606030303030101010101050504040504040404020505040504040505050305050406040405050603060606030105040404040405040405050404050600000000000005050504050504070402050505050507030303030505050607070303030303030303010505040504040505050305051e030300000000000005050505050703030303030303030300000000000000000000000000,
    0x5050402020505040205050403030305050402050504030303050604030303010101010505040205050403030305050403030303030301050504030303030303030000000000,
    0x505040202,
    0x0,
    0x10404040001040404010f0f010301040404000f0f0f0303030f0f000303030300030001040404010f0f010f010f0f0f0f0f030f0f0303010f0f010f010f0f0f0f010201020104040400101010101003111c00111c0311000300101010101010111d11110202020202101000101010110011000202020202020002000200,
    0x0,
    0x50504040405050404050504010101050404040504040504010404040404040000000005050404050504010101050404050401040404000303030101010303010301010101010504040405040405040104040404040400000000050404050401040404000303010301020202020202000000000202020002000000000000,
    0x5050505010505050106070104010105050505050505060704050505050506050505000505050506060706070405050506060605050600060606060606060606000303030000,
    0x5050606010506060106060104010105050606050606060604050506050606050505000506060106060106010105060606060605060600060601060101060606000601010000,
    0x6,
    0x6,
    0x60604000006060400020202010101,
    0x10606040401060404010404010401,
    0x50506040405050604050507050500050604040507040507000704040704000404000005050604050506050505050604050705070407040505060505050506050703030303030506040405060405070506040407040704040404050604050605060407040506050603060404060407040404040604060406020202020202050606040506060507050606040707070704070405060605060506060707030303030306060406060706040704060606060302020202020206060606060706060707030303030302020202020202020202020202,
    0x50505030305050303050303030300,
    0x4,
    0x404060303,
    0x4040606000406060005050005000004040606040606050505040406040605030303030406060006060005000004060606060503030303060600060000030303030300000300,
    0x6,
    0x6,
    0x6,
    0x5050604040505060405050603030305060404050604050603060404060406020202020506060405060603030306060406060302020202060606030303020202020202020202,
    0x0,
    0x505040404050504040202020202020504040405040402020200000000000000000000,
    0x5050404040505040402020202020205040404050404020202040404040402000000000504040405040402020204040404040200000000010101010101000000000000000000,
    0x505050404050506040506060202020505050405050705060205050505050500000000,
    0x505070404,
    0x505060404050506040505060505000506060405060605060006060606060003030000,
    0x50506040405060604060606030303,
    0x5050404040505040405050402020205050404050504020202050604020202010101010505040405050402020205050402020202020201050504020202020202020000000000,
    0x50504040405050404050504000000,
    0x404050505040405050404050202020406050504060502020206060502020202020202,
    0x404040505040404050404040101010404040504040401010104040401010100000000,
    0x606070704,
    0x606060404,
    0x606040404,
    0x60606040406060604060606020202,
    0x60604040406060404020202020202,
    0x0,
    0x0,
    0x306060602,
    0x50502020205050202040402040404050502020404020404040404020404040101010105050202040402040404040402040404040404010404020404040404040400000000000505020204040204040404040204040401010101040402040404040404010000000000040402040404010101010000000000000000000000,
    0x5050503030505050305050502020205050303050503050502050303050305010101010505050305050502020205050305050205030501050505020202050502050000000000,
    0x505050202,
    0x505040404,
    0x303060202030306020303050303030306020203060203050304020204020402020202,
    0x30305020203030202030202020202030605020306020302020404040404040101010103030502030302030202030605030603010101010303050303030101010101010101010305050203050203020204040404040404040401030505030503040404010305030101040404040404040404040404040404000000000000030502020302020202020605020602020404040103050203020206050601030503010105050205020204040404050505040500000000000005020202020205020204050202050500000000000000000000000000030605020307020302020404040404040101010103060503070301010101010101010104040404040404040401040404010100000000000006050207020204040401060510010100000000000000000000000000040404040404010101010101010101000000000000000000000000000000000000000000,
    0x30303030303030303050505020202030303030605050505020404040404040101010103030303030303050502030303060505010101010303030303050101010101010101010303030303030305050203030305050504040401030303030305030305010303030101030303030305030305040303030303000000000000030303030505050202020605050505020404040103030305050206050501030305010103030305050205050504030305050300000000000005050502020205050204050502050500000000000000000000000000030303030303030505020303030605050101010103030303030501010101010101010103030303030503030501030303010100000000000003030305050206050501030305010100000000000000000000000000030303030305010101010101010101000000000000000000000000000000000000000000,
    0x6,
    0x30606050203060702030702030202,
    0x0,
    0x50505050105050501050501030101050505050505050505030505050505050505050005050505050505060703050505050506050505000505050606060505060002020200000505050105050105010105050505050505050500050505050507050505000505060000050501050101050505000505050000050101000000,
    0x505040404050504040303030000000505040405000003a3c9aa5258f00850414201700740a909509448a11a07206603c0ff0400000002020200000000000000,
    0x1010303030101030301010301010101060303010303010301020202020202020202020101030301010301010101020201020102020202010102010101010201020101010101010503030103030103010404030403030202020201050301030102020202010201020104040304030304040402040404020200000000000001030303010303010301060303030303020202020103030103010202020201020102010503030303030403030205030302020000000000000303030303030303030203030302020000000000000000000000000001060303010303010301020202020202020202020102020102010202020201020102010404030403030202020202020202020000000000000603030303030202020202020202020000000000000000000000000002020202020202020202020202020200000000000000000000000000000000000000000001010303010103010101010303010301020202020101030101010102010201010101010103030103010403030201030102010000000000000103030103010303030201030102010000000000000000000000000001030301030102020202010201020100000000000000000000000000000000000000000001010301010101030102010101010100000000000000000000000000000000000000000000000000000000000001010303010103010101010202010201020202020101020101010102010201010101010105030103010202020201020102010000000000000103030103010202020201020102010000000000000000000000000001020201020102020202010201020100000000000000000000000000000000000000000001010301010101020102010101010100000000000000000000000000000000000000000000000000000000000001010201010101020102010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x606050101060605010404040000000606010106000003a467ef1270f00860409a03300b40aa0a88a22a21a21220aa03a0ff01000000060101000000000000000606010106000003a467ef1270f00860409a03300740aa0a88a22a21221620aa03a0ff0100000006010100000000000000060101000000000000000000000000,
    0x6,
    0x30305050103030501030301030101,
    0x30306020203070602050505010101,
    0x6,
    0x6,
    0x5050503030505050305050505050005050603050506050500050606050600020200000505050305050505050005050705050005060000050505050500050500000101000000,
    0x505050303050506030506060202020505050305050605060205050505050500000000,
    0x606070503,
    0x606050303,
    0x60605030306060503040404020202,
    0x30305050503030505030305020202,
    0x0,
    0x0,
    0x0,
    0x505050500,
    0x5050606020505060605050705050105060602050707050701070702070701070201010505060605050605050505060605070507070707050506050505050605070505050500,
    0x50505020205050202050202010101050505020505020502010505050505050505050005050502050502060201050505050506050505000404040404040404040004040400000505020205020202020105050205020205050500050502050202050505000404040000050202020202050202000502020000020202000000,
    0x50505060205050506050505050501050506020505060505010506020507010702010105050506050505050505050506050505050605070505050505050505050505050505000505060205050605050505060205060506020702050506050505050605060505050500050602050605060206020506050600060206020000050505060505050505010505060505010507010105050505050505050505050505050005050605050505060507050505050005060506000005050505050105050101050505050005050505000005050101000000,
    0x50505020205050502050505010101050505020505050505010505050505050505050005050202050502050501050502050505050505000502020502050502050002020200000505050205050501010105050505050105050500050502050501050505000502050000050505010101050501000505010000010101000000,
    0x206060601020606060207070205020606060107070705050507070105050505010501,
    0x20605050102060501020701020101,
    0x2020501010202010102010101010102060501020701020101030303030303030303000202010102010101010102070102010103030300020101010101020101000101010000,
    0x202050100,
    0x2,
    0x6,
    0x5,
    0x505050202050505020404040101010505020205050204040105020205020400000000,
    0x505050202050505020505050101010505050205050501010105050501010100000000,
    0x505050202,
    0x505050202050505020505060101010505050205050505050105050505050500000000,
    0x505050202050505020505050505000505050205050505050005050505050001010000,
    0x20202020202020202040404010101020202020202020101010202020101010101010102020202060505040401020202060501020201010303030303030303030300000000000202020202020204040102020202020102020101020202050504020205020000000000020202020204020202020000000000000000000000020202020202020101010202020101010101010102020206050102020101000000000002020202020102020101000000000000000000000002020201010101010101000000000000000000000000000000000000,
    0x606060502,
    0x206060505,
    0x0,
    0x5,
    0x0,
    0x0,
    0x0,
    0x0,
    0x105060400,
    0x0,
    0x10606060001060606010606010501060606000606060505050606000505050500050001060606010606010601060606060605060605050106060106010606060601040104010606060006060606060506060006060506000500060606060606060606060404040404060600060606060006000404040404040004000400,
    0x50505050105050505050505050500,
    0x5050505010505050505050505050005050505050505050500050505050500020200000505050105050505050005050505050005050000050501050500050500000501000000,
    0x50505010105050501040404000000,
    0x0,
    0x505050501050505050505050505000505050105050505050005050105050005010000,
    0x50505010105050501050505000000,
    0x50505010105050501050505050500,
    0x606050501,
    0x60606050106060605060606040400,
    0x10606050501060605010606010600,
    0x0,
    0x50505050005050505060606030303,
    0x50506060005060600060600040000,
    0x505050500050505050505050202020505050005050505050205050005050501000100,
    0x202050101,
    0x0,
    0x1,
    0x50505060005050506050505010101,
    0x1,
    0x0,
    0x607070705,
    0x606050505,
    0x606070505,
    0x606060505,
    0x60606050506060605060606040404,
    0x605050500060505000605000400,
    0x505050500,
    0x505060303,
    0x50505020205050502050505000000,
    0x505050500050505000505000200000505050005050005000005050005000001000000,
    0x50505020205050502050505000000,
    0x5,
    0x50505010105050501050505000000,
    0x50505050005050500050500010000,
    0x505050500,
    0x505050000,
    0x505050000,
    0x5,
    0x607070705,
    0x606050505,
    0x60605050506060505060605030303,
    0x606070505,
    0x606060505,
    0x60606050506060605060606040400,
    0x60606050506060605060606040404,
    0x0,
    0x4,
    0x4040402020404020206020202020204040402060602060202050505050505050505000404040204040206020204040406060605050500040404040406040406000404040000,
    0x6,
    0x406060603040606060407070407020606060307070707070207070307070207030202,
    0x4040603030406030306030302020204040603040603060302040406040606040404000406030306030303030204060306030304060600060303030303060303000303030000,
    0x4,
    0x404040303040403030603030202020404030304030303030204030303030303030300,
    0x40404040204040402060702030202,
    0x6,
    0x4,
    0x4040606000404060604040603030304060600040606030303060600030303030003000404060604040604040304060604060306060303040406040404040604060202020202040606000406060406030606000606030600030004060604060406060606020202020206060006060606000600020202020202000200020004040606040406030303040606030303030303030404060404030406030304040404020406060406030606030304060406020606060602020404060303030303030304040303040406030304060101010101010104040606040406040403040606040703070703030404060404040406040702020202020406060406040606070702020202020202020202020404060404030407030304040404020406040e020201010101010101040406040404040704070202020202020202020202010101010101010101010101010101,
    0x3,
    0x303060200030306020303060101010303060003030601010103030001010101000100,
    0x6,
    0x606060303,
    0x60606030306060603050505050500,
    0x40406030304060303060303020202,
    0x40404030304040403040404020202040404030404040202020606060202020101010104040303040403040402040403040402060602010403030403040403040600000000000404040304040402020204040402020202020201040403040402040402020000000000040404020202020202020000000000000000000000,
    0x404060303,
    0x40406030304040603040406040400,
    0x606060703,
    0x0,
    0x2,
    0x606050400,
    0x40406060204040606040406040401040606020406060407010606020707010702010104040606040406040404040606040604060607070404060404040406040604040404000406060204060604060406060206060706020702040606040604060606060406040600060602060606060206020606060600060206020000,
    0x2,
    0x40404020204040402050505030303,
    0x0,
    0x0,
    0x4040401010404040104040405050004040401040404040400040404040400040400000404010104040104040004040104040004040000040101040100040100000101000000,
    0x404040401040404040404040404000404040404040404040006060606060003030000,
    0x404060601040406060404060404000406060104060604060006060106060006010000,
    0x60606040606060303030000000006060603030300000003030300000300,
    0x3,
    0x4,
    0x404060600,
    0x606070704,
    0x0,
    0x40404040004040400060600030000,
    0x404060303,
    0x606070704,
    0x0,
    0x0,
    0x0,
    0x60605020006060500040400010000,
    0x303050000030600000400000000000306000006000000000006000000000000000000,
    0x30606060203060606030606030701060606020606060707010606020707010702010103060606030606030603060606060607060607070306060306030606060603060306000606060206060606060706060206060706020702060606060606060606060606060600060602060606060206020606060600060206020000,
    0x0,
    0x1010600000101060001010501010101070000010e0001050104000004000400000000,
    0x30306020203030602030306030301030602020306020307010602020702010202010103030602030306030303030602030603060207020303060303030306030603030303000306020203060203060306020206020702020202030602030603060206020306030600060202060206020202020602060200020202020000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x20202020202020202040403040404,
    0x303030302,
    0x303030202030303020505050505000303030203030305050003030303030003030000,
    0x306060602,
    0x303060202030306020303060303000306020203060203060006020206020002020000,
    0x303060202,
    0x0,
    0x101000000,
    0x303030302,
    0x303030302,
    0x60606060206060606060606060600,
    0x0,
    0x102020200,
    0x0,
    0x0,
    0x30303030103030303030303030300,
    0x10101010101010101010101010100,
    0x1010101010101010101010101010101010101010101010101010101010101000000000101010101010101010101010101010100000000010101010101000000000000000000,
    0x0,
    0x0,
    0x606060703,
    0x3,
    0x303030300,
    0x3,
    0x606060703,
    0x40405050204040505040406040401,
    0x0,
    0x0,
    0x0,
    0x202020201060606070606060505000202020206060606060002020206060002020000,
    0x206060601020606060206060206000606060106060606060006060106060006010000,
    0x0,
    0x20202020102020202020202020200,
    0x20202010102020101020101010100,
    0x101010100,
    0x60606060206060606060606060601,
    0x60606060206060606060606060600,
    0x5,
    0x0,
    0x0,
    0x0,
    0x106060600,
    0x101020000,
    0x0,
    0x0,
    0x10606050001060600010600010000,
    0x101010100,
    0x60606060106060606060606060600,
    0x6060505,
    0x6,
    0x6,
    0x606060601,
    0x6,
    0x0,
    0x6,
    0x6,
    0x606060600,
    0x606060600,
    0x6,
    0x0,
    0x0,
    0x0,
    0x404040404,
    0x0,
    0x30307020203030202030202020202,
    0x2,
    0x404050503040405050404070404020405050304070704070207070307070207030202,
    0x0,
    0x4040503030404050304040701010104050303040703010101070303010101010101010404050304040504040104050304070107030101040405040404040504060404040404040505030405050407010505030707010703010104050504050405050606040504050405050505050605050606050505050502020202020204040503040407040401040703040701070301010404050404040406040604040404040405050406040606060604050406040505060605020404060404040406040604040404040406040604060000000000000004050503040707040701070703070701070301010405050406040606060604050406040505050606060606060605050606050202020202020406060406040606060604060406040606060606020000000000000006060606060606060606060606060602020202020200000000000000000000000000000004050303040503040701050303070301030301010405030405040503070304050405040505030505070503070305050505050202020202020405030407040703070304050406040505060605020406040604060005050307070707030703050506060502020202020206060606060200020202020202000005030305030703030303050305030502020202020205031003050206020202020202020202020202020202020204040503040407010101040703010101010101010404050404010407010104040404040405050407010707010104050406040505060605020404070404010407010104040404040406040604060000000000000004070704070107070101040604060406060606060200000000000000000000000000000004050304070107030101040504100405051010050204100410040600101010100602000005031003050210020204040701010101010101040401010404100101040600000000000000000000000000000004100101041000001000000000000000000000,
    0x3030602020307020207020201010103030602030e020e0201030306030e0e0000000003030602032b02010101030306032b010000000003030601010100000000000000000003070202070202010101032b022b020100000000032b02010101000000000000000000070202010101000000000000000000000000000000,
    0x104060500,
    0x4040503030404050304040704040104050303040703040701070303070301030301010404050304040504040404050304070407030703040405040404040504070404040400,
    0x307040403070504070505020202030704040706040605020704040604060101010100070504070505020202070e040e05020e0406010005050202020e05020e000202020000070404070f040f05020704040f040601010101003a043a05023a04100100050210000004040f040f010101010004100100000101010000,
    0x0,
    0x5,
    0x0,
    0x303030303,
    0x40404030304040403040404040400,
    0x505070303,
    0x303030303,
    0x0,
    0x202050101020201010201010101010204030102050102010104030304031d0000000002020501020201020101020403026702000000000202100202020000000000000000000205010102010101010104030167010100000000026701020101000000000000000000110101010101000000000000000000000000000000,
    0x20201010102020101000000000000,
    0x404040400,
    0x1,
    0x0,
    0x0,
    0x0,
    0x202020202,
    0x404040402,
    0x0,
    0x0,
    0x0,
    0x10303030001030303010f0f0102010303030010131302020210130002020202000200,
    0x101010101,
    0x101010101050505040505050505000101010105050505050001010105050001010000,
    0x101010101,
    0x0,
    0x0,
    0x20101,
    0x303030300,
    0x505040100,
    0x50504040505040303030000000005050403030300000003030300000300,
    0x0,
    0x0,
    0x4,
    0x4,
    0x0,
    0x0,
    0x105040400,
    0x0,
    0x102060300,
    0x4,
    0x0,
    0x303040202030402020502020202010303040203040205020203030403040e03030300,
    0x0,
    0x40403000004040000020000000000,
    0x101040000010100000100000000000101000001000000000001000000000000000000,
    0x0,
    0x5,
    0x10105020001010500010100010000,
    0x0,
    0x3,
    0x205050501,
    0x0,
    0x0,
    0x0,
    0x505040000050500000300000000000505000005000000000005000000000000000000,
    0x0,
    0x0,
    0x2,
    0x2,
    0x5,
    0x0,
    0x0,
    0x5,
    0x5,
    0x0,
    0x0,
    0x101060300010706000505000200000101060001000003a6cfdb2578f00849412604b013430921851490c21809412c0780ff0005000001010001000001000000,
    0x303040202030304020303070101010304020203070201010107020201010101010101030404020307070307010707020707010702010105050505050505050505050505050003040202030402030701040202070201020201010404020707070702070205050505000402020402070202020204020e0200020202020000030304020303070101010307020101010101010103070703070107070101050505050003040203070107020101000003a6d4a1f3b8f0084c418602b00b4309218930a2249209202a0780ff000003a6c5b17958f0084a418602b00b4309218930a2209229202a0780ff000003a6cb261558f00845418602b00b430921893022249209212a0780ff000003a6cff24cb8f00843418602b00b430921893022209229212a0780ff0004025a02000003030701010101010101030f010100035a0101000001010101000000,
    0x1,
    0x2020401010202040102020402020202040101020401020302040101030103010101010204040102040402030204040103030303010301040404030303030303030303030303020404010204040207020404010707030701030104040405050305050303050503030304040405050505050505050505050500000000000002020401020204020202020401020302030103010204040203020303030303030303030204040206020606030305050303030505050505000202040202020203020302030203030206020303050202020202020202020401020204020202020401020702070103010204040206020606030305050303030204040206020606060605050505050000000000000202040202020206020302060203030206020605000202020202020202020402020202060206020602060500000000000002020202020002000000000000000002040101020401020302040101030103010101010404010303030301030103030303030404010505030501030105050303030505050505000204010203020301030103030303030505030303050203020303030202040102070207010301050503030305050505050002060203030502020602060500020004010103010301010101030103010305010301030503010301030303050103010305030501010101010101010102040101020401020702040101070103010101010404010505030501030105050303030404010505050501050105050505050000000000000204010207020701030105050303030505050505000206020303050202040102070207010701050505050500000000000002060206050002000000000000000004010105010301010101050103010305010501050005010301030503050105010500050001010101010101010104010105010501010101050105010500000000000005010501050005000000000000000001010101010001000100000000000000000000020204010202040202020204010204020401030102040402040204040303040403030302040402040204040707040405050500000000000002020402020202040203020402030302040206050002020202020202020204020202020402070204020605000000000000020202020200020000000000000000020401020402040103010404030303040405050500020402030305020204020e0500020004010301030503050102040102040204010701040405050500000000000002040241cbb0d12e5a0214f00845413204701543092485281686089489488388ff05000200000000000000000401050105000500010000000000000000000002020402020202040204020402040400000000000002020202020002000000000000000002040204040002000400000000000000000000000000000000000000000002040101020401020402040101040103010101010404010404030401030104040303030404010404070401070104040505050000000000000204010204020401030104040303030404060605000204020303060202040102040204010701040406060500000000000002040206060002000000000000000004010104010301010101040103010304010501050004010301030503040141d3a948b65a0214f0084641160550134309248528168508b088688588ff010500060001010101010101010104010104010701010101040105010500000000000004010f01050006000000000000000001010101010001000100000000000000000000020401020402040104010404040404000000000000020402040400020000000000000000040104010400040001000000000000000000000000000000000000000000040101040104010101010401040104000000000000040104010400040000000000000000010101010100010001000000000000000000000000000000000000000000000000000000000000000000,
    0x202020200,
    0x0,
    0x0,
    0x0,
    0x202020202,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x2020501010202050102020500000002060101023801000000060101000000000000000202010102020100000002010100000000000000020101000000000000000000000000,
    0x40403030304040303010101000000,
    0x303040202030304020303050101010304020203040203050104020204020e02020200030304020303050101010304020313010402130003030f010101031301000101010000,
    0x0,
    0x0,
    0x3,
    0x3,
    0x0,
    0x0,
    0x0,
    0x0,
    0x303010000,
    0x0,
    0x40404040104040404040404040400,
    0x4,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x20204000002050000030000000000,
    0x0,
    0x7,
    0x7,
    0x7]

private def testRow (k j : ℕ) : Bool :=
  runRow k ((cats k).getD j 0) ((evidence k).getD j 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x0 : ∀ j : Fin 3, testRow 7 (0 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x3 : ∀ j : Fin 7, testRow 7 (3 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x10 : ∀ j : Fin 11, testRow 7 (10 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x21 : ∀ j : Fin 1, testRow 7 (21 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x22 : ∀ j : Fin 16, testRow 7 (22 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x38 : ∀ j : Fin 13, testRow 7 (38 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x51 : ∀ j : Fin 16, testRow 7 (51 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x67 : ∀ j : Fin 15, testRow 7 (67 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x82 : ∀ j : Fin 15, testRow 7 (82 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group7x97 : ∀ j : Fin 10, testRow 7 (97 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem tested7 (j : ℕ) (hj : j < 107) : testRow 7 j = true := by
  by_cases h0 : j < 3
  · rw [show j = 0 + (j - 0) by omega]; exact group7x0 ⟨j - 0, by omega⟩
  by_cases h3 : j < 10
  · rw [show j = 3 + (j - 3) by omega]; exact group7x3 ⟨j - 3, by omega⟩
  by_cases h10 : j < 21
  · rw [show j = 10 + (j - 10) by omega]; exact group7x10 ⟨j - 10, by omega⟩
  by_cases h21 : j < 22
  · rw [show j = 21 + (j - 21) by omega]; exact group7x21 ⟨j - 21, by omega⟩
  by_cases h22 : j < 38
  · rw [show j = 22 + (j - 22) by omega]; exact group7x22 ⟨j - 22, by omega⟩
  by_cases h38 : j < 51
  · rw [show j = 38 + (j - 38) by omega]; exact group7x38 ⟨j - 38, by omega⟩
  by_cases h51 : j < 67
  · rw [show j = 51 + (j - 51) by omega]; exact group7x51 ⟨j - 51, by omega⟩
  by_cases h67 : j < 82
  · rw [show j = 67 + (j - 67) by omega]; exact group7x67 ⟨j - 67, by omega⟩
  by_cases h82 : j < 97
  · rw [show j = 82 + (j - 82) by omega]; exact group7x82 ⟨j - 82, by omega⟩
  rw [show j = 97 + (j - 97) by omega]; exact group7x97 ⟨j - 97, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x0 : ∀ j : Fin 16, testRow 8 (0 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x16 : ∀ j : Fin 16, testRow 8 (16 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x32 : ∀ j : Fin 16, testRow 8 (32 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x48 : ∀ j : Fin 16, testRow 8 (48 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x64 : ∀ j : Fin 16, testRow 8 (64 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x80 : ∀ j : Fin 16, testRow 8 (80 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x96 : ∀ j : Fin 16, testRow 8 (96 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x112 : ∀ j : Fin 16, testRow 8 (112 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x128 : ∀ j : Fin 16, testRow 8 (128 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x144 : ∀ j : Fin 16, testRow 8 (144 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x160 : ∀ j : Fin 16, testRow 8 (160 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x176 : ∀ j : Fin 16, testRow 8 (176 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x192 : ∀ j : Fin 16, testRow 8 (192 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x208 : ∀ j : Fin 16, testRow 8 (208 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x224 : ∀ j : Fin 16, testRow 8 (224 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x240 : ∀ j : Fin 16, testRow 8 (240 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x256 : ∀ j : Fin 16, testRow 8 (256 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x272 : ∀ j : Fin 16, testRow 8 (272 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x288 : ∀ j : Fin 16, testRow 8 (288 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x304 : ∀ j : Fin 16, testRow 8 (304 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x320 : ∀ j : Fin 16, testRow 8 (320 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x336 : ∀ j : Fin 16, testRow 8 (336 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x352 : ∀ j : Fin 16, testRow 8 (352 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x368 : ∀ j : Fin 16, testRow 8 (368 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x384 : ∀ j : Fin 16, testRow 8 (384 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem group8x400 : ∀ j : Fin 10, testRow 8 (400 + j.val) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem tested8 (j : ℕ) (hj : j < 410) : testRow 8 j = true := by
  by_cases h0 : j < 16
  · rw [show j = 0 + (j - 0) by omega]; exact group8x0 ⟨j - 0, by omega⟩
  by_cases h16 : j < 32
  · rw [show j = 16 + (j - 16) by omega]; exact group8x16 ⟨j - 16, by omega⟩
  by_cases h32 : j < 48
  · rw [show j = 32 + (j - 32) by omega]; exact group8x32 ⟨j - 32, by omega⟩
  by_cases h48 : j < 64
  · rw [show j = 48 + (j - 48) by omega]; exact group8x48 ⟨j - 48, by omega⟩
  by_cases h64 : j < 80
  · rw [show j = 64 + (j - 64) by omega]; exact group8x64 ⟨j - 64, by omega⟩
  by_cases h80 : j < 96
  · rw [show j = 80 + (j - 80) by omega]; exact group8x80 ⟨j - 80, by omega⟩
  by_cases h96 : j < 112
  · rw [show j = 96 + (j - 96) by omega]; exact group8x96 ⟨j - 96, by omega⟩
  by_cases h112 : j < 128
  · rw [show j = 112 + (j - 112) by omega]; exact group8x112 ⟨j - 112, by omega⟩
  by_cases h128 : j < 144
  · rw [show j = 128 + (j - 128) by omega]; exact group8x128 ⟨j - 128, by omega⟩
  by_cases h144 : j < 160
  · rw [show j = 144 + (j - 144) by omega]; exact group8x144 ⟨j - 144, by omega⟩
  by_cases h160 : j < 176
  · rw [show j = 160 + (j - 160) by omega]; exact group8x160 ⟨j - 160, by omega⟩
  by_cases h176 : j < 192
  · rw [show j = 176 + (j - 176) by omega]; exact group8x176 ⟨j - 176, by omega⟩
  by_cases h192 : j < 208
  · rw [show j = 192 + (j - 192) by omega]; exact group8x192 ⟨j - 192, by omega⟩
  by_cases h208 : j < 224
  · rw [show j = 208 + (j - 208) by omega]; exact group8x208 ⟨j - 208, by omega⟩
  by_cases h224 : j < 240
  · rw [show j = 224 + (j - 224) by omega]; exact group8x224 ⟨j - 224, by omega⟩
  by_cases h240 : j < 256
  · rw [show j = 240 + (j - 240) by omega]; exact group8x240 ⟨j - 240, by omega⟩
  by_cases h256 : j < 272
  · rw [show j = 256 + (j - 256) by omega]; exact group8x256 ⟨j - 256, by omega⟩
  by_cases h272 : j < 288
  · rw [show j = 272 + (j - 272) by omega]; exact group8x272 ⟨j - 272, by omega⟩
  by_cases h288 : j < 304
  · rw [show j = 288 + (j - 288) by omega]; exact group8x288 ⟨j - 288, by omega⟩
  by_cases h304 : j < 320
  · rw [show j = 304 + (j - 304) by omega]; exact group8x304 ⟨j - 304, by omega⟩
  by_cases h320 : j < 336
  · rw [show j = 320 + (j - 320) by omega]; exact group8x320 ⟨j - 320, by omega⟩
  by_cases h336 : j < 352
  · rw [show j = 336 + (j - 336) by omega]; exact group8x336 ⟨j - 336, by omega⟩
  by_cases h352 : j < 368
  · rw [show j = 352 + (j - 352) by omega]; exact group8x352 ⟨j - 352, by omega⟩
  by_cases h368 : j < 384
  · rw [show j = 368 + (j - 368) by omega]; exact group8x368 ⟨j - 368, by omega⟩
  by_cases h384 : j < 400
  · rw [show j = 384 + (j - 384) by omega]; exact group8x384 ⟨j - 384, by omega⟩
  rw [show j = 400 + (j - 400) by omega]; exact group8x400 ⟨j - 400, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem rows {k m : ℕ} (hl : 7 ≤ k) (hk : k ≤ 8) (hm : m ∈ cats k) :
    ∃ c, runRow k m c = true := by
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have he : (cats k).getD i.val 0 = m := by
    rw [List.getD_eq_get _ _ i]
    exact hi
  refine ⟨(evidence k).getD i.val 0, ?_⟩
  rw [← he]
  have hi' := i.isLt
  rcases (show k = 7 ∨ k = 8 by omega) with rfl | rfl
  · exact tested7 i.val hi'
  · exact tested8 i.val hi'

open scoped Classical

/-- An audit either contradicts maximality or the maximum degree, or
bounds the relabelled graph by one of the verified tree certificates. -/
private theorem audit_sound {k m z : ℕ} {a : List ℕ} (Q G : SimpleGraph (Fin 13))
    (hm : Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q)
    (hd : ∀ i, (Q.neighborFinset i).card ≤ 12-k) (e : Fin 13 ≃ Fin 13)
    (hg : ∀ i j, Q.Adj (e i) (e j) ↔ matrix k m a i j = true)
    (bad : Bad G) (hle : G ≤ Q) (h : audit k m a z = true) : False := by
  dsimp only [audit] at h
  split at h
  · let i := Fin.ofNat 13 (z%256)
    have hc : ((univ : Finset (Fin 13)).filter
        (fun j => matrix k m a i j = true)).card ≤ (Q.neighborFinset (e i)).card := by
      apply card_le_card_of_injOn e _ e.injective.injOn
      intro j hj
      exact (Q.mem_neighborFinset _ _).mpr ((hg i j).mpr (mem_filter.mp hj).2)
    exact (not_lt_of_ge (hc.trans (hd _))) (of_decide_eq_true h)
  split at h
  · let i := Fin.ofNat 13 ((z%256-13)/13)
    let j := Fin.ofNat 13 (z%256-13)
    obtain ⟨hne, h0, hn⟩ := of_decide_eq_true h
    have hna : ¬Q.Adj (e i) (e j) := by
      intro ha
      exact Bool.false_ne_true (h0.symm.trans ((hg i j).mp ha))
    obtain ⟨w, hw, hu⟩ := common Q hm (e.injective.ne hne) hna
    obtain ⟨x, rfl⟩ := e.surjective w
    exact hn x ⟨(hg i x).mp hw, (hg j x).mp hu⟩
  · rw [Bool.and_eq_true] at h
    have fit := of_decide_eq_true h.1
    apply kill_tree M 73 _ 0 _ allKills h.2 _ (bad_perm G bad e)
    intro i j hij
    exact fit i j ((hg i j).mp (hle hij))

/-- The neighbours of each vertex of Q are independent in G. Thus a
maximum-degree vertex has four or five neighbours, leaving seven or
eight vertices outside its closed neighbourhood. -/
theorem classified (Q G : SimpleGraph (Fin 13))
    (hm : Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q)
    (bad : Bad G) (hle : G ≤ Q) : False := by
  have hmax (i : Fin 13) : (Q.neighborFinset i).card ≤ 5 := by
    apply bad.1
    rw [Q.coe_neighborFinset]
    intro a ha b hb ne h
    exact Q.isIndepSet_neighborSet_of_triangleFree hm.1 i ha hb ne (hle h)
  obtain ⟨k, hl, hk, e, he, hd⟩ := ordered Q hm hmax
  let o : Fin k ↪ Fin 13 :=
    ⟨fun i => e ⟨i.val, by omega⟩, fun i j h => by
      have hv := congrArg Fin.val (e.injective h)
      exact Fin.ext hv⟩
  have cf : (Q.comap o).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap o Q).isContained hm.1
  obtain ⟨m, hmem, d, hg⟩ := classify hk _ cf
  let B (i : Fin k) := o (d i)
  let A (i : Fin (12-k)) := e ⟨k+i.val, by omega⟩
  have hb (i) : ¬Q.Adj (e 12) (B i) := by
    change ¬Q.Adj (e 12) (e ⟨(d i).val, by omega⟩)
    rw [he]
    exact fun h => (d i).isLt.not_ge h.1
  have ha (i) : Q.Adj (e 12) (A i) := (he _).mpr ⟨Nat.le_add_right _ _, by dsimp; omega⟩
  have inj : Function.Injective B := fun _ _ h => d.injective (o.injective h)
  have hc (x) : x = e 12 ∨ (∃ i, x = B i) ∨ (∃ j, x = A j) := by
    obtain ⟨i, rfl⟩ := e.surjective x
    by_cases hi : i.val = 12
    · exact Or.inl (congrArg e (Fin.ext hi))
    by_cases hj : i.val < k
    · refine Or.inr (Or.inl ⟨d.symm ⟨i.val,hj⟩,?_⟩)
      unfold B
      rw [d.apply_symm_apply]
      rfl
    refine Or.inr (Or.inr ⟨⟨i.val-k,by omega⟩,?_⟩)
    exact congrArg e (Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj)).symm)
  obtain ⟨a, hsub, t, hr⟩ := incident (m := m) Q hm hd (e 12) B A hb ha inj hc hg
  obtain ⟨p, hp⟩ := assemble (m := m) hk Q hm (e 12) B A hb ha hc hg a t hr
  obtain ⟨_, hs⟩ := rows hl hk hmem
  unfold runRow at hs
  obtain ⟨_, hw⟩ := scanned hs hsub
  exact audit_sound Q G hm hd p hp bad hle hw

end Four

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  exact Four.conclude Four.classified

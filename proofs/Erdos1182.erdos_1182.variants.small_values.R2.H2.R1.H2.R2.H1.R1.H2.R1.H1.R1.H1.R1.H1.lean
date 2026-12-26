import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/365026
-- Related classification: https://github.com/lefttosolve2/open-math-agents/pull/373261

/-
Let v have degree four. Outside its closed neighbourhood the graph G
has thirteen vertices. An independent set there extends by v, so has
size at most five. Every outside vertex x has a common neighbour s
with v. Hence x belongs to an independent set R of size at most five,
the outside neighbours of s. On G together with v and s the ten labels
still cannot be placed. We call these necessary conditions Bad.

Extend G to a maximal triangle-free Q. We only use Q as an upper
bound on the edges of G. Root Q at a vertex of maximum degree. This
degree is at most five by independence of its neighbours, and at least
four by diameter two. On the seven or eight remaining vertices we
classify triangle-free graphs by adding one vertex at a time. Each
neighbour of the root meets this smaller graph in a maximal independent
set. We list these sets in sorted order, with repetitions allowed.

The last certificates discard excess degrees and failures of diameter
two. For a surviving upper bound the tree checker picks a vertex x,
asks which vertices lie in its required set R, and either places the
ten labels, exhibits six independent vertices, or passes to an earlier
upper bound after deleting edges forbidden by independence of R.
Permutations preserve Bad. This descent tests one common G throughout.
All certificate checks reduce in the kernel.
-/

open Finset SimpleGraph
open scoped Classical

namespace Four

def Fit (G : SimpleGraph (Fin 13)) (m : ℕ) : Prop :=
  ∀ i j, G.Adj i j → m.testBit (i.val*13+j.val) = true

def Hit (G : SimpleGraph (Fin 13)) (R : Finset (Fin 13)) : Prop :=
  ∃ f : Fin 10 ↪ (Fin 13 ⊕ Bool), ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
    ¬(match f i, f j with
        | .inl a, .inl c => G.Adj a c
        | .inl a, .inr t => t = true ∧ a ∈ R
        | .inr t, .inl a => t = true ∧ a ∈ R
        | .inr t, .inr u => t ≠ u)

def Bad (G : SimpleGraph (Fin 13)) : Prop :=
  (∀ T : Finset (Fin 13), G.IsIndepSet (T : Set (Fin 13)) → T.card ≤ 5) ∧
  ∀ x : Fin 13, ∃ R : Finset (Fin 13), x ∈ R ∧ R.card ≤ 5 ∧
    G.IsIndepSet (R : Set (Fin 13)) ∧ ¬Hit G R

def Kill (m : ℕ) : Prop := ∀ G : SimpleGraph (Fin 13), Bad G → Fit G m → False

end Four

namespace Four

open Finset SimpleGraph
open scoped Classical

theorem support (P : SimpleGraph (Fin 18))
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (hno : ¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
      ¬P.Adj (f i) (f j))
    (hdeg : ∀ y, 4 ≤ P.degree y ∧ P.degree y ≤ 6)
    (v : Fin 18) (b : Fin 13 ↪ Fin 18)
    (hb : ∀ z, z ∈ (univ \ insert v (P.neighborFinset v) : Finset (Fin 18)) ↔
      ∃ i, b i = z) (x : Fin 13) :
    let G := P.comap b
    ∃ R : Finset (Fin 13), x ∈ R ∧ 3 ≤ R.card ∧ R.card ≤ 5 ∧
      G.IsIndepSet (R : Set (Fin 13)) ∧ (∀ i, i ∉ R → ∃ j ∈ R, G.Adj i j) ∧
      ¬ ∃ f : Fin 10 ↪ (Fin 13 ⊕ Bool), ∀ i j, i < j →
        (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
        ¬(match f i, f j with
          | .inl a, .inl c => G.Adj a c
          | .inl a, .inr t => t = true ∧ a ∈ R
          | .inr t, .inl a => t = true ∧ a ∈ R
          | .inr t, .inr u => t ≠ u) := by
  have common (u w : Fin 18) (ne : u ≠ w) (na : ¬ P.Adj u w) :
      ∃ y, P.Adj u y ∧ P.Adj w y := by
    obtain ⟨A, hu, hw, hcu, hcw⟩ :=
      exists_of_maximal_cliqueFree_not_adj (n := 2) hm ne na
    have hc := hcu.card_eq
    rw [card_insert_of_notMem hu] at hc
    obtain ⟨y, rfl⟩ := card_eq_one.mp (by omega : A.card = 1)
    simp only [mem_singleton] at hu hw
    exact ⟨y, hcu.isClique (by simp) (by simp) hu, hcw.isClique (by simp) (by simp) hw⟩
  have outside (i : Fin 13) : b i ≠ v ∧ ¬P.Adj v (b i) := by
    have h := (hb _).mpr ⟨i, rfl⟩
    simpa using h
  obtain ⟨s, vs, xs⟩ := common v (b x) (outside x).1.symm (outside x).2
  have diff (i : Fin 13) : b i ≠ s := fun e => (outside i).2 (e.symm ▸ vs)
  have ind := P.isIndepSet_neighborSet_of_triangleFree hm.1 s
  let R := univ.filter (fun i : Fin 13 => P.Adj s (b i))
  have memR (i : Fin 13) : i ∈ R ↔ P.Adj s (b i) := by simp [R]
  have ext (z : Fin 18) (hz : P.Adj s z) (ne : z ≠ v) : ∃ i ∈ R, b i = z := by
    have na : ¬ P.Adj v z := ind vs.symm hz ne.symm
    obtain ⟨i, rfl⟩ := (hb z).mp (by simp [ne, na])
    exact ⟨i, (memR i).mpr hz, rfl⟩
  have eq : P.neighborFinset s = insert v (R.map b) := by
    ext z
    rw [mem_neighborFinset, mem_insert, mem_map]
    constructor
    · intro hz
      by_cases h : z = v
      · exact Or.inl h
      · exact Or.inr (ext z hz h)
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact vs.symm
      · exact (memR i).mp hi
  have hv : v ∉ R.map b := by
    intro h
    obtain ⟨i, _, he⟩ := mem_map.mp h
    exact (outside i).1 he
  have hc : P.degree s = R.card + 1 := by
    rw [← card_neighborFinset_eq_degree, eq, card_insert_of_notMem hv, card_map]
  have ds := hdeg s
  refine ⟨R, (memR x).mpr xs.symm, by omega, by omega, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact ind ((memR i).mp hi) ((memR j).mp hj) (fun e => hij (b.injective e))
  · intro i hi
    obtain ⟨z, sz, iz⟩ := common s (b i) (diff i).symm (fun e => hi ((memR i).mpr e))
    have ne : z ≠ v := fun e => (outside i).2 (e ▸ iz.symm)
    obtain ⟨j, hj, rfl⟩ := ext _ sz ne
    exact ⟨j, hj, iz⟩
  · rintro ⟨f, hf⟩
    let g : Fin 13 ⊕ Bool → Fin 18 := Sum.elim b (fun t => if t then s else v)
    have inj : Function.Injective g := by
      rintro (i | (_ | _)) (j | (_ | _)) h
      · exact congrArg Sum.inl (b.injective h)
      · exact ((outside i).1 h).elim
      · exact (diff i h).elim
      · exact ((outside j).1 h.symm).elim
      · rfl
      · exact (vs.ne h).elim
      · exact (diff j h.symm).elim
      · exact (vs.ne h.symm).elim
      · rfl
    apply hno
    refine ⟨f.trans ⟨g, inj⟩, ?_⟩
    intro i j hij bits
    have no := hf i j hij bits
    change ¬ P.Adj (g (f i)) (g (f j))
    generalize f i = u at no ⊢
    generalize f j = w at no ⊢
    rcases u with a | (_ | _) <;> rcases w with c | (_ | _)
    · exact no
    · exact fun e => (outside a).2 e.symm
    · exact fun e => no ⟨rfl, (memR a).mpr e.symm⟩
    · exact (outside c).2
    · exact fun e => e.ne rfl
    · exact (no (by decide : false ≠ true)).elim
    · exact fun e => no ⟨rfl, (memR c).mpr e⟩
    · exact (no (by decide : true ≠ false)).elim
    · exact fun e => e.ne rfl

end Four

namespace Four

open Finset SimpleGraph
open scoped Classical

theorem outside (P : SimpleGraph (Fin 18))
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (hno : ¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false →
      ¬P.Adj (f i) (f j))
    (hα : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ 6)
    (hdeg : ∀ y, 4 ≤ P.degree y ∧ P.degree y ≤ 6)
    (v : Fin 18) (hv : P.degree v = 4) :
    ∃ G Q : SimpleGraph (Fin 13), Bad G ∧ G ≤ Q ∧
      Maximal (fun D : SimpleGraph (Fin 13) => D.CliqueFree 3) Q := by
  let X := (univ \ insert v (P.neighborFinset v) : Finset (Fin 18))
  have hc : X.card = 13 := by
    rw [show X = _ from rfl, card_sdiff_of_subset (subset_univ _),
      card_insert_of_notMem (P.notMem_neighborFinset_self v), card_neighborFinset_eq_degree,
      hv, card_univ, Fintype.card_fin]
  let e := (equivFinOfCardEq hc).symm
  let b : Fin 13 ↪ Fin 18 := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  have hb (z : Fin 18) : z ∈ X ↔ ∃ i, b i = z := by
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (e i).property
  have out (i : Fin 13) : b i ≠ v ∧ ¬P.Adj v (b i) := by
    simpa [X] using (hb _).mpr ⟨i, rfl⟩
  let G := P.comap b
  have cf : G.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap b P).isContained hm.1
  let U := {Q : SimpleGraph (Fin 13) | G ≤ Q ∧ Q.CliqueFree 3}
  obtain ⟨Q, ⟨hle, hq⟩, ht⟩ := U.toFinite.exists_maximal ⟨G, le_rfl, cf⟩
  refine ⟨G, Q, ?_, hle, hq, fun D hd hqd => ht ⟨hle.trans hqd, hd⟩ hqd⟩
  constructor
  · intro T hi
    have hvT : v ∉ T.map b := by
      intro h
      obtain ⟨i, _, he⟩ := mem_map.mp h
      exact (out i).1 he
    have hs : P.IsIndepSet (↑(insert v (T.map b)) : Set (Fin 18)) := by
      intro i h1 j h2 ne
      simp only [mem_coe, mem_insert, mem_map] at h1 h2
      rcases h1 with rfl | ⟨a, ha, rfl⟩ <;> rcases h2 with rfl | ⟨c, hc', rfl⟩
      · exact (ne rfl).elim
      · exact (out c).2
      · exact fun h => (out a).2 h.symm
      · exact hi ha hc' (fun h => ne (congrArg b h))
    have h := hα _ hs
    rw [card_insert_of_notMem hvT, card_map] at h
    omega
  · intro x
    obtain ⟨R, hx, _, hr, hi, _, hhit⟩ := support P hm hno hdeg v b hb x
    exact ⟨R, hx, hr, hi, hhit⟩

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

theorem bad_perm (G : SimpleGraph (Fin 13)) (h : Bad G) (p : Fin 13 ≃ Fin 13) :
    Bad (G.comap p) := by
  constructor
  · intro A ha
    simpa only [card_map] using h.1 _ (push G p.toEmbedding ha)
  intro i
  obtain ⟨R,hi,hr,hs,hno⟩ := h.2 (p i)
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
    ((618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) ||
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
      f i ≠ f j ∧ ((618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = true ∨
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
  obtain ⟨R, hi, hr, hind, nh⟩ := bad.2 i
  apply inspect_sound M k m ih G bad fit R hr hind nh t _ _ _ _ h.2
  · intro j hj
    rw [picked, Nat.testBit_two_pow, decide_eq_true_eq] at hj
    exact Fin.ext (show i.val = j.val from hj) ▸ hi
  · intro j _
    rw [picked]
    exact (by decide : ∀ j : Fin 13, (8191 : ℕ).testBit j.val = true) j

end Four

namespace Four

-- The first nibble selects the vertex. Remaining nibbles begin a prefix
-- tree. Branches have two subtrees, leaves carry a witness or a descent.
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

private def coreMasks : List ℕ :=
  [0xe00813406638020c10908850b04a42912445112446,
   0xc408584418380630503482521290c0391244912066,
   0x8e0a822848b40a48903444641244c0992244912066,
   0xe40889409a1128e01834444a1084c1191241912242,
   0xe40889409a1128a01834044a1284c1191245912266,
   0x640009409a1120e01834444a1284c1191245912266,
   0xe40889409a1128e01834444a1284c1191245912266,
   0xe00889411a1128e0183140421280c1191245912266,
   0xe20889411a1128e0183144621284c1191245912266,
   0xe40858441a1124e0583444121284c1191244910224,
   0xe40858441a1104e0583444521084c1191244912046,
   0xe40858441a1124e0583444521284c1191244912266,
   0x8e0b0824191124e0983444621284c1191244912266,
   0xe40858443204c4e048144456128482191804512066,
   0xe00858443204c4e0483044561284c2191a44512066,
   0xe40858443204c4e0483444561284c2191a44512066,
   0x909b18232120d2e0283144521284ca190a44513066,
   0x2892642892a242e0c832444a1224cc191244513066,
   0xa01a642892a242e04832444a1024c4191240513042,
   0xa01a642892a242e04832440a1224c4191244511024,
   0xa00a642892a242e04832444a1224c4191244512066,
   0xa01a642892a242e04832444a1224c4191244513066,
   0x891b8423110648c4a91144451324c4191444513066,
   0xf00819421a0930492380e1910288c1881145882326,
   0xf00819421a0930492380e1911288c1991145892326,
   0xf00819409a113049130061991280c1991145890324,
   0xf00819409a113048138061991288c1991145892226,
   0xf008194092113049138061991288c1991145090324,
   0xf00811409a113049138061991208c1991145892326,
   0xb00819009a113049138061991288c1991145892326,
   0xf00819409a113049138061991288c1991145892326,
   0x826b882099112849138061291288c1995146810324,
   0x826b882099112849138061a91288c1995146892326,
   0xa60a88221a112849338461a11288c1991144892326,
   0x1863122449113449930061911240c1996146890324,
   0x1863122449113449938061911248c1996146892326,
   0x902b122449113449138061911248c1992146892326,
   0x982b122449113449938061911248c1992146892326,
   0xf00838423204d04923826195128882991900492122,
   0xe00838423204c049238261951288c2991944492126,
   0xf00838423204d049238261951288c2991944492126,
   0x470388623104c849238460a50388c2891844492126,
   0x470388623104c849238461a51388c2991944492126,
   0x860b88223104c849238461a51288c2991944492126,
   0x80ca40ac4084c449438061851248c8994944492926,
   0x70038060cb10d849138061891248c0990944c92126,
   0xa60a06260a224649238461a11228c4992144c90124,
   0xa60a02260a224649238461a1122840902144c82126,
   0xa60a06260a224649238461a1122844902144c82126,
   0xa60a06260a024448238461211228c4982144c02026,
   0xa60a06260a224649238461211228c4982144c02126,
   0xa60a06260a224649238461a11228c4992144c92126,
   0x849b122609224649238461911228c8992140c91120,
   0x848b122609224649238461911228c8992144c90124,
   0x849b122609224649238461911228c8992144c93126,
   0x980a032980a25249838161891228c0992145492126,
   0x850a112a108920e02894c1921308911b1125192236,
   0x470390621902c849238461b11328809b1924c90124,
   0x470390621902c849238461b1132800931924c92126,
   0x4703906219008849238461b11308909b1924892136,
   0x470380621902c849238461211328909b1924c12136,
   0x470390621902c849238461b11328909b1924c92136,
   0x850a80221802c849238461811328909b1924c92136,
   0x850a10221802c049238461911328909b1924c92136,
   0x850980021902c849238461811328909b1924c92136,
   0x850b90221902c849238461911328909b1924c92136,
   0x320212244a02d449038061b11268909b2924c92136,
   0xb20a0a260a02d449238061a112a8909a2924c80134,
   0xb20a0a260a0294492380612112a8909b2924812136,
   0xb20a0a260202d449238061a112a8909b2924490134,
   0x32020a260a02d4492380612112a8909b2924c12136,
   0xb20a0a260a02d449238061a112a8909b2924c92136,
   0x3203c021c302d849438161a91268909b0924492136,
   0xf00838421a009049238261911288909b1924892136,
   0xf00838421a10d049338261911288909b1924c92136,
   0xa6088b0cc290cc49138461a912c8809b2925490124,
   0xa608880c4290cc48138461a112c8809b0924492026,
   0xa6088b0cc290cc48138461a912c8809b2925492026,
   0xa6088b0cc290cc49138461a912c8909b2925492136,
   0x980a032cc090d449938061091248909b2925412136,
   0x980a032cc090d449938061891248909b2925492136,
   0x8248890cc090cc49138061a912c8909b4925492136,
   0xc048c14cc090cc49538061891248909b4925492136,
   0x920a282820b03216138221a11298921b0524292236,
   0x92092409c1b03216138321a91258941b0524292236,
   0xc2080b45242e06860b81a1a512a8921b2525290434,
   0xc2080b45242e06860b81a02512a8921b2425212436,
   0xc2080b45242e06860b81a1a512a8921b2525292436,
   0xe8081b44262e06868980819512a8921a2525280434,
   0xe8081b44262e06868980819512a8821b2525290424,
   0xc8081b44242e06868980819512a8921b2525290434,
   0xe8081b44262e06868980819512a8921b2525292436,
   0xe0081b44262606860b80219512a8921b2525292436,
   0xc0081b45242e06860b81a19512a8921b2525292436,
   0xe0081b45262e06860b81a19512a8921b2525292436,
   0xe8081b45262e06868b81a19512a8921b2525292436,
   0x340330264302d428223622522c6290ab0aa4550054,
   0x340330264302d429223622522c6290ab0aa4552156,
   0xc608c84c108a4c294234a0622ca2908b12a4550154,
   0xc608c84c10824c29403402622ca290ab12a4550154,
   0xc608c84c108a4c294234a2622ca290ab12a4550154,
   0xc608c84c108a4c294234a2622ca290ab12a4552156,
   0xc608c84818aa0a294234a2222ca280ab12a4950104,
   0xc608c84818aa0a294234a2222ca290ab12a4950114,
   0xc608c84818aa0a294234a2222ca290aa12a4942116,
   0xc608c84818aa0a294234a2222ca290ab12a4952116,
   0xc608c84818a20a29403402622ca290ab12a4952156,
   0xc608c84818aa0a294234a2622ca290ab12a4952156,
   0xc608c84818b20a29522422622ca290aa12a4840154,
   0xc608c84818b20a295224226228a290ab12a4812156,
   0xc608c84818b20a29503402620ca090ab12a4952156,
   0xc608c84818a00a29423422622c8290ab12a4952156,
   0xc608c84818a20a29423422622ca290ab12a4952156,
   0xc608c84810b20a29522422622ca290ab12a4050154,
   0xc408c84818b20a29523422420ca090ab12a4952156,
   0xc608c84818b20a29523422622ca290ab12a4952156,
   0x9c0a0a2a08aa1206a14c8a41aca2906b24a0a500d0,
   0x9c0a0a2a08a21206a14c0841aca280492484a500c4,
   0x9c0a0a2a08aa1206a14c8a41aca2806b24a4a500c4,
   0x9c0a0a2a08aa1204a14c8a41aca2906b24a48500d4,
   0x9c0a0a2a08aa1206a14c8a41aca2906b24a4a520d6,
   0xa808a00f0282cc16a14b0a01ac32906b0ca4650094,
   0xa808a00f0282cc16a14b0a41ac32906b0ca46520d6,
   0x3802a02a4288d816a14a8a41ac52906b0ca46520d6,
   0x980a282818b81216914a8a01ac92906b14a4a50094,
   0x980a282818b81216914a8a01ac92806b14a4a52086,
   0x980a082818b8121691488a01ac92906b14a4a52096,
   0x980a282818b81216914a8a41ac92906b14a4a520d6,
   0xc108c04818b80a1651488841ad12104314a4a500d4,
   0xc108e04818b80a16514a8a41ad12906b14a4a500d4,
   0xc108e04818b80a16514a8a41ad12906b14a4a520d6,
   0xac0a142c0682c4d088344a10ac32942b0aa4550414,
   0xac0a142c0682c4d088144850ac32840a08a0542442,
   0xac0a142c0682c4d088344850ac32940a0aa4542456,
   0xac0a142c0682c4d088344850ac3214030aa4552456,
   0xac0a142c068284d088244a50ac32942a0aa4042456,
   0xac0a142c0680c4d088244a50ac1214230aa4452456,
   0xac0a1424060244d088244a50ac32942b02a4452456,
   0xac0a142c0682c4d088244a50ac32942b0aa4452456,
   0xac0a142c0682c49088340a10ac32942b0aa4552416,
   0xac0a142c0682c49088340850ac32940b0aa4552456,
   0xac0a142c0682c4d088344a50ac32942b0aa4552456,
   0xcc09904c4188cc8988b48a508c4890ab0aa4550154,
   0xcc09904c4188cc8188b48a50ac4a10230aa4550154,
   0x4c01904c4188cc8988b48a50ac4a10a30aa4550154,
   0xcc09904c4188cc8988b48a50ac4a90ab0aa4550154,
   0xcc09904c4188cc8988b48a50ac4a80a80a84542146,
   0xcc09904c4188cc8988b48a50884880ab0aa4512146,
   0xcc09904c4188cc8988b48850ac4a808a0aa4542146,
   0xcc09904c4188cc0980a48a50a84a80ab0aa4412146,
   0xcc09904c4188cc8988a48a50ac4a80ab0aa4452146,
   0xcc09904c41888c8988b48a50ac4a80aa0aa4142146,
   0xcc09904c41888c8988b48a50a84a80ab0aa4112146,
   0x8c09900c4188cc8988b48a50ac4a80aa0aa4542146,
   0x8c09900c4188cc8988b48a50a84a80ab0aa4512146,
   0xcc09904c4188cc8988b48a50ac4a80ab0aa4552146,
   0xcc09904c4188cc8988a48a10a84a90ab0aa4412116,
   0xcc09904c4188cc8988b48a10ac4a90ab0aa4552116,
   0xcc09904c4188cc8988b48a50ac4a90ab0aa4552156,
   0x4c02906840a8ca8988b48a50ac4a90ab0aa4552156,
   0x8c0a902850a84a8988b48a10ac4a90ab12a4550114,
   0x8c0a902850a04a8988b40a50ac4a90ab12a4552156,
   0x8c0a902850a84a8988b48a50ac4a90ab12a4552156]

def M (j : ℕ) : ℕ := coreMasks.getD j 0

private def treeCodes : List ℕ :=
  [0x360adba768d3f96626084d3608f46d6bd107175d177abdc4900b25135d83f7541fe15d735df96fa19d69,
   0x859211bb2dd55d0482c73d759dd11aa2d8555d0482c73d55e1bff4dbd84553664c279d5548f052e7d7553664c279d126d7419c1d742553664c279d75305b5747d717533a7f8c1dc7533a7fb37d9553664c287d725637ffb3d747ffadbf5db7553664c287d75e1586bd2d7225e29caac9d5764f8c1ff4d47552350680d1363b0cb208dc363b0f007bd93553901d3b9d725637ffb3d747ffadbf5db755d0482c73d74a669cd4ed84748a2b674bd5747c7d29afd21239214301d174a7c23b2cdc74c651dbe9d9749b94b9e8d306,
   0x852a57410cd8546226aebd85457324dfd5aa10e449fdba9854fa30018d8550549eb8d642fcb6d3cdab85522d65c4d754cd6bca7db75f045a479da98856eb85531d8582610e42d6bf26b9703dbc854594776dd3f34e2b279dc74bd3811cbda74bd367aebd8978546226aebd8550549eb8d85522d65c4d754cd6bca7db98852a83f77fd85507c222cd6bf26b9703dbc852cbd6096d3f34e2b279dc74bd367aebd8978556301d0bd8526bb7de4d78efa2fe6bdc774c4f6742bdb74c4f4dd83d9a48545fc124ed853b45271ad853b45271bd74d4c16241dcba854a26c28ad85457324dfd5aa10e449fdba9851d450f4ed851f86c3cdd6bf26b9703dbc854594776dd3f34e2b279dc74bd3811cbda97854fa30018d85220fa519d79a16629a4dc774aff61f59db74aff46e55d98855050c4ffd8548e27977d8564aefa1edb9852709b4ced748764e7d1dc7682776905d9724546f306bda1b61cb8399d843858d45a745d8564b2d3f5d7481402c6dda9858d45a745d74a5c54689d978565cdc849d8566ef8b66d7481402c6dda9858cde316ed851e89a781da74a5c54689d973380337b9cfdc749bc57169d8749b963849d46858c8d1634d856dffc903d77ae5719cddb8858c8d1634d856dffc903d77ae5719cddb878550b70f13d852e51496ed8531f30223d87748a4c91b5da474947b9ff5dc749259c5b7d9765d8b48bcd3097ad13293d6585865b25c4d8585cdc9afd74dc0ae900d98853b45271ad854940ab8bd75fa1b203cda97480aa2860d83747308ff93db747917cf8ed74064ba2914d4097e4e0f26d6097aa097e5d52855c5bdb1cd8550e90256d748d03206adb75537b9ff9d98855050df5dd855c5c0fe9d85790d4ce0db98550e90256d748d03206adb75537b9ff9d98474699d53e1da1bfdd2549ed774694e7ba0d31273a03af2d61273989b4fd52d4b59157dd210,
   0x35fe00cc85d85308c7cb6d35fe019243dc363b1b5a7dd8635fe00cc85d363daf9ba5d64752974e54cd035fe00cc85d8565d8cbd4d257f002580d2ed2e3c743d29674de48ebf7dc7480912eded874a66833ebd474d744186bd0b3ff832f9c7d747c7f6cc5d274dd558b88dc74d773e1c0d05b2ccf1677dba4061434806d72f115c97c2d31,
   0x4c309a56f9d67a3d08246d8565d866a2d6f837eaadcdcb784e29580bd9767a3d08246d38a24f736adb44c309a56f9d75ce9f37a4d775ed2c7c77d4267a3d08246d4c309a56f9d7552353341d4b67a3d08246d7533cabe40db75546a8c73d975297e2a0dd27175c551be56d84b1c93140cda75ce9f02e8d3374b140272d749ba05045d6363fdbc104d9363b1b5a7dd267c25ac7aed362dba9c4adb363f15e774d93604fe2ecad7363aa0f4efd2175c551be56d874aade9739da74a5c7c8abd305,
   0x655d1cdb22d64c4383546d75e2cae44cd8564c465d5d4d6561fab2bed64655d1cdb22d64aaaad262d75e2cae44cd8575c1e1a769d42750d289997db63946bf3c3da63944644e0d776a67936cbd374dc33b58dd01,
   0x215f2852a77615de9276ab5ded4f2285f6161549f9ef735da75cab69765da6d98b91754e15f2852a77615de9276ab5ded4f2285f61615f22879df5d4402c22a765d434a2647f54c5d7448c8f8369d739a66e875dd7b4b1f1df52156c1d459f614fc480a6b5da6d98b91754e15047a150b5d7c775980b671d7448c8f8369d739a66e875dd6debea0775214fc480a6b5d719a6f80b55d7b783d5c369d739a66e875dd6debea077532ea61d950c84017f22156c1d459f5463b3810af68b68a910d8b5c4c1bd9286f514cdd8a66e3533740dc2b2ec31206c2a16dc3316bb4db31722ea9bae89191f06d3ae734cdd0ebbaf6963e3bea4298463e5b6c2add4be376c2b2ec65ea6adbaa91bbba26d3a94bf1506ebbaf6963e3bea429d40d7676ba86944c8feabaa404808bed3a94bf1506ebbae0efa8f76a299bacc62dd729a50c84013f32ea61d950c84013e1a1549f9ef736154f3446b3615f73b0f6f61572b3f5ff60c5d20895c63369d1ffc3abfb5dd7b4b1f1df5215c0b9e4875d20895c63369d1ffc3abfb5d0196fa573f51d20244bb7b614cdc3716eb94d28642007f397530eca8642007eacc9e602,
   0x2f148ccc5fd4bb4ff4cf8d4b1e39e6e9d8725335b6630d253d166e31d4374a5c7c8bad674aade9739d5714ee0655cd9258c14d18ed2757206a42ad10,
   0x10a8b2bca71b0a4dfc1b99b0adcb8ec47adb58d5ac29b7950acb9b0561aef37329831b4d0ad71a2521b0afa99f3d9aeba6d677bdb6f1f01aecb7b58b0a8b2bca71b0a4dfc1b99b0adcb8ec47adb58d5ac29b7950acb9b0561aef37329831b4ced36cde7efaa70a8b2bca71b0a4dfc1b99b0adcb8ec47adb58d5ac29b7950a8b2bca71b0a4dfc1b99b0adcb8ec47b9470ade0af01db0ac84669d1aed2d5691d5b970ae1e0ea4fb0ac84669d1b66ef37329831b4d0ac7a1514dae955bd2e73b8f65a776c29acecbc989f6fa6a10b1a8b4e85b0acb9b05bbaa7a1a90c15b4d0b22e08f5bb0ad72fe0b7aa7a1a90c15b4caebdbc56a3db8ed36cde867a6e98e68504fa130a8c921519b0a8bf82a03af1246cc93db950ae1b38a8fb0a8bf82a03af1246cc93db9470a8c921519b0a8bf82a03af1246cc93db950ae1b38a8fb0a8bf82a03b4609643bf0629b6ecf9b34265acef5fef1169aaee187ff65fb310afa10096fb0acbb0cd45a6edbc32783b8b0ae0d7c677b0ae056cd7daececcf6d05b970ae0d7c677b0a7fe288b9b6c6e4404df13aa6eb9cd333bfb4e8ffe1d5fda06e6cf2de7bb2ebb308f939b050aa0c9e95db0ac8b8ade7b0b07fdd579af1f01aecb7b58b0aa0c9e95db0a54a85dcfae955bd2e73b8a0f58d6df5d1b70a8c8f071bb0a4e2a7d9faec5e5e1b3db950a8c8f071bb0a4e2a7d9fb40b8bc1c87bdb6ec9f00fe33aa70b1a3188e1aebdbc56a3db8ce23ae6c81b6e98e68504fa05dd7a01d31a730a8c921519b0aa0d01c35af1246cc93db950a8c921519b0aa0d01c35b40ef5fef1169aaf1199b16a7a6ee2be0d51bb6ee187ff65fb30eb35e3a613a50ade0af01da4b096f40e7b672762293edb44a7a2cdc63a6e94b8f9175a0a826bb4ad5b2ecf9b34265b04b09141f13a50ac8b8ade7a4b096f40e7b672762293edb44a7a2cdc63a67e6181e35ba0a826bb4ad5b24b09141f13a46e815125c1b197530eca864200ff8ac90afa99f3d9aef69c72a8db4f00cb73c73a70b06c48457ae98e63ad33b4e94b4a0b9bace9143f8723aae94b7e9393a6080c4752467b280c468ef01b06edf02888ba50b07fdd579aef69c72a8db50b06c48457ae98e63ad33b4e9143f8723aa05e2918f3f9a680c4752467b280c468ef01b0260dec9077a4ea69dee3e3ac8a66eb17,
   0x2cee96cde8d511ab1295ad8513c3176ad51ad5a932ddc97a2c3fc151db7552353317d852cee96cde8d1bf8be6e3dd5350ffd20594d01258eff190da1239206040d4126d4e284dd72,
   0x3623ba117ad855b075167d75100b0921dcb3623bd57bad7552353317d58858df2a74bd36402a1186dc363ffe9e12d863623ba117ad748c53e0e4db363fd658c0d643623ba117ad855b075167d75100b0921dcb3623bd57bad7552353317d588513c3176ad240a077514d7492660413d5b36402a1186dc363ffe9e12d861270de4c03d42126c09aa7cd0097b09701dda097d772f74d376f247c3efd71,
   0x14514eb502f6149af419b361541e0ab9b44b92cb4ccf56a97636a4f72a1d548dddd4f6d2149af419b354514eb502f5d548dddd4f52e1541e0ab9b5d9d75dc5736d2c78e79ba76a1e153377db9f614aa16692b5d548dddd4f6d146b56a4cb7714b947439df5e6159224e66f5d440237c9771d72ecd6e6b61d548d5355f51ed32c8c4c765a15ee86f9e35d7b787bd73684c2a7fd86f509630534d3f5dd7a877abdf65e0338c710b5894514eb502f6151d023d4744b92d3f4bf6151d02a76b6ddd440237c9771d72ecd6e6b61a15c0b87577615ed177bc36151dd45f7f6e1d7b787bd73689630534d3f5de0338c710b589d7a902b79366154a170a7b615b94f837f44b92cb4ccf61dd548dddd4f6c6d875f0e67646c30f8db2b586c308f990b484b92cb4ccf46d875f0e67646c30f8db2b586d8127fd934a933d94870af5d25a7bb0aab10fc69aeaa46eeea7b6837fecb82bdb50ade03ef2ba37febec88bb637eef42ff7b4f2080267f7b0eeaa4123c2fb2ea901741bba4eaccc70a6ba797530eca8642013ec30ade033747af4587f82a3b6eaa46a662fb09647f228b3a6f4b03787fdad0aaaf9c431aec06e21ae9b6e92f8e2139b0e91b2fea79a8e9b15b03e9a6e8e5c7c1afae12f2be2669ac4e91b2fd01ba225c969fa5faf4587f82a3b69647f228b3a6e98facc07bb0f4b03787fdac4b0e9134b9a4e91b2fd01ba34b1ecacba98765432100af950,
   0x857a36ce8bd855b07514ad759ffa2576db9857ae92d3dd855b1735bfd759ffa2576db98858df2a4d5d759c69da1edc75480928c1d86858df2a4d5d75297bd917dc75297b16add85855b1735bfd8538040fa0d75297b16add857552377681db85303089d6d7533aae757dc7552354c77db7533aa24edd864857a36ce8bd855b07514ad759ffa2576db9857c89592dd85601b4861d759ffa2576db98857a36ced4d759c69da1edc75480928c1d86857994a3b1d8577c816d0d8513c56880d9675297bd917dc75297b16add8579c84415cad42752e8818a7da7548090134d385919d30c9d858e2e0487d771c14d2afd648583d3aa08d76a8aad6eedb7536111bf6d675297bd917d5c7552580f64d9857413856ad855076bc89d7552377681db4404a343986dc7552580f64d9754829c1ead62de3e05448d58750fceef9bd22de2739c36da75153e2b90d37857ae92d3dd85522d72fad7552377681db47552091d45d98541723205d750dd65769dc123920a22bd9749b72af9bd8771c15923ad468591fb8b2fd85285efe5ad748cea196cdb47488bbc90fdc126c09aa7cd92de3e01f89d81257ab73b9d65754808d9a7d2757209b7cada48c1079157d31bff65c15bd701,
   0x5af1aa561bd5ac20115d9d74bac4fd27d47608fa2a0ddcb8526bab8f5d6ccc93249dd74bac4fd27d4b5b38f31505dca5af1aa561bd5ac20115d9d74bac4fd27d4b8526bab8f5d6ccc93249dd74bac4fd27d4ba5246cafd6ddc93f75544d4cd74b2fc9c0fd774bda74519da85ac20115d9d74877d9359d474ba220c35da3747c943a1fd2126d73fe82d61270fb84e9d17706b190fed50,
   0x857a7c1fa5d71aab9c89cd768ad7e089dc938821cc741d363b53c257d68857a934c61d71e83c0876d768ad7e089dc974bd045443db74b2fc9c0fd8738821cc741d389faea369d38a32fcaabd768ad7e089dc974bd045443db74b2fc9c0fd8774bc56ad2fd60857a7c1fa5d389fac5253d363b53c257d68714e4919d4d9857a934c61d74bd045443db75b0c763d8d974b2fc9c0fd87363b53733dd0274ba220c35da74877d9359d4769c3f3ee1d185876e087ed8514c2b10bd857d8ce85ed853a542882d672727facfd2fdb77a39c505ed94bb643fd5ed835fe38f68ad074ba220c35da74877d9359d42624d6b65ad153,
   0x855bcfd40bd85726534bfd85702f99eed857ca3d151d855bd3b790db831855bcfd40ed79869ff7b7dc7151d0d4f3d1985787b5a8bd74bd045443db74b2fc9c0fd84c557d92d7d176838e6249d97855d146c3cd85787b5a8bd853b451a0ad79926c83a3dcb857ba21264d8547733ce9db8336409f1702d175b20b7833d97480931621d70856d789822d8559174b7dd85591beccad2dd33162c0dcb8856d7baf26d74bd045443db74b2fc9c0fd87853a540e24d51ad9b9383dc519b34e37ddb51afad475fd875ea40ade4d175ebb2d94ad798571767fb4d097b8f0848db0948cebf0ed8363fb17aeed1363e11c708d775ac9be4c3d90856d7aea82d857d8ce85ed130654127cd177683dd4746d9363b51e5dad06480a3c2b75190dfbcab94362875100df835853a81af90d79946e15b3d88542df54c0d7993b583ddd87151d0d4f3d19853a542882d74bd045443db4c557d92d7d174b2fc9c0fd876838e6249d9774cec4af9bd0853ab000e6d754a6148fcd8856384f7c4d74bd045443db74b2fc9c0fd87858bc99cbcd75ea40ade4d1517cc4d6c1d875ebb2d94ad790979a0138ad0853abd2992d853a542882d77683dd4746d90979a0138ad06480a3c2b75190dfbcab94362875100df835cba98765432100efc6855ba97c5fd8530819ef9d8565d86231d855b075166d1b574bda74519d8780c1e2c27d974ba220c35d3755c69b31cdc6840b7c5a32190df77b18952c4630a09f0a855ce4aa98d85305e28a1d857b74d826d85305fa713d18574bac4fd27db85305fb4e7d12eec9de52dc74bac4fd27db74bda74519d8a74877d9359d3751f900ed8d674aff6d5ddd0781b0526ac39409f9cba98765432100df742,
   0x8526bd066fd6eebd65af5d6e784c117ad6ecb99b4b2d77366f42e4da94b6e784c0fb8d6e784c117ad6ecb99b4b2d5c35bdb3b9da6ecb99b4b2db9786eebd65af5d6ecb99b4b2d6e784c0fb8d5c3551d643d7a386821690ddb437ad0db03c0dc6eebd65af5d76ffcd993dd46eebd65af5d7533a7f9a2d4878c6ea6788dc677b6b77a6dd56eec09078fd256e5b2878d775b73260e2d47ad0db03c0dc6eea201a90d258adf10a4d9256e5b2878d775cb9096eed8747f3b3bcbd409795d8b63dc677b6b77a6dd526ec9c4e716d5a4ce88fcad951aec7a94dd76eec09078fd51aec7a94dd751598176c9d4377255eeb03dc6e939114edd3fc93de0f2d9515d50d2efd7755da86b03d475337bca0ed8754691a2ced3126c0c39dedc67725aceffbd56eec09078fd12b17dbf38d474f690eb41d374ae87a91fd974ae87a75dd72d3e086d37dc74ae87a67cd66b9e907517d5210,
   0x6c3616481cd7bf612f45edc6c88cf1134d6c88cf0e46d47baecdfaeadc6857bcd01bed6c8dbb8a7cd7b2253df9fdb76c89c14e1eda6c56f3e0a0d86c878cca42d6c56f3e0a0d8747ded9936d4377d9fdc03fdc6c878cca42d6c88cf0e46d45cc41376f7d3749e7c6febd80970a3a386dc65857b9eab25d6c8deb5506d7b3f9cbea1db36c878cc790da6c2c2e2ecad46c89c150d0d74a95ebb3bd86c2c2e2ecad47760fb83f03dc6c89c150d0d6c8ba685b8d85af99d4ef8d7749b96b85ed409735aa921dc67b210f6efdd5275494ed5ccd10,
   0x4aa40e0d22d5d05361ee6d250d1d1cded7570c4c8b0d2a84aa40e0d22d6bbf304956d874aa40e0d22d363b19cefbd864aa40e0d22d4b0896e359d896bef770c38d56b93df9658d4097d7c9049d12ee8a4bf80db3,
   0x3fcbffedeed24c156a746d3fbdce6942d7485fff4d0dc0a3fc7f9723cd6bbe974a88d6824c156a746d24c156e9c6d7485fff4d0dc024c156a746d8545fc3937d7485fff4d0dc0a6bbf225588d873fcbffedeed7570c4c8b0da3fbf12b250d7224c156e9c6d6ba80d1b27dc3fbdce6942d6b9298d853d3892b149a2d076ba80d1b27dc7570c4c8b0d2a4bb649ced0d896b8869bab8d11bf1a49950d56b93aee240d41bfd182f32db3,
   0x71b4c256ced7beb7ae3d8dc7694edf528da714e593721d87150edad01d471e70bef67d3fc9436ec6d374b09719cbd075ea43c11edc7694edf528da750d27d3bbd875297d646dd419,
   0x85465cc36ad854588e041d7a7eb1410cd438545fc3937d7574de86d8d87572070f66d468526b95352d7572f94f3eda754a5a376ed876677d55fdd36bf25f1362d658546226ae0d855087b799d3fc7ff400fd878550bec671d8531e8c2c4d3f02a1a374d87755ea0ad26da5858cbce3dcd38a2de50cfda754ac27faed838a0a9a2b7d77534f12500d46bf25f1362d568552915487d1bfd19d36ed475d2e03028d61bf935608dd5c91058a32476b12f73b852720d0b8d8545794e4bd76738b481ed78853b812fc6d85648939b9d8547408f6fd3a7574de86d8d8685643f04a1d7572f94f3eda754a5a376ed86bf25f1362d65858c903050d858f4740a3d772d21aae1d7a8563d0a8a7d754a5a376ed8755ea0ad26da5858c91bbd2d5b3c613c01da749f1edcfbd86bf25f1362d56854573243ad5b3a0c43c9da75d2e03028d61bf935608dd5c91058a32476b12f73b8526bab742d78f611bc99da8526b95352d8550b70bbcdb74bac66a8cda57572070f66d6768f5d8966d3cb6027a45381912f84985527a287fd853b451a26d853b48cf5fd855d146c5bdb897570c4c8b0da6bef795bd5d65b3a0f07e2d7751f948598d4cba987654321012f52854622d484d8550e5684fd855c5bdb11d8531c4920dd4ab1bfe46e12ed76bf01b86f7d53fcc061473d3858e032c4ed1bfe42425ada1bfd11e752d81bfb74b999d76bf01b86f7d53fc740d11ed33fc7f9704dd496bf30116f4d2cba987654321013f61cba987654321014fc0,
   0x5bcda36b19a6ee59afc01a5bcd09da0fa6ee5a44059a5bcd0cf0d7b30765bcd09da0fa5bcda36b19a5bcd0cf0d7a5ba6341111b570e6ee59afc01b0a5c88801ba5bcda36b19b0a5c88839fb70e5bcda36b19b0a48437c4da6ee59afc01b46ee59afc01b1725bcda36b19b0a484386d9a6ee5a44059b46ee5a44059b06ebe688103b36685bcd09da0faa5c3b28405b10ad6bdbf3ba5bc543efd1b4f042dc4de9b25bc56f3209b0ecd3d35241a68c6ee59afc01aed491a53d1a70a70ffe6fdaef4e845e37b46edbc63e13b2ef4e5604fbb06edc4804bba6ea5cb8a0b1da5e187138a9b2a5c3b28405b0ed0490f443a6eeb61e4e7baeef2baa523da8ca5bcd09da0fab6679227abb10ad6bdc643a5bbfd5e441b4eb7cc778e9b25bc0012679b0eb7c3c6d35a68a4c405af15aca5cb9038adaeb9cd63951b2b6679227abb0eb9d57fff9a6eb898b0801aeeb2589d935a8d720fb4df1aca46ee59afc01aa3487c7949a70a70ffee05aea886f8937b437e7c43727b2ea88412ffbb0a34873de4fa6ea5cb8a0b1da37e7ca5869b2ea93c0c799b0a34879ff91a6e9f009797baeea6b03eb3da8cbca254beebaaa5cb9038ada37e7c42ad9b2ea53812451b0a34873d201a6e9efacc703aeea198b793da8d720fb46e9acd786b91f27aa43709ec0,
   0x2ddfbae7e3d1307b1c106d75297aeabcd741307b1c106d41b72f36e6d7641b72f31a0d52ddfbae7e3d1307ae2656d75297aeabcd747552350b86d37570c25a5edc52d23a1fe2d6749d438ccfd592ddfbbad95d1307ae2656d75297aeabcd74754805f026d37570c25b30dc49ded30353d6749d438beed52d29b9b5e8d9875b14a600cd278951c319ed10,
   0x55daa466ded55da3e2d6bd55daa77a22da255daa466ded55dcd06df3d78faf3447bd72655daa466ded55da3e2d6bd55daa77a22da7602ce7885d62075ee652f7bd975e436141bd855da4c2f2cd4229cd7b75db401584ae65d777c0bb00f6d075ee652f7bd975e436141bd8555dcd06df3d258881998ed7557223fdd6d275ee652f7bd975e436141bd8772885c26cd5455911ded5bd12d01cb647db754a2fdae5da55daa77da6d7570c25a31d2678951c319ed07552350b86d9754805f026d855dcd133a5d753dd91fd8d712b18f6562d275214cf93bd676a0d6625bd012d01cb647db7552350b86d9754805f026d84cba987654321017f513,
   0x857bcf2de6d854edd49b4d757206a375dc9854edd49b4d757206a447dc86547ca77bed8551decc6bd757206a375dc96547ca77bed6547c5e100d753f1d68efd79757206a447dc875480624e6db16547c5e100d753f1b1b21d76563e809d3db56547ca77bed853b3eea88d74db7a509ddcb5545f0738cd9769b90c554d874a5c7c6add16547ca77bed6563e809d3db2620acea67d9769b90c554d874a5c7c6add1536563c48214d42584ae33e9da25847da685d6747fd7c9eed02,
   0x4b8eaf2c94d856e5568cbd704292365ed85642d5d72d5a03ecdab4dbca74a7fda2d6d764b8eaf2c94d4bba510f9ed624b8eaf2c94d856e5568cbd8526fe00bbd85642d5d72dca74a7fda2d6d7674d14b4414d207696a76298d87ac449ff61d97a5b81c761d459fb895b62d856606bfded74d39cc18edcb77b680fabada75c5dc81f9d785696d7aabd749d38bb60db74c44f8eb7da75c5dc81f9d75118bb9b0ed207696a76298d87ac449ff61d97812981de9d454b8eaf2c94d4b8eaef7cfd678a8348413d0754805f026d849dab1611ed949b611e5a1d44b8eaf2ca2d7572ec44bfd612f34fedc5db7529c07096da12068e817ad0754805f026d8759a5e3e23d949b611e5a1d4513,
   0x857bcf2de6d7169e78534d7556a24d21dc97169e78534d71e5317490dc8857bcf2de6d7169e9d3aad71e5317490dc879007c4fead978581f03aa6d7169e78534d71e5317490dc8797f2850f2db7932ef94cad75367f666800d74821ffc61d1367f5fb82cd74821ffc61d150f898cb5ddc511a505250d79769b90c554d8857f07c89cd797f2850f2db367f5fb82cd74821ffc61d150f898cb5ddc367f5fb82cdb91bfc588253d875c5dc81f9d75375480624e5da36d463fa82d6751f916f85d45b28c1a13ad02,
   0x68f5d0e701d68f1d9d13dd7a30d149d7d9768f447256cd75b7b1d2b4d4268f5d0e701d68f1d9d13dd416563d3d2d97575480624e6db797f2e6488da687683a7ecd3871fcb743d84151519be6d7253d70cf69d275480624e6db63984c6fe5da668f1d9d13dd68f5d0e701d7552350b86d79754805f026d868f5d0e701d759d201479d7575480624e6db63799ebf82da258770d483d75214cf93bd46399046194d9753aabb208d76394265386d27572ec44bfd5754805f026d85aa7118d66db63799ebf82da6368f5e33c66d74c67a0ac1d97720aa9a73d874ce7f2e34d276c369b89fd575480624e6db63980b89a5da76cdec83ded668f5e33c66d74c45054a5d91b2ad9d5cbd8749b933f37d574ce7f2105db74c45005a5da753aab8a77d6301,
   0x5a08a85334d5a0ad20926d59c1636458d745a08a85334d5a0ad20926d59c1636458d7425a0ad20926d5a08a85334d59c1636458d4755b3d2007c4da75480624e6db5b3d200afdd5a08acf560d75306ec0e5dc95b3d200afdd5a0f1339e6d75306ec0e5dc945b3d200afdd5a08acf560d75306ec0e5dc95b3d200afdd5a0f1339e6d9457845836aefd877f5c48607d75b3ff6671fd2755379a3bada75480624e6db676a5bfd2add3857bcf557bd5b3d200afdd74db7a516fd745a0ad20761d970b47065dcd874db7a516dd274dad840abd55a0f130c21da74cabe48a1db74dad8191dd674c454ed53d301,
   0x856ffcefa0d74c67a0ac1d985663c0799d853b6a077fd7483681546dcb85663c0799d85479707dcd7483681546dcb785663c0799d853b6a077fd7483681546dcb85663c0799d85479707dcdb7374c67a0ac1d92855aa74658d856ffcf351d74dad83fd9dcb8572e937cad5d09e3cca5db78572e937cad762e8b6d99db75c5dc81f9d7374c67a0ac1d9857dd04bd7d7482ce91a3db74a5d35d0bd774d8ae4796d348261365e1d925857bcf557bd75480624e6db8572e4a1aad75480624e6db374c67a0ac1d9788b66c3ddd2857da44476d75480624e6db749b933f37d374bc067dfbd97479423338d251856e5568cbd74c67a0ac1d9855aa74658d852b12f9e5d74dad83fd9dcb85696d7aabd762e8b6d99db374c67a0ac1d955b3f8bcd15d276cdec83ded1664f3b42a2b3c7c16ba633d0560ecbafc63edad693a633d055eeac2937f005deba633d0560ecba633d055eeaba3bfa65556933279db2ea61d950c84077f32ea61d950c8406fc6a15935988035d319e82b0766156a9d19635dfd02b2f274dd319e82b07656149c5da2535d319e82b0765d319e82af7572ea61d950c84077f2a15935973635958f2948174dd319e82b0765dbdce2b5a35614a73cc6275d319e82b0765d319e82af7572ea61d950c84077f29993ccf0ac9a6f565aed41acc4b7a6e98cf41583b30b10e54157aed9bd907bdace9780cfbf7b236aefa964ba6b97530eca8642037f597530eca8642033ee397530eca8642039f6336e24cba98765432101af80,
   0x71e7ae41fbd4b8eba9a6cd4b61eb4b03d842c158b085d776d4133afd753425b0ef0abd6854edb00c3d4b8e630128d76a5bfdfe2d8374dad8191dd174dade6585db6c88cea326d5425b0ef0abd6c854edb00c5d4b8e630128d769161a922d8374c679e25dd174c6802ea9db5aa2006a08d5425b0ef0abd6423e7f7f5fd2dbee89e85d75545ef560d974b8e630128d2dbee89e85d8374c2e9be8fd174c6802ea9db5aa2006a08d5122606ea01d6ca534c320742d474a5a43e0fd02,
   0x71e7ae41fbd71e9380390d7980c8fd69d7471e7ae41fbd71e9380390d7980c8fd69d74b71e9380390d71e7ae41fbd55103ad983d47571e7ae41fbd71e9380390d4a62d74443d771e9380390d26214efb2ed7b42797f2459bbdc797f39fad7da7169eac47bd38725445fcd84b61eb4e87d74b8e403ce2d2773dec7f70dc77298e4894da671e9467c7bd718da56fbdd877299476c0d471e9380390d71e53f6268d2de4c80e97d9777299476c0d45797f2459bbdc797f39fad7da55dbec15d8d784f55d413d94b61eb4e87d7772994733cd471e53f6268d2de4c8d368d97517444e50d42ddfce76e3d757533a7b5c8d275481d1be3d85aa7bf5c07dc6c8d31f7e3da6371e94a58f5d74c67a09efd97720aa9a82d871e93a54a6d71e7b2e427d74a6c14931d447f9ea8767d97571e7b2e427d71e93a54a6d74a5c5d258d74113c83208db471e7b2e427d47cce14d14d452797f2459bbdc797f39fad7da71e94a58f5d74c4529c11d91b2ae56c19d8747eec9875d578a9471a4bdc78a95cbb67da3cba98765432101ff601,
   0x48b9ee2109d1309e7699ed7548062406db448b9ee2109d540ff971e1d1309e7699ed5a6f94b462dba47851da0e71ad1309e7699ed48b9ee2109d7548062406d4bc48b9ee2109d540ff971e1d1309e7699eda47648b9ee2109d1309e7699ed7548062406db2512b4fbe4d7437721cab9acd9539e1a95edd485199bb0edb4a6d5a09d2d675e010cbe5d3772bcbb3d4d9876f90e4c2cd55414889b2ad12da49ba0cd453b8e78d8cd12da49ba0cd453b8e78d8cd7472dc0ca4d4767721cab9acd975dfee08f8d876f90e4c2cd5254148d3d56d7523337f45da5aa2518538d675666377f7d37721cab9acd97547d93c18d876f90e4c2cd5750ed54597d210,
   0x62fcb158f7d24f03ab55ed6f06ddf5ded25a1478366d517b15b7fc21d836f8913367bd74cf2157b3da5c0d022918d3424f03ab55ed74de5fe16fd16c88cea32bd853b4d3f734d4c5412014588d5c2b7f6c95da7567d9d6a6d97567d788d8d5248415e2e0d4251290cfbedcb24f03ab55ed74a1453d2fd136d463f7d1d853b514da88d4253b3e7ea3dc251290ca78db675232f9e2ad02,
   0x5411a0f7fed6f06ddf5ded5412014588d6f6c8f4747dab26f84a3acb5d5412014588d6f06ddf5ded755cb6e531dba5412014588d485180eea5da8315411a0f7fed8547860a9fd5412014588d629d5ed758dab5412014588d74c47f652ada5412014588d3825411a65fdcd5412014588d48a31239b1da85411a65fdcd629d2cd5ebd835412014588d74c42e4901da5412014588d85412014588d32107bef970f60dc6f84a3acb5d6f06ddf5ded51154134d3db797ecf7e91d875563de471d136f820a744fd07b89c7a7a5dc978724b3174d66f84a3acb5d6f06ddf962d2d47a4c297db777dbf76d1d8752d8176b9d1377b6e13dbad07b89c7a421dc6f84a3acb5d5b889dc097d336416115b3d053dae8487fdc978724b3174d656f06e2a51cd7703ab565fda5c2b22ba1dd36f06e2a51cd262392565cda5c0d022918d327b36bcf279dc79f0cef69fd9786ddba7aed677b680f657d5854619eb91d7703ab565fda5c2b22ba1dd376cb56ba10d27b36bcf279dc786ddba7aed66f820a744fd977b680f657d5cba917654328022f8cba987654321022f1047,
   0x54105cbc16d851d9550cbd7bef970939d74540e19cbfad7bef970f60dc785f489535dab54105cbc16d7baae63c72d4374dad840afd974dad840abd5717dc42959d254107a660ed709e00ec74da540e19cbfad74dad840aedc5414cfa8a8da375506c7bbd7654105cbc16d76a0d6603fd4374dad840afd974dad840abd5717dc42959d2854107a660ed6c70aeabedda540e19d221d74dad8191ddc6c6ad8cee4da6c47f23c8dd7654106223f4d76a0d65a18d4374dad840afd974dad840abd5717dc42959d254107a660ed74c71c1ab3da48660b29bcd6407b4b171bd312377e51dfd912377e4e5bd5717dc42959d2810,
   0x540e1b3ce6d5412014588d540e1b430dd5c21604eead8a540e1b430dd5412014588d485180eea5da831540e1b3ce6d540e1b430dd5412014588d48a31239b1da8540e1b430dd54107a660ed8310858465b8b2d6f88c5b580d7a0e1b0075da86f88c5b580d79d0af392fda16f88c5b580d787200cac5da79c6d140d6d2b79efa8612bd379f12f3e02d097a996a8b95d6858465b8b2d6f88c8cc48d77ab13a975da86f88c8cc48d776da7e22fda16f88c8cc48d77b6e14765da7763c9e9d6d2b77b55a60e3d377b6e13dbad075c600af76d977b55a6467d6554107bf172d53b4d3f734d25c2b22ba1dd379ef8abab7d9785f1a3bf9d677b53cba6fd54cba987654321024fc7,
   0x1b2afbe053d853aa5df3fd7549821991d475dd8e963fdcb1b2afe8d57d12da1a9c49d275484ae4c3dca1b2afbe053d854edd5340d7549821991d4b1b2afe8d57d12da1a9c49d2a48516aa165dc88571a01286d854edd5340d48516aa165dc874a5c7b98dd474a60a9263da71b2afbe053d754a2fdb03db7529c0a88bd75480c5d01dbd07523b705e1d947fe917f02d74bc4aef53db75481c8b87d848117d1522d097bfb2dd4db097cbf48e6da75481c8b87d82de134cb46d57480c5d01dbd0092571ffc6d9675d5c2eb2fd31,
   0x48b9ee2135d853fb75fddd4870649d7ed48005a1058d70d105660ddcb778faf2e85ed94870649d7ed48bc1f9028d6cead54932dcb4870649d7ed48c0fcb140db7480007412ed90853fb75fddd78faf2e85ed979052202bfd74870649d7ed74bc4ae689db480007412ed9747f632a21d706248000806efd874ba213945da48bc17d734d74877d861bd748516aa165d2482221ee19d81b3ef9cf15da47574c75a44d1857cd20423d48bc17d563db772887b792d948700d6e21d74851d837cbd749d2c54d3db47fff1c791d974938e7f03d774d8ae46b5d2048000806efd874ba213945da773ce5ec54d4754a2fd329d153,
   0x854edd5340d856d763bdad854f1b1e58d2db4656b93db75857a59605ad8551d2705bd40eb0b43cad81853aa5df3fd78fbab7a50d8857a59605dd77aa54b50bd87853aa5df3fd754a2fda8bd8750d482300d715375480624f5da78faf2e85ed98530998933d7549821991db751f918d2bd7857cd20486d74baef6c6fdb75e010bf84d874877d861bd7751f91586fd17657ceccb9d5312da1a9c49da78faf2e85ed94857cd20423d74bc4aef53db7729404984d8857a4e8292d36a25e1338d87840a3eeb9d57855933076bd74bc4aef53db75480624b9d87535d1a0b0d77570c25a31d3175480624f5da78faf2e85ed98516c2a328d751f917ffcd175bf016dcbd374bc4aef53db74a81fb1ffd712da1a9c49da1244b2ff4dd9468547a29d4ad094e065dd6d8480c5d01dbd1857d8acb43d097b8371f9db09466e32edd8092f790ab7d748022ec92cd174d8ae46b5d3575480624f5da4052538614d9853b5e713fd747f632a21d774dad83e71d5094e065dd6d8480c5d01dbd1747c96833dda74bc4a291ad96cba987654321026f40856d9209c2d857a9a7460d85706a4bb4d856d92dbfed153856d92cecfd751f918d2bd7857cd20486d74877d861bd7751f91586fd17657ceccb9d534857cd20423d85663c0253d7840a3eeb9d57856d9209c3d7535d1a0b0d77570c25a31d318572682154d751f917ffcd175bf016dcbd374a81fb1ffd74675480624f5da518201ddcfd9857a99af8fd480c5d01dbd1857d8acb43d092f790ab7d748022ec92cd174d8ae46b5d3585641d257ed747f632a21d774dad83e71d5480c5d01dbd1675480624f5da511bab5133d9cba987654321026f40c89ab1630527427fbcba987654321027f8c2,
   0x851f6c797fd8565d110c4d63cefab448d7b35f974addb97851f6c797fd74bc84ddc1d768565d110c4d8526db3df7d7b35f974addb98565d110c4d851f90b034d7b35f974addb976fb401e230d7022616171d7b35f974addb974bc4aee81dc74bc84ddc1d763642d728f36d701ca2968ed7bd485bd32dc674f166dc0d9b63cefab448d790ba43cd8db74bc84ddc1d677022616171d76a0d9b743dc766b7f3532db766dee2e63d73a642d728f36d701ca2968ed7bd485b7ecdc674f16608cd9701ca2968ed74dd10013ddcab63cefab448d790ba43792db74bc84ddc1d674aa24785dda77022616171d76a0d97557dc766b7f34d8db766dedec77d77022616171d1b5b109d31dc1b6538efdbdb1b63a397f7d7a3463cefab448d74bd7b498bdb6759458133d675ffe28c30d386fb401e230d7493c86e7fdc7495c64206d974938e7ef4d7120ebfc731d8563cee4f86ed27b0c87bd2ad10,
   0xdf7c636a83aea945fb463b8e037d4091bae037d40399a4ea945fb463b92ea94d392e3aee039452d1da8f5d65b16fa2ebb9c1911da4ea945fb463b8e039452d1da8ff00c104fa280cc07dae1a4ea945fb463b92ea94d392e3ae0df6803c461aeceb5c8559a2df6803c461a92f2281d1da34df6803c461a92f22802b5a2e037e0643ba36ca71dfb7b748ea945fb463b8e037e0643bac9498472d5b6ed04d66aa9b4ed04d669f5a812fcd3967da25a4297f347b92ea94d392e3aedf6803c461a36a73f7f07a2e92790dcffb8e92b8c840db2e9271cfde9ae10a303225b3ae044d87e79aed28774565b6254f04c56da34e044d87e79aecae41fc31b6254f04ab05a29306538d53b48ea945fb463b8ea94d392e3aee037d40399b236a73f7f25a197530eca8642053ec46e044d87e79aea945fb463b8e037d4091bae037d40399a4ea945fb463b92ea94d392e3aee97b37bac1a0e03945277da7986eb85,
   0x5c4a34496fd511b72e68cd754a2fda31dc511b72e68cd2db4656ac1dc755c4a34496fd5c6eeb7344d7905da94ded86e77f7d961d77574c75503d153798947dedbda79052202ecd977405e340ad47b8b94d1d8d05c6eeb7344d5c6eeb7128d86f068c1e62d75c6eeb7344d752dda4925d87535d1a0a1d751aae28755d31798947dedbda79052202ecd97717a55474d474dca7b876d062,
   0x10b203dd4dbae45ee3e033aea945fb287b6f0adb272381b0a9e648ee1a91783c05cbb505bc825158baeb0b203dd4dbae45ee3e033aea945fb287b6f0adb272381b0a9e648ee1a91783c05cbb505bc825158baea290e0cc4af7ae45ee3e033aea945fb287b6f0aa39e23eda91783c05cbb510ae077e52daef54a9670fb05bc825158baeb0b1d94a405ae45ee3e033aea945fb287b6eea9403000fb0ea1a37316daa26eae1852363b90af6fdad95a5b697c497db0b256e1875ae45ee3e033af06a3635dfa03b4a2f937cf19aa917d72a8d5a2eae1852363b930ae4453713a90e0cc4af7b0b215fe881ae49bfa2c1bb4a66d45472e69b06daa9f938fae5bc53aab95a2eae1852363b890e0cc4af7a6d45472e69b06daa9f938faea2f937cf19aa5bc53aab95a2eae1852363b92d0af8c5928fb0af7818b63b0ae4681605b0aa26a1dffb0a2ea3f549debb4ea3f4fb1ebaf0b218202b9aea3f549debb4db6fcb1345b0ea3f4fb1ebaedb6f810a87aaea3f4c662ba2625a992b18bb8da3fb70043b2da3f6d11e1ac8e45ee3e033a90e0cc4af7ae97895db27af6ee7e6e600bb0ee7a9c6b9faae45ee3e033a5a8cbd090db65a8cc960c3b09041798cabaae45ee3e033a5a8cbd090db612fb5f37ddb012f706df83aa62eae1852363b8da4774aeafb2da4bcd06a9ace44b81036bad99bf7b575aae44b81036ba8f8a299febaa2e44b81036bae90f243da1aae8d20b22e3a2625a992b18bb8da3fb70043b2da3f6d11e1ac936eb402,
   0x35dc753d1ad1b20ce020fd749b97d9d3d7435dc753d1ad7732b6d085d42727db0293cd363b0fd81ad7732b6d085d42773ce5ebebdc7732b6d08bdb87568bd29d7d67566933f1cd3727dd39d5ad0363b0fd81ad74ce7f6d9ddb1b6306b13dd74ce7f6d9ddb2d0785b9a5d751b6306b13dd74c45054a5db749b972e45d7772887b6b1d512b1b4bb7bd247568bd29d7d612d0420be8d3789ec665b7d0a1b6306b13dd74d0a9247ddb363b0fd81ad74ba213953db2daa7760a4d5749b97d9d3d471b6306b13dd74d0a9247ddb75ee652e99d7120ec30f35d422d8bea0cd1d67566933f1cd376f32ea86dd0727db0293cd7548062404d26bef768981dc62fc0f6dd3db0939e94769d6091b5bf2a6d31bf7796c98d0a91,
   0x2d488c335dd126d4d8bedd2d4d586b50d75126d4d8bedd753f1d691bd742d342df92bd854f0aef87d2d4d586b50d751270698ccedb1273c2fdbdd422d488c335dd1270698e91d2d4d586b50d751270698e91d753f1d691bd742d342df939d854f0aef87d2d4d586b50d751270698ccedb1273c2fdbdd42112663a6ef5d0126d4d8bedd85192720b4d1273c2fdbdd425aa202bdc6db5aa4a5f894d77523337f47d112663a6ef5d0a126d4d8bedd2d488f4a25d2d498f5de2d574a6aa6fc7d478516756d8ad1273c2fdb1dc126dc2fd35db12706989ffd7126d7283a2d421270698e91d749e471008d77534ee536ad2112663a6ef5d04822a6bfdeda62d488c335dd851975ed41d2d4d561a28db2d49d319c4d7512706e30bdd747dee51f7d72d4889de5ad5126d516213d242d488c335dd75188d2ee0d5747dd33b81d41126d4d89efd048284361c7da2d488f4a25d12706e30bdd1273c8694fd754822a6984dd42d342df92bd766501c41bd512451c0087db1211a94426d422d01458a85d120a971efdd5120a971efdd42d01458a85d21126d4d89efd04822a6bfdeda63126d516867d851467447ad1270698ccedb251b0c7cefadc51b13e1644d47541bfe195d112663a6ef5d04827a15101d648248d4146d38613bc2a4795012fa98,
   0x417b92f86bd6896037d51d1b65e848ffda7417b92f86bd754b6f8682d7552f65c3803d753e2b4353d9152f65c3803d49eb00d9ded9875480abf48db751f9ceb3ad41b6542ed87d07663bd464bd62,
   0x858542df90d257a83190ed7487894073d47481196b91dc92512ca88ccd747dee51f7d45bd0d02976da7851d93e4f0d257a83190ed7487894073d4985464d5442d8526ff77b7d851f6c7ec6d3a747f34ec6dd9c762da69ee6d7674c5371747d51b65b6b41ad2747dd33b81d12efa99ebcfd747dee5f26d374c4833e86da49eedd7b95d97819cb24d3d60947f1d91cd50949d92029d2126d9a0383d18858cde58afd257a83190ed747dee51f7d47858cde58afd762da69ee6d7664c42fa22cdc74c4a395f3da74c5371747d5747dd33b81d12efa99ebcfd49eedd7b95d97819cb24d3d65a09901b66da0947f1d91cd5126d9a0383d181b65b6b41ad2cba98765432102ff3b0,
   0x1244e245dad2d488fa66ed2d2123bb19d5097ada38abd43532f080e2ad1244e2111ad61273c3254ed42097cc0e1a4d912636f94cfd0097ada603cda1,
   0x10af71b08f1b0aeeec820daeed39a9655aeb0adef10d53b0a605f6d91aeeca213999b8aeda2fd280bae90a9dbaa4bfb0a9e15df0faeed39a9655aeaeb39e815d7b6eb40a7594ba850ab6b0535db0a9d68bb19ab48a63825da84eae189521ba2b4a11463c1b6b52d1ea71baf50af332154bb0a74a54635aa33228aeebb64ea7c547803a2a2e11b9403b8a3364aa9d5a964150a78ec83263f530aa45dd2bfb0a6375e185a127b2aa8a7ae824db340707a212ccf83893aa12e523707ba4e93518cb6642063f597530eca8642063f210aeeec8219b0add174f6bb0ab1d266f3b0a62eade4bb6a8972ec4b973a5cb892e5d4972e94b970342b84b9b416c2b6b62f62ec29d4080ce6c2a3ca9915ee39463bae31dcb18ee48c775463ba631dc118ee638,
   0x215ee3611e3615bde21aa7615c57cbb47615e69b71737325d96e90a605f6d91b0ada8e84ffb932ebc857776456bd4d972469bb1d6153b75497f6153c2bbe1f6153c5a28b3634dd8eb0aef369309b0a61175351a9a6e75cc3765c2b6b618166c298400cc7ec4dbb1526dd7196e742855a2d96c2d857776410cd856e8ba7b5d8558e93379d54847a98b32c651030fcbc9a84327651030f757a08b3c2641930f26c509826b4371a2efa2ba0876453c192ef9cba98765432102ef08547958e74d8570973682d856d6c5ec5d853a81019cd728c509826b4371a2efa2ba0876453c192ef9cba98765432102ef0749a8c65b321030fb2ba0876453c1930f5cba987654321030f4cba987654321032f631,
   0x48b7a9bb0bd854798537cd7a5807b7d3da2533395527d74cde62beed274d36057c9da9b2533395527d522ef2d3f1d27a228c6889d76760d2dd7f7dc75c8fcada6d56d227660dfd6cd6778a5bd21b3ef98c45d97487139d03d76b88f70815dc75c8fcada6d54759cf4a916d12d30538a46d6b8664fe96d0760dd57af6da75ee6a66bed9482731f65fd675ebb6494bdc75ec01fd2dd52d3052194cd6cd6778a5bd26b8664fe96d04821b7f223da7487139d03d7480d59b3fdd61b3ef98c45d96b88f70815dc1bfcd071aad547548559086d183,
   0x8581e94953d2d4c410f30d7905269e79da78581e94953d2d4ddaf7b9d752d488c335ed85308ba9a7d2d4ddaf7b9d757ad1740f66da7a36aa7e30d912d488c335ed85308ba9a7d2d4ddaf7b9d752d488c335ed85308ba9a7d2d4ddaf7b9d7517bd7f97832da7bd7f04d55d982d3e60281ad7a37944e63dc75c8fcada6d52d488c335ed5aa5821e71d9760bae5854d512d488c335ed48248d4146d9760bb3c032d57541bfe13bd1832d4c4733d8d01273821a69d412706e2efadb7774dab3d8d62,
   0x8579947140d853031406bd7bb9d28009d74854ee1f2cbd85308ba9a7d75c5e8bd44d756cd6778a5bd42854619822cd857b8d8478d856f7886a9d7bb9d28009d74c855a2d96c2d7bba239c32dc75c5e8bd44d758547958e75d7b91191197dc760bae5f5cd56cd6778a5bd42b8579947140d853031406bd7bb9d28009d74854ee1f2cbd85308ba9a7d75c5e8bd44d756cd6778a5bd426e827e1862d6cd6c2d51dd7bb9d28009d74857b8d8478d856f7886a9d4c856fc37898d7bba239c32dc75c5e8bd44d758571cf30a2d7b91191197dc760bae5f5cd56cd6778a5bd42b87bb95f24e5da7b9adfdf05d9855a2d96c2d7574eb8e39dc6eea976c70d7574eb8e39dc75c5e8bd44d5753f1db835d4777d3c9feaad2855b6541ddd6cd6c2d51dd7765109cccd5b48b74d0893dc6f3981f85fd77796af5f56d2877d35cd116da77d367a1a4d968547958e75d7574cb36bedc760bae5854d56d227bc8bdd7574cb36bedc753f1d90a8d7760bae5854d56cd6778a5bd248551c38536d6e827e1862d759cf4d0abd2b48b757f350dc75c342ee18d56d50acd119d4876091523aada76091ff438d96eea976c70d760bae5854d57663b37d0ed477d3c9feaad27574eb8e39dc6e827e1862d48baf63d4cd5485ba50cc0d448ba3d90fed248b06d55a5dc851ad703eb8da5aa2bd17c1d963854619822cd6e827e1862d6cd6c2d51dd487e1cf163d746e827e1862d6cd6c2d51dd4b87bb95f24e5da7b9adfdf05d96d227bc8bdd6eea976c70d753f1d6916d4748660b29bfd8519699cab9da5a79db7a5ad966eea976c70d6d227bc8bdd753f1d6913d7448849851afd8518e97e644da5a7fd41a49d96eea976c70d1b20a430aed4749a6fbc0cda747bf0762cd91b62fef4d4d863cba987654321035fccb9a84327651034f5cba987654321034f201,
   0x5262672d85d723690d3f1d7682492a27db723690d3f1d75b7b21463db261c67e9a4d742723690d3f1d5262672d85d7548062503d2b16ffd5cadf9dc8592ca6799d723690d3f1d7682492a27db275f9c6f102da74ba25d9cdd4750f5b0381d175e7b94fa2dc9858f247f94d723689e50fd75d728a7c0db27021be709bd2d005fbdcfda2d33468bd6d75701beea69dd1b61be47a5d71bc5ff078bd575b755204bd24723689e50fd75156e2a70db750f5b0327d575151ffde7d4175e7b3b868dc76828eb001d93858f499105d701ca2967fd7021c0b727d7474cfcf4f77d51b652bc2abd21251f364b5d16ffd5cadf9dc74ba504961d97482d1b511d30701bea0471d858d45ab7dd762bd82a39da4165acb501d5749b94c565d4776824d13cfd2701bea0471d723689e50fd7535288379db754aa9e7e0da754a529db0d5749b94c565d4775480624b8d2177196991badc786720cabfd9701beea69dd7664018541d776865a259dd5764fa66fa8d476824d13cfd22620d0310ed14821da1844dc480d81479fd9378610f7f37d068,
   0x52458ca601d8590ef63e6d79a368a136da94c54f29d23d52158cb076d852484c8526db58592d5ffadd4c54f29d23d52158cb076d852484c8526db575e27e0d63da25245920ddfd856b46d73ed7720985a8fd879a368a136da9856b46d745d75e27de5c7d875c3f0961cda5247ccff1dd926523e1d6339d85162b7349d79a368a136da94c54f29d23d52158cb076d8585162b7349d4c54f29d23d52158cb076d8575e27e0d63da2750ca3db73db752b2ec05cd61523d6cf9e4dc5247cd0c4cd76e55ed834dd36e55ed5bc0d04,
   0x854edd4995d701b5cb4c5d74de544a4edc74ab68c16ed74856d6c2a05d8571a0d766d1b3f580c2fd856d6c2a0adb8785181a9b8bd74de544a4edc74ab68c16ed7411b653b37cbd6f9fa455f2d757098ba65dc632bf333e5d8b753dad3185d7574ab68c16cd0854edd4997d851975e8cdd753dad3185d757482ba8877db74ba213865d474b9ff2e26d174cdc67f4ed091b653b37cbd75e05fb0c3db78922f4aa4d71b653b37cbd74c9f61442db753dad5914d7147b8fb4a3cd070064f2bfed126a57b643dc12376c2d63d774ba213865d412733b2f65db126c711f55d14821899716d09a701b5cb4c5d7b66e688e1dc75e0315787d87903e3d5d2d7751f1fe181d16293309a9fd012603895c5d9701b5cb4c5d1268f3f656dc125bc81fd4d712581c5404d147b8fb4a3cd012603895c5d9a68547953228d75e010beb2d87b0b433f57d4753dad588fd185148ee89ed76826b3554db1bf8bda87ed8753dad3185d71bf8bd9b4cd4753dad588fd1574ab68c16cd012731530ded970226c3f3cd1268f95e07dc12733b2a1fdb75e010beb2d8125bcda1c5d7126d4d4831d470226c3f3cd1268f95e07dc12733b2a1fdb125bcda1c5d75126c6272c5d147b8fb4a3cd0126d4d8a1cd9a12733b2a1bd632,
   0x1b64e962f4d1b6688fa52d1b508b28bfdb91b6688fa52d1b64e962f4d1b508b28bfd9b8535bf4f578d12da82e3e5d1b508b28bfdb9762cd6ffecd83535bf4f578d12da82e3e5d1b508b28bfdb9535bf4f578d12da82e3e5d1b508b28bfdb9374811c7fb6d801b64e962f4d1b6688fa52d1b508b28bfdb9535bf4f578d7682492b15d975e010beb2d83535bf4f578d74ba0ac475d974811c7fb6d81b539fb263d3021b64e962f4d1b6688fa52d1b508b28bfdb12da6de132d29535bf4f578d76823d94c6d97547fbf1d2d87675ae42acd23535bf4f578d74b9ff2e26d974811c7fb6d81b539fb254d374ab68c16cd2015360780aefd41b20ceb18ad1309ecaa33d766e3306edd831309ecaa33d74a5f4a04dd801b4970991fdc1b51964725db1b64e962f4d75dafa9565d9766dee2ca1d374a5afc601d021b64e962f4d754238bfa5d9766de29652d374a5a42fb2d041799ec2f5d211b63a37e89d4a1b633d4509d61b6688fa52d419715f83adb7663e00938d3749ba1a298d05360780aefd41b20ceb18ad7663e00938d3749ba1a298d075d63189d7d2753e1cbcf7d11b4970991fdc1b51964725db1b63a37e89d4a1b633d4509d657,
   0x8554f965abd85181a9b8bd751f862814dc751f85f7bcd748554df5c0dd2fae2d6a32d1b3f580c2fd4851bde64edb8785181a9b8bd751f862814dc751f85f7bcd7411b653b37cbd851832835cd7529b54374dc48516aa076d8b753e1126a8d7512da6de132d95212c34049da51d3653a47d651d3b87d7cd351d3b87ad9d02,
   0x8571a0d4c3d1b653b37cbd632b9ff353db88571a0d4c3d1b3f580c2fd632b9ff353db87851832835cd1b653b37cbd632b9ff353db87568bd29d7dc7568f71917d758571a0d766d1b653b37cbd632b9ff353db88571a0d766d1b3f580c2fd632b9ff353db87851832835cd1b653b37cbd632b9ff353db87568bd29d7dc7568f71917d75185181a9b8bd851832835cd1b653b37cbd632b9ff353db8585181a9b8bd851832835cd1b653b37cbd85175680f6865dc75684957a5d742f37b79518d85197637ecd7568bd29d7dc7568f71917d7551b39d6cf6db12da6de132d15144d1ba35d4912f8a7ead7d61b653b37cbd75e05fb0c3db1b653b37cbd5aa0d2cb54db7568bd29d7d575680f6865d4c1b653f1445d5aa0d2be21db5a3838d6c4dc7568f71917d575684957a5d4712da1a9b69d175c69c60b2d912f8a7ead7d6a857bcf2a2cd75e010beb2d876826b3554d512f8fb3082d17af86cd6a0d47682492b15d912f8a7ead7d685216cccefd7bce038283dc75e010beb2d87905220229d776826b3554d576f3dc790dd412da1a9b69d175c69c60b2d912f8a7ead7d6a3857bcf51b9d75dfedfbc5d874ba2cceb4d574ab68c16cd17af86cd3fdd474ba0ac475d912f8a7ead7d685216cccefd7bce23f42ddc75dfedfbc5d879054273d3d774ba2cceb4d576f3dc766ad474ab68c16cd174ba0ac475d912f8a7ead7d6a75dce0c7add302,
   0x855efd4284d1b653b37cbd855e44b4e8d674ec31b95dab57bfa51b7a1dc1309e8cdb9d79c304ad59db7bfa51b7a1dc9790b9959c7d7855e44b4e8d7bfa51b7a1dc76825f9f05d9790b9959c7d71309e8cdb9d762b92c0add7cb58974a620313cfba31b653b37cbd790b9959c7d770226c3f3cd7bdbc48f8adc7909b2d864d73856069ec6bd7bfa51b7a1dc790b9959c7d776825f9f05d33b8734c28c0d4dc5ebc9a1adbb8ed3c9a1ad9f6eb3941431b37ee3397bcda80ebbb7bf6b847ecbb41475877e9a4db96e1c089ba414b5efe946de8771e42e65671f5dd2e884e1976615799ddf575efe946de8771e42e65671f5d44038bf14f65d2e941293f632d625d2988c04f3eaf2ea61d950c840ebcc214606a6e2f46d94ecdf2f5d7817ec30f6ea157bf50a135d780c55e1f62157bf50a1346d94ecdf2f6299efe946de8771e42e65671f5c6d94ecdf2f5e42e65671f5e1460ca0d735d7817ec30f69ee4d1da38b71e25ed13ba35d26dd197530eca8624079ed6b97530eca8624077f397530eca8024673e797530eca8624073e050a30353717a36ca766f97aea9095c7c7b636ca766f97a25b4a91553b654f7f4a36f43b8f21732b38fae36ca766f97af21732b38faf0a306506b9aea9095c7c7b4f7268ed1c5b8f12f689dd1ae936e8b5855f08d8d3d75481c8aa7d8855f08d8d3d1b653b37cbd8a7570d8f373dc753ded777bd71b653b37cbd1b653f1445d7cba98765432103cfb5cb58974a623013af26cba98765432103bf9cba987654021339f3cba987654321039f014,
   0x12d4ca1f5bd51154cca34d55115742169d81307b1ce61d41f637f3dcd71b64e96051d351154cca34d52d2d2a547ed8442291fa2ecd6749729e88d4b23bfa446d74de5fededdcb751152ac0c7d975e2f1aff1da776fb07fe4d61b64d2ed33d351154cca34d52d26108f18d842291fa2ecd75b7319c0dd775be53779dd62d1ff82ec4d91b64e96051d348235cf042d52d488c3de6d8424229cd645ed6753a1b9e8d4b23c069f8d74de5fe0bedcb751151f2a78d9754a2fda31da7765816484d61b64c756e4d351154cca34d52d26108e37d84229cd645ed751f1ccf2dd7752591a1ddd62d1ff82eb5d91b64e96051d348235cf033d52d488c30b7d8472021da22fd210,
   0x8547984ff2d12da82e3e5d12da83aa77d799376f8b4dcb912da82e3e5d65c5db6f31dba8547984ff2d12da82e3e5d12da83aa77d799376f8b4dcb97909397d41da712da83aa77d77d7fa8ba4dc79bfb9e8b6d768547984ff2d12da82e3e5d12da83aa77d799376f8b4dcb912da82e3e5d65c5db6f31dba8547984ff2d12da82e3e5d12da83aa77db97909397d41da712da83aa77d77d7fa8ba4dc79bfb9e8b6d76351157046a1d851154fe1dcd512da88e6dbd77aca9a840dc51154133e5d9792fc6f2f3d71b64e96051d351157046a1d848002c75f3d548547953bd3d4b23bfa446d74de5fededdcb8547953bd3d4b23bfa446d74de5fededdcb751152ac0c7d949524871b5da4b23bfa446d747f36bef5dc51152ac0c7d949524871b5da749b7d9a87d761b64d2ed33d351157046a1d8481ba7529dd570b706058bd48284476a2dc482166d762da75b7319c0dd770b706058bd3637de3168dc3604f2a76bd7647f8bac9a0d91b64e96051d32d4b23ca69d84821710954d5428547954902d4b23c069f8d74de5fe0bedcb8547954902d4b23c069f8d74de5fe0bedcb751151f2a78d948ba33a4d5da4b23c069f8d747f36be14dc51151f2a78d948ba33a4d5da749b720438d761b64c756e4d351157046a1d8481b9bbc4ed570b706cb3dd482843b0e1dc4820b908c1da751f1ccf2dd770b706cb3dd3637de2439dc3604f29a3cd7647f80cfaffd91b64e96051d32d4b23bd3ad84820c33ab3d54482843b0c3d210,
   0x12d4ca1f5bd74ba2cceb4d574c480edbdd87a587b96e9d442291fa2ecd2fb0481626d4b23bfa446d74de5457addcb77481ee8a7dda74ba0ac475d95aefcfdd9bd6760cf25952d374ba2cceb4d52d303faa78d82d30312486d424229cd645ed2fb048dbd8d4b23c069f8d74de544a7edcb77481ee899cda74b9ff2e26d95a570d421ad67574308392d374ba2cceb4d52d303fa997d82d303123a5d474dba8aa9ad210,
   0x854d118e9ed8575b3ac89d4b23bfa446d5f6dae7d96d70b706058bd64325f6dae7d96d8575b3ad6ad706b527a1dd4b1ab8b876d7264b23c069f8d5f6dae7d96d70b706cb3dd647ba9249d1bd2314b23bfa446d854d119141d70b706058bd5360780aefd7344b23bfa446d5f6db0ceacd70b706058bd647b9ebac022d324b23c069f8d5f6db0ceacd70b706cb3dd647b948ba4c2d37b8a974afbd2108547984ff2d8571a0d766d7b9ebae7b7d328571a0d766d7b948bcc57d318547984ff2d7b8a975833d27b8a974b04d106e07b717b6d677aca9a840d4c70b706058bd5f640a670fd775e05fb0c3d275484ae3e3d17ad4a7cff5dca4b23bfa446d70b706058bd6e21100d7bd752dd7f9a85d351154133e5d0475e056448cd275484177acd17a3c930315dc79c238b4a5da95f6dae7d96d71532cafc1d6f69ef3c03d749521951e7d248ba048507d1676828eb0efd374ba504a4fd079a06c571ddccb58974a623013efacba98765432103ff9871532cafc1d4b1a27225bd776826b3554d374ba2cceb4d077d82df07ddc79304011e2d8cba987654321040facba98765432103ef95b,
   0x1b3a4a4f01d790b0d99f4da79003c471ad942be828b76d6769b90b658d374d14b3518d01,
   0x1b1e01ec41d7afbc90941db519c6990cfd91b298c892cd1b62be128ed71b298c892cd1b62be128ed787afbc90941db519c6990cfd96766deef704d374a5b09064d02,
   0x48705ec83ad2db4b84f5dd754a3523a0d642981f37bada748705ec83ad2db4b84f5dd754a3523a0d642981f37bada73749b739886d174bc4afc82d579c304ae36d877f81ccd1bd42de3e73053d749b8172d9d6756abd32a0db3766fdf058d374a45dd8f8d174bc4afc82d509440ae41bd874caa3f012d420,
   0x1b1e01ec41d1b6546156bd74ce61409cdc12b1a6ee49d4b1b6306be41d36bc7a4ed0d74c42e4994da71b6306be41d51721b9458d7536bc7a4ed0d75f4b53d45da874b9ff2ef8d1748374a354dc515c2fa212d45198cebd82db97ad22bcdbcd674caa3e2e1d085641a05ecd36bc7df668d74c42e4994da736bbfad96bd17686907dc2d51bfc9a8b9fd875b758374bd4853b3d33c7d7481edc3dcda36bbfad96bd174ce61409cdc1bf8bda880d51bbba70695d812b1a6ee49d4b762d33ad1dd97663bfd979d674a59d4130d032,
   0x1b1e01ec41d751107bea1db42c953e0eed61b1fe89537d51b35bc3f0dc754858a4fed151af83930cd4751107bea1db642c722daed698585fbf6fbd7696c96b42d57663b37d86d1769d32285dd876a51dc03dd4751107bea1db642c31f4d8d637712d3909d938585fc1e88d74ce8b04a2d5749b7516e6d174d2eca71dd874dad83efdd474ce6cd6ebdb749b8172d9d6748176cebfd91b672c79cfd302,
   0x367497b4cba36c60a65bbaf5a6242213ae36c60a65bbad19b62136faf150af7135befa36419ee683aea59b74995aeb0af7135befa36419ee683aea59b74995aeb0f46040b985b836c60d7c83a5f11ce774fb6ea7f0b9829ae8f4602aed03a436c60d7c83ad0862631a7b6ea946a4e49aeeab940e0cbb0ea3f0c35cba8ea53982825a5530ae1d4224fb0af5001323aed514ac8e9b970af58cafe9b0af5001323aed514ac8e9b96eed0d20fb85aaed3721702db0f02d543e77a90ae341aef9aed37217021b6ed0d20fb85aaed3721702db0ed29d2e2a5a84ed047b2b31b397530eca804268bf470ae1d4224fb0af5001323ae9bcbfc669b970af5d235c3b0af5001323ae9bcbfc669b96ee97895f905aae9a2966dadb0eff0399a37a90ae341fe13ae9a2966da1b6e97895f905aae9a2966dadb0e99547e025a84e973fe5df1b397530eca864208bf597530eca8642087e610ae45c6555a36ca925867af7debfd879b8b0ae45c6555a36ca925867af7debfd879b8a8ef5b5fe667b0f0e3b13479a4f5a46d3c95b436ca925867aeabc219f29b597530eca864208df96ec55e27c95a6e8fe6d7c29a0ac9e7cba987654321044f961,
   0x1b672d76f3d5e3c40f6f4d5e3c41bca6d12da56b575d219851a2f9cdad12da6021d7db85e3c40f6f4d7570d8f375d185610cdb70d75e0315785d275481c8aa5d1861b672d76f3d856117bf53d70d104c459db75b79af4f4d2751f862814d1941302d7068fdc1b672d76f3d8589d42951d7529b4e784d191b672d76f3d8589d42951d7529b4e784d198130af1e805db7ad3121109d61307059673d412fd84393ddca1b672fc809d8589d42bf4d7529b42448d191b672fc809d8589d42bf4d7529b42448d1981308e8a3afdb790ad3aa69d6130726081dd412fda4aae7dc12bbc9631fda75e3c40f6f4d7511c5c336d112b1cc86a5d12da6021d7db1bf931876ad27547fbf295d112b1cc86a5d12da6021d7db1bf931876ad275481c8aa5d1685e3c4bd4bfd76a0ecef9dd95e3c4bd4bfd76a0ecef9dd95e3c4bd4bfd6841302d7068fdc6edd942f23da6edd942c80d735e3c40f6f4d7511c5c093d112b1cc86a5d12da6021d7db0979a0b2cbd2126c5a00b9d112b1cc86a5d74b4560990db0979a0b2cbd2126c5a00b9d1685e3c4e25d5d74d8ae88fdd95e3c4e25d5d74d8ae88fdd95e3c4e25d5d68474d8ba1f4cdc6edd940796da6edd9404f3d75e3c40f6f4d1b5566d422d11b3f2a5f13d81b66fcd6c3d41b5d87e48edc6edd9ee56dda6edd9ee2cad7305,
   0x2fa99a6470d1309f239efd2f76b2b64adca2fa99a6470d7a093985a2da72fa99a6470d1309f239efd2f76b2b64adca1309f239efd7150756568dcb7a257d8562d762fa99a6470d1309f239efd2f76b2b64adca2fa99a6470d7a093985a2da72fa99a6470d1309f239efd48ba274a96dca1309f239efd48ba274a96dcb7a257d8562d76379988bb70fd874ba2ccf94d574ba213945d474b9ff2ef8d151d3ace48ad20,
   0x5f69b5a7a0d7714772929d485716346dcd8542d48b70d75e010bf84d27547fbf2a4d138542d48e13d5f3b4dec5dd375dfedfc97d27547d92fb7d1077ac8bf609d57714772929d45f69d58829d79352b2cd1d04b1e73f069d54a865f2389d489b75e4429fe46594ec2ba6ceaf7ebb31de002ae9ba4dbeccdae8142ba6ceb686bb31d835036997b50a4831693a4db901b3680bbd645fb04eabb8a3b9494ea17d73695866bbfc6a727768b296fa1acfeaa53b9ab6266a6327b2cee1d0d0a85a916e1a2613e473dfaf56a1fe16db00ef5917ec13aaee28ee5253a85f5c5ad465aef5917ec13aaee28ee5253a85f47fe2099b18f568220ae9ad97350eca8624093e597350eca8642093e350a85c0437fa2613e473dfaf44cf8e149b00ef5917ec13aaee28ee5253a85f5c5c5fc9aef5917ec13aaee28ee5253a85f47fc96d9b18f44afb0ac5ad97530eca8624093e597530eca8642093e2e89ea97,
   0x5e33de685fd5a0b7419ebd1b65d4fda9d125604ee28db5a088648d9d1b66a26b3dd191b66a26b3dd125604ee28db8627511c05888d05a0b7419ebd7ad31212cbd66c1f070a9ad0c1b66a26b3dd12ffb2b656d74ce5d65c6d1b12ffb2b656d1b66a26b3dd74ce5d65c6db161b66a26b3dd6c8af190f9d74ce5d65c6d1b1b66a26b3dd125604ee28db6274820123a5d412d973bf58d7548401265d175e054df45d29755c3b4948d874c45be870d07bf02e3281dca753dadf728d75e33de685fd7a7280be39d27511c05888d05a0b7a477bd7bccbd9b69db7696cbbe18d97b948b9f83d87696c96d02d67a7280be39d2749b9348b5d0c768c9a4f10da753dadf728d735,
   0x1308eaf7d0d1307b359d1d1309eb1873da81307e8f5c6d12da83a997d1303210481dbc12eee1dab7d7482d27137db1309eb1873da871307b359d1d74820123a5da12d00e654bd741307b359d1d7a5bdf2b64da7249721c12dc7b577675acd791307ec0c8ed7ac8e2f83ddc77f764f3a9d85e2855e513d761308eaf7d0d1307e8f5c6d12da83a997d12da83a8b6dbc71308eaf7d0d7b577675acd791308eaf7d0d5e2855e513d765e98512f4fd81307b359d1d1b65d11e23da5e98512f4fd874a5eff529d74374c45be870d5093ca9d1fed2122f631fecd10,
   0x855fbc1dcad1309dd376ad1b66a26b3dd7482d27137db861b65d1212fd7939c163e5d91b65d4fda9d7021b392d0d12711a9a19d8b76d9601456d9621b65d1212fd792f924885d91b65d4fda9d7021b45882d097db37d8ad8b76cf310616d91b65d4fda9d7005747476db1b66a26b3dd92615e3c655273d1309dd376ad74d0b633add81309dd376ad62fe456fd5d84b5e3c655273d1309dd376ad74d0b633add81309dd376ad4b91309dd376ad5e3c655273d36407956e1db860946d7ddd2d21239912bc0d107b9572ca02dc1b65d1212fd4194c70cd7d91309e113e4d747f6d8fa1d8747f6d8c1dd4415fc1218dd9759ce42bbcd2750e50abaad1674bb74f0ccd07b9480211cdc71309dd376ad7696cbba94d87696c965fad47b9eaf497ed27b94802e1ed11309dd376ad1b537b8ae0d81b664435d2d40946d7ddd2d21239912bc0d107b9572ca02dc2d260105ccd7385914c0c0dd7988df939ed874820123a5d412ffb2b656d5c39f6773ad859a9d539dbd475e054df45d2974c45be870d07bf02e3281dc790aeb8c07d72d4bfaa639d31b66a26b3dd7bf02e3281dc790aeb8c07d712398fc75ad02d4bfaa639d385914c193cd74ceae81efd874c4505221d47548401265d975403af705d712398fc75ad06c3666833fdc098073355dd3cba98765432104cf2b1a5,
   0x42be31657fe8984ee9bb568db351359eebd69890965ee430db351359eec2be31657febd69890965eb628db2e89097e8db351359ee8da8bc2846ee48db2ea7ed4e8db351359ee8da8b97457ee48db2ea7ed4e8db351359eecc310db2e89097e8db351359ee8da8bc2846ee0db351359ee8da8bc2846ee148db2ea7ed4e8db351359ee8da8b97457ee48db2ea7ed4e8db351359eecc0db2ea7ed4e8db351359eec930bdf8114e196d0db2e89097e8db3525e29e8da8b9d0a0ee3aeb1290bce93a9f082a4ce8c8db2ea7ed4e8d94c50c09ebb8625d122ee48db2ea7ed4e8d94c50c09ecc3acd90c7c1693a864707b868b0db2e89097ea163ab19756c8db3525e29e8d8f459f04ee32b810d9c5036d38984ee9bb568db2e89097eb810d9c9686bb0488418aee4b810d9c9686bad029eef06e310db2e89097eb810da2c416bab87ddb1aee4b810da2c416ba88e02ee76e33924b39cf8e90bdf8114e196d0db2e89097ebda652a52e6c8984f089f26b328c019b8ee309666337d268da8b97537ee2bacd90c9f3e93a864709eae8b810d9c5036d3c2afde0ee568da8b97537ebda66f9cf3ec8da8b97537eae3aceec609ce93a87a2a093e88db2e89097ea5273c7f6e6c8db2e89097ea8db2e89097e90db2e89097e8bbb7bf77d90ed2dc39a2c4c2774ddab5d8b6ee8f6f684c2774ddab5da323ae3076af2ea61d950048d2fcb2ea61d950084d2fc632dcf97530eca804269bf062613ba6ed5ae90402474bb42613ba6ed5ae988a0a443b562613ba6ed5a36cba23c47b42613ba6ed5a369a97dc37b56797530eca8624097e597530eca8642097e3196e7cba98765432104df804,
   0x2f37b953f2d2f37b955b4d2f9f638a06d2fa79d41f1dcb92f37b953f2d54a65b6f5dd9a2f37b953f2d2fac9daf4bd549c2c54a2d654a65b6f5dda972f37b953f2d2f37b955b4d2f9f638a06d2fa26e93ebdcb92f37b953f2d54a65b6f5dd9a2f37b953f2d2fac9daf4bd2f9f638a06d62f9f638a06da97377d4faba69d5773ce5ed89d4749b745126d12fac9daf4bd749bc64013d62fa98d42c8d749bc64013d674c4827ab7db4b948106b1d9a4b948106aad37797e26497d576ffcd97b7d4749b745126d182f893228e9d376935ba10db3772b7051cd92f893228e9d37691b841edb3766b58eaad9377b6725eded5771e5d91fed4749b745126d12fa98d42c8d3772b7051cd975dff04d9eda749b7fe775d64b948106aad30979764ec0d50979764eb1d4749b745126d1820,
   0x1b20cebaa1d2fb11c42efd723f432662dc54af97388bd77ac8bf60adc685d1cc42fd77acaeb8f7d8a554af97388bd771477292adc2f7e72ca7ad5685d1d89e1d771499ec17d82fadbf4bb9d5a471b20cebaa1d2fb11c42efd723f432662dc54af97388bd77ac8bf60adc54af97388bda554af97388bd771477292adc2f7e72ca7ad554af97388bda472723f5d3000db2faea6f1a3d9685d1cc42fd771e80540ad42fb11c42efd2fa3fe4c4ddc25f78e6582d52eea47b370d47547fe43abda8685d1cc42fd2f08d340f2d42fb11c42efd12ffaafedfdc130631427dd513063c130bd412da539e53da82723f5d3000db2faea6f1a3d93685d1cc42fd771e5d911dd42fb11c42efd2fa3fe4c4ddc242d4692ffd52d1fffe0edd47547db80beda8685d1cc42fd2d3e8b6e6fd42fb11c42efd244d8cc1badc2423123ff9d52d15cb8de7d412da514d10da82723f5d3000db2faea6f1a3d9685d1cc42fd1b1a84d143d4704229daf1d81b6711a3d1d236d059102bdb36cdf2f329d930cba98765432104ff61,
   0x1b58d6cd7dd7ad31212cbdc1b630776e1d5f55eb1449d71b630776e1d754864398bd717609108315dc98591e5b46fd1b5ba2033dd786804c63bda51b5ba2033dd1b66a26b3dd786762a847db1b66a26b3dd5a47865fb5a5dd7787191c2d8d842c7b2bf2bd175a053dde0dc7867628de9d96769dbcf3e7d374d37772a7d02,
   0x1b20cde7cfd2fae2d6a50d1b20cf8061d778903e4d4dc51b20cf8061d76fa7064c2dc1b20cf8061d2faf9a45c4dc54a1b20cde7cfd2f89349520d77acaf7dc9d577149ab0e9d4a82f89349520d77d54833c7d5773d3366e7d4754af97388bd723f5d30e1dc2723f5d3000db2f88e73bb7d97be57656a7d62fae2d6a50d77d51d7d5cd5773d08b07cd46694f2a7c9d2f89349520d48bc1880b1d548bb6ab211d4a82fae2d6a50d26201ab636d52f12d40424d46694f2a7c9d485180e253da82723f5d3000db2f88e73bb7d97be57656a7d632fae2d6a50d77d4faba6fd5773ce5ed8fd46694f4f8dfd2f89349520d242d46930dd52d1fffe0fbd4a82fae2d6a50d2455d2e3b3d52d488c31a1d46694f4f8dfd48517e9110da82723f5d3000db2f88e73bb7d97be57656a7d62fae2d6a50d1b1b336588d51b1a8596e7d41b5d90575dd81b493221e9d236c629f59ddb36b1cbbd1bd91b62fef5d4d6301,
   0x13073056a7d130705986fd12aee7bc3fdab13073056a7d12b91033fdd12aee7bc3fdab713073056a7d130705986fd12aee7bc3fdab790ab0e6c8d7612df2c9211d6ef03a3872dc812b91033fdd5f6da389cfda35f6da36242d96ef039e956d575f44c32a3d2755c3765c3d17740af4fd6d40,
   0x5e3b58808fd12b1cbf54ad130bfdcfcdd1302d70914dc55db8d7bcd9d130bd9a896d130bfdcfcdd985db8d7bcd9d130bfdcfcdd854312b1cbf54ad130bd8e2e4d5e3b5eae1fd130bfdcfcdd89130bd8e2e4d130bfdcfcdd9355e3b5eae1fd130bd9a896d74aff21dc6d985e3b5eae1fd130bfdcfcdd85130bd9a896d130bfdcfcdd9130bd9a896d874806ad6f1d53405db8d8c439d12b1cc868ad130c5c34ffd5e3c428f86d5401301a9c004dc12f8d64786d95e2855e531d3b7ad3121028da790ad3a988d77608edc037d27570d8f357d16,
   0x85564a3a2ad1b66a1b28dd7202738c93dca1b66a1b28dd720267394edc79ca455f8cd9789a1bc5ccd7585195f0c2cd1b66a1b28dd720267394edc57a3a39024fd9790a0f688fd74720273858bdb74ac2dbc7ed05541275f29d74dcd5ee96d974db7a5156d754c5708d8ad74afd19ab6d974afd010f6d7175f4a6bbe1da720273858bdb74ac2dbc7ed085541275f29d74dced1b16d974db917dd6d754c5708d8ad749b737e36d9749b71f476d7175f48f8f43da720273858bdb74ac2dbc7ed05541275f29d511babf076d93f34ddb75ad7130c585311d175f48f8f43da126a450a69db6b86750ea1d0867ba405f50bd32,
   0x5548f10703d1b66a26b2dd75107120c4db1851a0cd9ecd12ee846929d6a5548f10703d7570f01fc7d185610cdb61d75f4a6b69bd2755c91e9bbd1a81b66a26b2dd720267386ddb41302d70805dc8556e8a044d1b66a1b28dd7529ccd9dedb18556e8a044d1b66a1b28dd7529ccd9dedb1a130a441865d654b0394407d8130704d0cbd412fd837539dc98556e8a206d1b66a1b28dd7529cb501edb18556e8a206d1b66a1b28dd7529cb501edb1a1308e89581d642c96b0ae9d813071a71e7d412fd991655dc12bbbdcce9d975548f10703d7511c1e670d112b1cc865cd12ee846929d61bf925f134d2755c5a2964d17680005653d8a5548f10703d751f436a31d177985d3901da41302d70805dc6eaaa8a519d96eaaa8a357d735548f10703d7511c1e3cdd112b1cc865cd74a15c9e53d60979951c95d2126c4e6a83d174b5bad513d8a5548f10703d12624b6b0bd177985ae7beda474ce8b0652dc6eaaa87d8cd96eaaa87bcad71b5370bdc6d305,
   0x85564a3a2ad1b66a1b28dd7202738c93dca1b66a1b28dd720267394edc1b66a1b28dd77d55f6712dc91b66a1b28dd77d5483a74dc1b66a1b28dd77d5483a74dc97585195f0c2cd1b66a1b28dd720267394edc57a3a39024fd9790a0f688fd7472027384aadb856066016ad1b66a1b28dd720267394edc5856066016ad1b66a1b28dd720267394edc547a3a66a3e8d9790a3d0a28d7755c91ef01da72027384aadb8856066016ad1b66a26b2dd720267394edc5856066016ad1b66a26b2dd720267394edc547a3a4f774ad9790a25dd8ad7755c7ac263da72027384aadb856066016ad1b66a26b2dd752656ec38dc5856066016ad1b66a26b2dd5475594272ded97544e43c1ed7755c7ac263da72026735cadb8685564a3a2ad1b66a1b28dd7202738c93dca1b66a1b28dd720267394edc1b66a1b28dd77d55f6712dc91b66a1b28dd77d5483a74dc1b66a1b28dd97585195f0c2cd1b66a1b28dd720267394edc57a3a39024fd9790a0f688fd7412eea95622dbcba967854321056f8cba987654321056f62cba987654021355f3cba987654321055f01,
   0x1b631dd063d1b66a1b28dd1b4ec12347dc91b631dd063d1b63bbcfe0d7769912eefd7951b631dd063d1b63bbcfe0d76d0cf592fd71b63bbcfe0d1b66a1b28dd759436da2cca46d6766de65266d374a5a7ebc6d01b20cf537fd66b5e5f76ad1635e70fc44dc635ec38363d5635ec38282d436da2cca46d675f4cba0d3d374a5a7ebc6d0b1b631dd063d1b66a1b28dd1b4ebd39addc48c0fb0364da1b310465fad748b73fca8fd548b734344fd4936da2cca46d6766de65266d374a5a7ebc6d01b631ab99bd1b2ab4014ad77b4d5e916fd9635ec38363d5635ec38282d41b4b356d96d136da2cca46d6126daa2df0d374a5a7ebc6d0b82,
   0x1b631dd063d363b0d6c7ad750c6cd2a5d491b631dd063d363b0d6c7ad750c6cd2a5d49536774fa576d659d23ca15bd0363b0d6c7ad74ce7f7003d4363b0d6c7ad74ce7f7003d41363b0d6c7ad74ce7f7003d47a65b01a5ed175c1e1a6c4d9536774fa576d659cafc1ce9d0b1b631dd063d74b232fc1fd936774fa576d659d23ca15bd01b631ab99bd374079a862d774ce7f7003d474b232fc1fd977826d5340d5749f1f5e2fd1122d4adc4ad659cafc1ce9d0b84bb46a294ad35d8c04ffcd748019069cd7750c6cd2a5d94749b987fb5d1780f99e8b5d536774fa576d659d23ca15bd04bb46a294ad120e9cf0f4d4126c4b4548d12d4e0f7e37d5123037605ed659cafc1ce9d0b59d2c7ad0fd37407973a2d7120ebd89fbd474b232fc1fd977826d4c38d55a0ae932e1da1206a68aa1d1126d6f6cbcd659d23ca15bd0120e9d25b0db832,
   0x1b4ec12347d75f48f8f43d674a9ea6674d0855702d170d748347d5b6dc74ce5ef11ad11b631ab99bd75c1e1a6c4d975c1e01d04d774ce5ef11ad151b631ab99bd75b7b29884d975b7b10ec4d774ce5ef11ad1632bd07116d5475f48f8f43d674ce6a8769d0b1b1f5d566bd1b631dd063d74801cbbf2d977826d4fbcd576f3d9cfaad471b1f5d566bd74801c1da0d7175f48f8f43d674a9ea6674d01b631ab99bd54af975ad7d9374079a862d777826d5340d576f3d9d32ed474ce5ef11ad175f48f8f43d674b96b5e50d0b885556fcad1d2fb10d1163d74db917dd6dc775f47081a8da75709281ecd154a80d8699d1bf8bf33c6da75c184f468d9759bc3b7e8d775709281ecd1554a80d8699d1bf8bf2697da75b755e628d9759b15f676d775709281ecd11bee900718d5475f48f8f43d674a59d1b38d07696a8ee09db85556fcad1d37407973a2d775c947b78dd575bf189c2dd45a0b8b4398da1302d6d367d112631fce59d674b9c1e2c0d0126d4f0834db832,
   0xdb18ee831e8db350d946e8da76091a3ee48db18ee831e8db350d946e8da76091a3ee3bb4c89777ebca8db18ee831e8db350d946e8da76091a3ee3b6867ac97eb8db350d946e8da76091a3ee0db350d946ebaca0db18ee831e8db350d946e8da76091a3ee48db18ee831e8db350d946e8da76091a3ee0db350d946ebca8db18ee831e8db350d946e8da76091a3ee0db350d946eb8db350d946eaca13aae3d6131eb0db18ee831e8db350d946e8da75e9cd6ee3aae48f780ed0d99db14d6ea5de692713ee38db350d946e8da75e9cd6ee0db350d946ed0d99db14d6eba8db350d946e8da75e9cd6ee0db350d946ed0db350d946ea8d99db14d6eba48db18ee831ea629a8b5176c93aae3d6131eb442ab816928ebd788d0e8eee0db18d5ccdeba94e5a8126bba94e66cf26ca8db18d5ccdeba8fce20f26bba8fcee5d26cb91fae97f8eaa3aae3d6131eb0db18d5ccde9b53db8670ebbda6af42206cbbc0dfc8e76abb799608de6a3aae3d6131eb43a1b8ae15ef7517bf4bec4375c575e1c304c51f71dd990628f3f69e2ba19938349d571eb098f5a15ef7517bf4da9edb60875cdb63a83d9f69e2ba19938349d571eb098f5a12ef349513b5d571eb098f59d8b12c6db3632ea61d950084d6bf24bec4375c575d990628f3f69d571eb098f58da9edb609761ebc468747771d0dc5797530ec8a0426b3eb97530eca80426b3e870af7ba9125a5f621bae2baf0e182628fb8ee937b47a5fb4f11ff22581a4e8fe9572ddad0af7ba9125ae900383b41aee937b47a5fb4f11ff22581a4e8fe9572ddad09779a94ac9a6bb8732fd9ace90121366db197530eca86420b5f925f621bae2bae937b47a5fb4e936e3e8d1ace905a67b89b0f5e2343a3bb8e86e2bcba987645321059f5cba987654321059f4cba987654321058f301,
   0x1b4ea9f6c7d755c7ac263d6855702d251d755cb6dbdcdc1b6305187fd7529ccd9e4d97529cb5024d751b6305187fd751f9dcba4d9751f9c41e4d7723f432653d541b20cf7323d85673428e8d2fa7bdb57bd9712eec082a2dc7a65b01a5ed57a65baeaecd42755c7ac263d6b1b6306a3e3d42c8c93c17d71b6306a3e3d42c8c93c17d72755c7ac263d61b6305187fd36a7b7273fd942c8c93c17d77781bf91ced576f32c11bcd47253a13583d2755c7ac263d6b8cba78965402135af3cba78965432105af01,
   0x8542c8f521d1b66a1b28dd720267394edb51b66a1b28dd720267386ddb41b66a1b28dd720273858bdb21b66a1b28dd72027384aadb17202738c93dc7173af6d61d87173af6b9fd67173dfebead37173dfe947d0a,
   0x4bbcd2544ed2fb10d1163d2fb10dd715d4bbcd4a564d1b6728cdcbd32102fb10d1163d2fb10dd715d4c2d297562d27480909b36d0182fb10d1163d2fb10dd715d42a0ffbd52d2747f351852d012fb10d1163d752656ec38d1864bbcd2544ed130b4dd72fd759bae1429d2750d1a9417d10130b4dd72fd1b66a1b28dd759bae16ccd321b66a1b28dd750d1a96bad31130b4dd72fd7480909c17d27480909b36d1077d5483a74d78130b4dd72fd1b66a33df1d759bae16ccd321b66a33df1d750d1a96bad31130b4dd72fd747f351933d2747f351852d1077d5483a74d7130b4dd72fd2e247a1c8ad22d8bb78e38d112b9d4fc2fd78654bbcd2544ed130b4e9ce1d759b0052b7d2750c6cd2a5d10130b4e9ce1d1b66a1b28dd759b00555ad321b66a1b28dd750c6cd548d31130b4e9ce1d7480909c17d27480909b36d10773d336d94d78130b4e9ce1d1b66a33df1d759b00555ad321b66a33df1d750c6cd548d31130b4e9ce1d747f351933d2747f351852d10773d336d94d7130b4e9ce1d253b421b6ad224a27f8d18d112afa6a681d7864bbcd2544ed74a1fec971d01b66a1b28dd49ababe8f9d347e1643e03d01b33b629add781b66a33df1d37d93be6b9d3360ef43bc3d01b1f597e51d72f88a1be86d86542fb10d1163d2fb10dd715d743710e55ca3ac31180ae7ae55caba431180ae7a5a5de692a276a5de6a52b26ba278c2150b23d4876155c0b45c35d7d1bbd9134ca155c0b49475d57168a5934dd0dc430a8591ef89ae99cd1f80ba4e99cbacb6da2e89e30cab94758623015cf5cab95748623015cf4bcba96785432105cf8cba98765432105cf6acba98765432105dfc9,
   0x9779a4a89da5f621a22c7a5f621bae2ba36cd43651ba25b434cbcba64305f621a22c7a5f621bae2ba36cd467be3a258b785e0fa6425f621a22c7a5e6db11d2ba257f7c4bd9a430c9779a4a89da26169bae5fa36cd43651baeb37876fd1a6436cd43651baea1a606fada622573a9f85fa36676c535ba436676c535ba33026169bae5fa36cd467be3aeb37876fd1a6436cd467be3aea1a606fada622573a9f85fa363eb2fca3a4363eb2fca3a3226169bae5fa5c48f43591a45b176f18eda22573a9f85fb30ca9779a4a89da26169d39c3a36cd43651baeb362beceda6436cd43651baea1904ecc9a62255f4d4d03a36676c535ba436676c535ba33026169d39c3a36cd467be3aeb362beceda6436cd467be3aea1904ecc9a62255f4d4d03a363eb2fca3a4363eb2fca3a3226169d39c3a4a76843351a44944ff16ada2255f4d4d03b30c9779a4a89da36cd43651ba935757ce6fa636676c535bb3036cd467be3a6fb277c9efa6363eb2fca3b25ee8870f51b0ca85f621a22c7a26169bae5faeb37876a8ba426169bae5fae9014c7a67a5026169bae5fae8fe95749fa4e94b9d65edb0ca26169d39c3aeb362be7a7a426169d39c3ae9014c7a67a5026169d39c3ae8fe95749fa4e94b86394fb0c9670e08309a363521fb27a68fc2c87883b06c1de87403aca85f621bae2baea1a606a67aaea1904e783a89779a94ac9ae9014c78a5b0e8fe9572ddac28fe32102fb10d1163d2fb10dd715d743710e55ca3ac31180adfae55caba431180adfa5a5de692a276a5de6a52b26ba278c32ea59e150c8416fe32ea61d950c8416fda150b23d4876155c0b45c35d19c650aae05a4a3ae86e2745718c2a1647be26ba278dd0bc4e83e10cba96785432105bf8cba98765432105bf6cab94758623015bf5cab95748623015bf4bacba98765432105efc7,
   0x3ecfdc5ce2d1b63d2ba78d748005d73ada83ecfdc5ce2d1b63d2ba78d748005d73ada811b628424d4d1b63d2ba78d1b256d598edab61b63d2ba78d3ecfdc5ce2d748005d73ad8a474dd8f5192d07b6b9c3a81d71b628424d4d74bd1bb544db74835fd4edd175b7996c42d474dd8f5192d07b6b9c3a81d79855903e5c8d1b125cf640d74d360362dda68eaafc765d6b7491941124d8749146aa3fd11b63d5d140d245a8c0059da7491941124d8749146aa3fd14749152408ed01273bdc73bd777c487ff33d95856d7b0927d8559040026d74dd8f519bdba1b63d29128d81b672ba5d5d18559040026d709fef72bed361c605150dc74dd8f519bdab1b63d29128d81b672ba5d5d1675b758472cd41b672bb304d012732801d1d7762f1a5604d9765990a72ed532,
   0x10b2567ea83a36b34735e1a36c510029da36ce57f141a36b0aa2485b36ec36ce57f141a36c510029da36b0aa2485b72836ce57f141a36b34735e1af6d7387503aeeb6f32d885a92436ce57f141a36b34735e1af6d74e161faeea3f093ec5a8e2a658e62da52236c50849a9a3624c02f2db6364adaba1dab86f23edb5b6bc74cacba3aceb6f0d40d1a4ea3ee3a711a2eed9ef0a44da942563992cefb0b2567ea83a362b6df435a3624be5a49b2d636ce5faa35aef71cc7153b2836ce5faa35aef890ffe67b2eb6ed6260da8436ce5faa35aef890fe409b2ea3eac8c4da8efb2b4136da42ef891067e3b4b0b2567ea87a2563992cefb0b25ac04d7aecb3795e55b36ecdc3005a1aeced4bdca2e5a8ec5780aee1b4ecb3a4ef89ab97530eca80246c1e597530eca80426c1e270b256839a1a2563992cefb0b25b0a75dae922fc9115b36e94bb33861aece9b751a065a8e9000bae75b4e923282249aa36c7a52251a797530eca86240c1e597530eca86420c1e21916ec8,
   0x1b2813bdf8d1b628fc826d1b13bb73ecdca1b628fc826d1b2813bdf8d1b13bb73ecdac62f16e7e4bcd85720b991dd76904bc46cdca74d3776103d601b2813bdf8d1b3b21ed02d7867b47645dba74bd2749d2d081b3b21ed02d1b628fc826d1b126b8748dc1b2813bdf8d1b628fc826da8b2f17801240d7480121568db59c831952ad674bd2749d2d8041b2813bdf8d1b628fc826d1b13bb73ecdc1b3b21ed02d1b628fc826db8a2f16e7e4bcd748162c5fcda62bb98b36ad674bd2749d2d8362b5309a1d402748162c51bd974801212c5d77659bd6c2dd37776e46c51d51,
   0x1b2813bdf8d1b628fc826d1b13bb73ecdca85720a0d5fd74a5d982c2d601b2813bdf8d794fad904eda74bd2749d2d081b3b21ed02d76ce1a985edb3640055f1ad041b2813bdf8d759c95633cda36409c0058d02748162c51bd974801212c5d777be2ec3cfd5857209e5d2d5f2c245950d6f27d466e0d1b65d00975dca035e9fe73f1d6766e3440b0d83fc7b2ae18d451ad254a03d21b652dd123d91b63ddc96dd73faf61f673d531,
   0x1b3b21ecf4d1b2813bdf8d1b13bb73ecda1b126937f2d1b13b70800db7483770189da77be270d7ed177b8f201f6d81b126937f2d1b12687f60da1b126937f2d11b126937f2d81b13b70800db41b126937f2d1b13b70800db1b126937f2d11b126937f2d81b126937f2d41b12687f60da25c1b628fc826d85908a1b92d1b63e212f2d77cea022c2db851b628fc826d77ce9fee04d527a87103d99da748162c51bd11b628fc826d5f68cb04aad541b63de3678d1b2576acaadb748162c51bd1775ea2809ad55144703842d451a5b29be0dac974d3776103d01b6291538ad8591e42e33d1b6532c548d77c3210222da851b6291538ad77c320e7c2d547b1fd2133ddb74801212c5d11b6291538ad672aaccf16d521b652e231cd1b39d36454da74801212c5d1775d51ce44d53f71f48555d23fbee54200dbc74a5d982c2d0cba987654321063f97cba987654321062f36,
   0x1b2813bdf8d1b628fc826d1b13bb73ecdca1b2813bdf8d1b3b21ed02d1b628fc826d1b2577653cdcba81b628fc826d1b2813bdf8d1b13bb73ecdac61b3b21ed02d1b628fc826d1b126b8748dc1b2813bdf8d1b628fc826da8b41b2813bdf8d1b628fc826d1b13bb73ecdc1b3b21ed02d1b628fc826db8a21b63de3678d1b628fc826d1b2576acaadcb1b63de3678d1b628fc826d1b2576acaadcb81b63de3678d1b628fc826d1b2576acaadcb1b63de3678d1b628fc826db821b39d35aa6d1b3b21f04ad75710c8e2cdbc75484c89b4d85f6d0c0899d2a5f6d0c089dd61b63de3678d7720ddea15db7711c5bf34da750c990ae6d6491b652e231cd1b6291538ad1b39d36454dca1b652e231cd1b6291538ad1b39d36454dca81b652e231cd1b6291538ad1b39d36454dca1b652e231cd1b6291538ada841b2576af4ad1b2813c06ed757272e180dac7549b3a1e8d8672e574c25d4b672e574c27d61b652e231cd75e441f778da751f900ef6d627be5dc50fbd9777cf421927d5cba987654021364f3cba987654321064f01,
   0x3ecfdd04c1d1b2813bdf8d74ba21e304d943ecfdd04c1d1b2813bdf8d74ba21e304d9411b2813bdf8d4822c666ccd9848226cdd37d0126c596e98da126c3b24e1d7126c231843d5126c0a630bd32,
   0x50b6abe69fd1b3b21ed02d74a5a2759bd7150b6abe69fd1b3b21ed02d74a5a2759bd7181b3b21ed02d50b6abe69fd74a5a2759bd1721b628fc826d1b126b8748dc7482d3e937d7672e5773b6d8b2d47bfcdacd74ba379e70d65f6a834ee4d82d47bf07fad24586b84dbda245a0b0ca1d724329c6469d6750fc7f830d8b9858c8b74b9d7497322d08dc2d4d33584bd177c320e7c4d81b63e212f2d76d95549feda12719d4758d72d4d33584bd12d984528e3d8277c845eb6adb775f4192f6d95854f87fb19d7481346bdfd61b652dd123d176919bb0e0d82d4d383fead766dec728ad77481346bdfd61b652dd123d11bee900a9fd82762bcc959edb76826049a4d97659a41248d53cba987654321066f04,
   0x1b628fc826d85243a37b1d1b652dd123d101b628fc826d856e35ba36d74d00c4446db1b652dd123d10885243a37b1d765982c08dd11b3b21ecf4d2d4c9cf8f8d0851b628fc826d856e35bdbad74cfddeb0adb1b652dd123d174c7562fa0d801b3b21ecf4d2d4c9cde98d077c320e7c4d8541b628fc826d8534e88f6ed74c5986a7eda1b652dd123d10979512f7dd8097951151dd401b3b21ecf4d2d4d33657ad01b3b21ecf4d0979512f7dd081b3b21ecf4d097951151dd0452857c9f31bcd1b3b21ed02d85881e2ac9d1b652dd123d1081b3b21ed02d85881e2ac9d1b652dd123d174c67add86d8041b3b21ed02d857c9f31bcd096f22134bd8096f21f8ebd40274917fd4eadb74917f0f38da71b0c6d1b6d5c74ba379e70d974a5d982c2d7762ceeec15d36,
   0x2d47bf07fad1b2813bdf8d2d2932772cd961b2813bdf8d2d47bf07fad2d2932772cd6981b2813bdf8d2d47bf07fad2d2932772cd65f6a834ee4d8942d47bf07fad1b2813bdf8d2d2932772cd961b2813bdf8d2d47bf07fad1b628fc826d6981b2813bdf8d2d47bf07fad1b628fc826d61b628fc826d89421b628fc826d1b13bb73ecdc7a5a40f7dbd95f6d0c0899d2a2d47bf07fad74a5d982c2d6672db513d1d22d47bfcdacd7890277e99db79c05be8e7d974a5d982c2d61308fefc7cd2a7cba987654321067f0697b8ac34521068f5cba987654321068f31,
   0x1b63de3678d1b628fc826d1b2576acaadcb1b63de3678d672e578e14db81b63de3678d672e5773b4db41b63de3678d1b628fc826d1b2576acaadcb1b63de3678d672e578e14db81b63de3678d672e5773b4db427533ca0583d75f6d0c089dda77ce9fe0d5d566d5f977e2d4a87478ecbd769d1aa9f7dcb75339f474bd666a6c3a2f4d750f3cba81db866a6c3a2f4d750c85b4b9db37e9cdc634d8437f54cbf41d27533ca0583d7762d1d4551da765982c08dd5366d802bc38d4a87478ecbd74d2d528b7dcb74a5d982c2d666c550f514d36409c005edb866c550f514d36409c005adb361f85f3b1d84362b04ecbed274a5a2759bd7748162c51bda74914459edd51b652dd123d301,
   0x6cec87b3d346ca04ef7e346c4eedcfb3686c49a4dfcb46c4edc20036ddd82daf42369c6ad4b00f361c6adf809d351c96130b4a349c9615bf6db4572150b839eb746d8a3f209b5df3a7fb8135486d8a3f209b5df3a7f83575446d8a3f209b57da32c7c2b5606d8a3f209b57da32c12ab5506d8f78d9e346c95dab2ab6c6d8f78d9e346c95dab2ab6e1dd7a8a026b546d8f78d9e346c95dab2ab6c6c49a4dfcb5530d53d5236c522a715b0a48c1bcd5aef86420445b0a36c522a715aef8641cf85aa836c522a715ace55599e2daa436c522a715ace555983cfaace5b6a27a3a4236ca5c4639a3673a6c8a9b4eebaa39c89aa36ca5c4639a3673a6c8a9b4362773d491aa436ca5c4639a3673a6c8a9b4362773d491aa38aa9ebcba98765432106af97cba987654021369f3cba987654321069f06,
   0x1b652dd402d1b4db6b845d1b169c7f72d1b539b1bb7dcb91b169c7f72d751209937adc61b652dd402d7575808620d981b652dd402d7575aedf20d941b63cc3cdcd5aa0de4852dc1b3f289aa3d9a1b652dd402d1b3b215bedd9130896b1e3d65aa435dcc4da77570928573d374b8ce9acfd02dbe64837dd52,
   0x36d32e6dcbd5aa3957769d130896b738d7ab36ee786dca936d32e6dcbd77ce9fe0d5d97130896b738d7533b673e9dc536d32e6dcbd5aa3957769d130896b738d36d32ff92fdca936d32e6dcbd77ce9fe0d5d97130896b738d7533b673e9dc5374914459edd17b4c76c9aed636d32e6dcbd755546ba99d974919404e4d536d32e6dcbd755546ba99d91b1656f998d5374914459edd17b4c76c9aed6836d32e6dcbd755546bde1d9749165aba8d536d32e6dcbd755546bde1d91b16491206d5374914459edd17b4c76c9aed636d32e6dcbd097e3c4502d9097bbf2b32d51b65f238b9d335c7f0d535d174c64d3a63d6845aa3957769d5a6117ed95da65fc3235d2d7533b7fae8db5a598430dbda74a5ae0bead9774914ff03cd55aa3957769d5a6117ed95da2e572711cfd71b165e98d2d5374b8b8f9b3d175cb91513ed65aa3957769d5a6117ed95da095874139ad975dff1d67ed70928060f2ed575e7a6890cd336259cb35dd1097966243bd685aa3988e31d5a6117ed95da095870fc96d975b7358322d7092802f82ad575beea1b8cd336259cafd9d1097965ef7fd609797bd357d8420,
   0x38a18764f0d85204e0b09d130896b738d6f10c7dbc9dcb77c320e7c2d97130896b738d77020f6b0edc538a18764f0d85204e0b09d130896b738d38a189b606dcb77c320e7c2d97130896b738d77020f6b0edc5377c2166722d6749165aba8d4857166f7bbd85850110c0d130896b738d6f2f0d3eb6dca7781f38bb67db79628ca3eed974919404e4d55cce984a13d130896b738d6f2f0d3eb6dca8585b6b349d130896b738da74b021d5c7bdb4ae7462c61d91b1656f998d5374c64d61f0d6363c946283d4838a18764f0d75cbded263d774914ff03cd538a18764f0d75cbded263d71b165e98d2d5374d07c39a4d6749165aba8d45d077b39ddd36409fe855db36400a4b2dda75dfef8748d975cbded263d774919404e4d575e7a6890cd324198a8841d6361d82d6c4d48238a18764f0d7533ca0583d774914459edd538a18764f0d7533ca0583d71b165dd311d5374d07c2c75d6749165aba8d45d077b39ddd36409fdb26db36400a4b1eda7547daba68d97533ca0583d774919404e4d5754ee4b34cd324198a8760d6361d82d5e3d487af32d33f6d210,
   0x130896b738d8542e0e7add1b3b21ecf4d55dbe8d5ced9a77155eca54d76130896b738d7682760510d63130896b738d74ba379e70d60775ea2809adc5f68cb04aad41307335320d5f2bc1eb9dd977cf425b14db7659d26b84d374919404e4d0775ea2809adc77155eaff6d4875ee0893a1d2755546bde1d15,
   0x1b3b21ed02d1b652e231cd1b6291538ad1b39d36454dca71b3b21ed02d1b6291538ad1b652e231cd1b39d36454dac761b3b21ed02d1b652e231cd1b6291538ad1b39d36454dca71b3b21ed02d1b6291538ad1b652e231cdc7681b3b21ed02d1b652e231cd5f546b09f8da75cbded263d6721b3b21ed02d1b652e231cd5f545f73a9da7533ca0583d6672db513d1d2711b628fc826d1b126b8748dc1b2576af4ad67c2b70eecdc783fedc624d675b7869f5dd2751f71d27dd17672e5773b6d8b130899ce00d1b3b21ecf4d77c320e7c2d76775ea2809adc77c320e7c4d877ce9fee04d277ce9fe0d5d177cf4240b4db55f14185814d130899ce00d76919bb0e4dca5f14185814d130899ce00d76919bb0e4dca77682760510d676919bb0e0d85f14185814d762d1d4632da75beea431dd775cbb4142bd676919bb0e0d825f14185814d762d1d4551da7526286d5dd775339f474bd676919bb0e0d837f7a4622ed21762bcc959edb7659a41248d535f16219c6ad130899ce00d74c7562fa4dca5f16219c6ad130899ce00d74c7562fa4dca774ba379e70d674c7562fa0d85f16219c6ad748162c5fcda74a5ae0bead774ba379e70d674c7562fa0d825f16219c6ad748162c51bda74a5a2759bd774ba379e70d674c7562fa0d8362d5c8fabd217480121568db749165aba8d51b63ddf0fad30cba98765432106ff94,
   0x5f14184caed857c9cdcd7d1b169c7f72d74ce6130e9dcb91b169c7f72d366abf4592dc65f14184caed48bb815aa2d985f14184caed24f09c22ead9412c5df42b6da751f9001d6d7750d78dac8d078061acab3d51bf77addbcd32,
   0x855c940de8d1b169c7f72d7803a785b9dc61b169ecfa8d1b169c7f72d7733ec0162dcb1b169ecfa8d3890670133db941b169ecfa8d1b169c7f72d65617bff22dc770211b7fbd4b1b169ecfa8d1b169c7f72d65617bff22dcb79c87ec6b1d498855c940de8d1b169c7f72d7803a785b9dc61b169ecfa8d1b169c7f72d7733ec0162dcb1b169ecfa8d1b169c7f72db941b169ecfa8d1b169c7f72d65617bff22dc1b169c7f72d4b1b169ecfa8d1b169c7f72db1b169c7f72d49827533b673e9d51b16a06696d7533ecc870dc77c44e48ced912c5df42b6d27533b673e9d5a1b169f7a48d728403db77db775ea2809ad97533ca0583d61b169f7a48d426e09974fdb775ea2809ad9130896b1e3d627533b673e9d51b169df0a4d7533ecc870dc728403db77db2da0090214d62dc5ed9c42d913085cc429d224f07164c0d5a7857a983882d6f14ed2eaad76a882a25bdcb857a983882d6f14ed2eaad76a882a25bdcb975339f474bd62f0fe40948d485850c7f82d750f3cba81db7547fd7d55d975339f474bd62f0fe40948d487b11ba8616d27533b673e9d56f14ed2eaad2de55f7b36dc2dc5f216d2d92d992320a6d62de081bad0d471a9f71e97d812e9a63e63d27533b673e9d5a85850c7f82d762bb6ff0ddb2dbed26631d97526286d5dd4754ee4daddd82d991e7e4dd61302f992c1d25aa2f31e74d52de0683e29da73857a983882d6f14ed2eaad74de3d211bdcb857a983882d6f14ed2eaad74de3d211bdcb92d47bfca1cd62d47a5a2a8d485850ca70fd750f3cb7dedb7547daba68d92457aebc10d62d47a5a2a8d487af32d33f6d22d478450edd56f14ed2eaad748204fd6ddc74c42fc8b7d92d47bfca1cd62d47a5a2a8d471a7edda41d812e9837b76d22d478450edd5a85850ca70fd747ffc7ed7db74a5a2759bd92d47a5a2a8d4754ee4b350d82d47bf1f7cd61302f96b34d22d478450edd52dde5ed246da71b6211b511d301,
   0x12c6286376d130896b738d130899ce00d4a77355806d87733b8d109d57696be8224d374ce801b84d04b8571443771d8585b6b349d857166fa5ed8585b6b6cdd3407b6d3bdc97db852027b1aad6f10ee37cbdbcba947658321072f8cba987654321072f45c56b79a8432105cfac1b169df0a4d7a9f35ae19d37a9f561fc3d085881bd7a6d35e9fc2c86d374917cd846d0c56b79a8432105cfac852460de6ad7a9f561fc3d07803a785b9dccba94765832106ef8cba98765432106ef45654f5b42c40debd56c2bdb9bcc96baf3d3584eec3adf75218eea1bae5ef6931eb42bdcb1e3febaf3d344886c3adf750dc86a3a67e1d3cb6b65d4c3b2a1890367980d8b4ef8526e2b5bcd4219082e7e65d4c3b2a0091b8f9e5d4c3b2a189038f8532a7af2ea61d950c481b7d4b2ea61d950c841c3e616206f9367615edcde64b5d53b936b7761d498a1b57750dd4cf28160f5a15ee58f1ff5d53b92cd4361d498a1174351d33ee0451f5b2ea61d950c841b3cc06c5a77c293715ade6a10c84173f32ea61d950084dc7cf2ea61d950c841c7c2b2ea61d950c841c3e5953d797530eca86420dbeb196e217,
   0x855a8ab282d8559de7d55d74dd0447a0dba8551dc53a8d853bfeebc9d6bcd8d2336dcb5111e520a8da9852708d830d8526e7ba27d74dd0447a0dba74dced1b02dc74816398ebd98855a8ab282d8559de7d55d74dd0447a0dba8551dc53a8d853bfeebc9d6bcd8d2336dcb5111e520a8da9852708d830d8526e7ba27d74dd0447a0dba74dced1b02dc74816398ebd9851b621fa7f3d21b6211c240d1859291f835d1b6258eb2cd0750e251ef3dc511bad810cd1b62568e9ad03f2e52973adc74dd0447a0db3f32b18b62d9a3f32b18b17d51b621fa7f3d21b6211c240d178592062783d1b624af84bd08581ddc94ad1b624af84bd0364153dab6db3637d28de8d8c85778caffbd1b624af84bd0363aeb7aabdc363f4a6ed3da3619453ac9d892f0ffbfac7d51b621fa7f3d21b6211c240d16bf3cdd487d511bad810cd74dd0447a0dba79e1a47a05d91b624af84bd0750e251ef3dc3f32b18b17d51b621fa7f3d21b6211c240d1768587ee3498d1b623557f1d06bf3cdd487d1b6233cbadd0245a85a198dc74dd0447a0dab750fc4815fd9245a85a06cd51b621fa7f3d21b6211c240d1511bad810cd750e251ef3dc770acc80abdb770d6807e6da750fc4815fd91b623557f1d0245a85a06cd51b621fa7f3d21b6211c240d17511bad810cd7bab1ba17cdc6bf3cdd487d74dd0447a0da245a85a198dcb1b624af84bd05144ea1a35d9245a85a06cd51b621fa7f3d21b6211c240d16bf3cdd487d511bad810cda1bf1f513c2dc1bfdce621cd90979ac392bd0245a85a06cd51b621fa7f3d21b6211c240d17643,
   0x425009d3b9d53770f56aed360f3da401d974dc4b0a45dc81bd81a4aefd51594850f5d91b623557f1d33640c10eefdb4260735b74cd85655dbfc5d3640c10eefdb41b6211c240d31bfdee0f03da363eae848fd81425009d3b9d53770f56aed360f3da401d974dc4b0a45dc82d47a7f3cdd42d47845e1cd15126fd176b8d61b621fa7f3d21273aa5ef3d70,
   0x10ab5156505b0ab3bcfaabae905a8214db750a4e11b061b0a4dcf744fae905a8214db74e9b896148bb910ab5156505b0ab3bcfaabae905a8214db750a4e11b061b0a4dcf744fae905a8214db74e9b896148bb90a36c46aafe3a836c4238481a30b17a5f619a36c4b1d659a10ac68e6245a36c4ae9035a07e536f097db67e69bb70a9b190ada8b49a7a36c4ad1d35a07e5ca52e75b87e424b23c5b745e2013db51aa36c46aafe3a836c4238481a2f0b240c4f07a36c495f097a10b03bb9619a36c495f097a06c82a7b571b66c68487861b185e1ff7f58faa36c46aafe3a836c4238481a30b17a5f619af4f0bb588db424d8af9369a0e12dfb674db85e1ff7f58faa36c46aafe3a836c4238481a2ed0b03bb9619a36c43f4fe7a024e7bddbe7b624e7799471b024e729493faa36c46aafe3a836c4238481a30b03bb9619a24e7bddbe7b624e7799471b024e7423535a024e729493faa36c46aafe3a836c4238481a2d0ac68e6245a24e7bddbe7b624e7799471b024e754bde7a024e729493faa36c46aafe3a836c4238481a237fb8722e1ad91356cea26480ebf4e50aa3b8a751b0a77fdd793ae9bcbfc48db970aa3b8a751b0a77fdd793ae9bcbfc48db96ae90196f4afb036c4238481a30aef4acfc7a36c4b1d659a10ac68e6245a36c4ae9035a07e536f097db78e90196f4afb05e2013db51aa36c4238481a2f0ac68e6245a36c43f4fe7a024e7bddbe7b624e729493faa24e76ecf19b036c4238481a30ac68e6245a24e7bddbe7b624e754bde7a024e76ecf19b024e729493faa36c4238481a2e436c46aafe3a90aeeee1dbfa36c495f097a06c75d6f557b86c1e7b4803b06c7d50bb97aa36c4238481a2f3c348f40bae36c46aafe3a997530eca86420ebe4d629ea93,
   0x3f8726bbadd5a4d02261ed74afd191dcd874814bc00ada93f8726bbadd854fc5422ed852708c7d5d74d88f8778dcb74afd191dcd874814bc00ada903f8726bbadd5a4d02261ed74afd191dcd874814bc00ada93f8726bbadd854fc5422ed852708c7d5db74afd191dcd874814bc00ada9051b6211c240d15a4d05719ed5a4d02261ed7480a987b8d874d88f8778dbc858ca2a153d3f2e52973adc7482d410a6db74814bc00ad9a1b6258eb2cd02f1009eda8d51b6211c240d178592062783d75376762a3dc5a4d05719ed363aeb7aabdc74814bc00ada91b624af84bd02f0ffbfac7d51b6211c240d1783d9ec16dd768587ee3498d851d19cb8ed74d88f8778dc7482d410a6dab76cb336edcd91b623557f1d02f0fe65a6dd51b6211c240d1856d4e28bfd1bfc242ff6dc770acc80abdb770d6807e6da1bfddabe2cd91b623557f1d02f0fe65a6dd51b6211c240d17856e155008d75376762a3dc3872137eebdb1bfdd9f86bd91b624af84bd02f0ffbfac7d51b6211c240d11bc93a2fc6d76485874bfdf9d858273bb84d7480a987b8dc74afd191dcd985a4d02261ed126d4f086fd874d88f8778dc7482d410a6dab1b621fa7f3d02f0fd0aa6fd51b6211c240d11bfdddebced755c50d2161d75cdbe1e14d875376762a3dc1bff66871ddb1bfdddeaedd91b624af84bd02f0ffbfac7d51b6211c240d11bfc259e48d763f872d6091d70567ae970d876cb336edcd91bff60d61fdb1b623557f1d02f0fe65a6dd51b6211c240d11bfcaa0516d755c50d2161d1b908b7bd1d81bb9731cd3dc1be460f00fdb1bd1db5cb9d91b6211c240d11211a945e8d025882658e9d51bf91839c3d76423,
   0x6c5a7e839746c5a77f74f55784710067706c5a77f74f5d5216288d77086c5a77f74f5d52c650d9b71d48c2446fb5dd4cfe9adcf4aa06c5a8134df57db7a0c1db6a15f3951b8f5c2ea61618b59a3dd99af8b517db68abf8b6957832ca85f63453cfa29e2cb1b169d4453d1b169ed097d857ce546e3d786cdd7559d6773499d853d4d14f3e8a78b2ec53d4b29e89857ce546e3dba98c4231076576f6cba987634021576f498cba6432017574f7cba987634021574f2bc89a2436071577facba987634021577f85857ce546e5dba98c4251076376f6cba987654021376f498cba6452017374f7cba987654021374f2bc89a2456071377facba987654021377f82f0fc2c4bcd53857ce56e72d2d47845e1cd51b6211c240d3ba98c4251376076f6cba987654321076f498cba6452317074f7cba987654321074f2bc89a2456371077facba987654321077f801,
   0x12b1c8ef08d12b1c82a36d74de48b68adcb12b1c8ef08d12b1c82a36d74de48b68adcb012b1c8ef08d12b1c82a36d74de48b68adcb12b1c8ef08d12b1c82a36d74de48b68adcb0a12b1c82a36d74dd048991dc748177cc67da912b1c8ef08d7482d4d666db12b1c8ef08d7482d4d666db748177cc67d9a812b1c8ef08d12b1c82a36d74de48b68adcb12b1c8ef08d12b1c82a36d74de48b68adcb012b1c8ef08d12b1c82a36d74de48b68adcb12b1c8ef08d12b1c82a36db0a12b1c82a36d74dd048991dc748177cc67da912b1c8ef08d7482d4d666db12b1c8ef08d7482d4d666db748177cc67d9a851b624b064bd61b62128800d112b1cca35ed75120a737adc1b6257616cd07510767f62da2f100863e8d51b624b064bd61b62128800d17856d836e44d854eb87f57d74de48b68adcb856d836e44d85635452e5d74de48b68adcba1b62354aedd0858bd2fc09d245aa86399dc1b62354aedd0748177cc67da9245aae072ed8245aa8635dd51b624b064bd61b62128800d1854eb87f57d75120a737adc7510767f62da858bd2fc09d245aa86399dc3f0cd4bc1cda9245aae072ed81210d448dad0245aa8635dd51b624b064bd61b62128800d174856d836e44d854ecfabf5d74de48b68adcb856d836e44d85635452e5d74de48b68adcba1b621e1e4fd0858bea28a7d1273da2a7bdc1b621e1e4fd0748177cc67da91273dfce10d81273da2a3fd51b624b064bd61b62128800d1854ecfabf5d75120a737adc7510767f62da858bea28a7d1273da2a7bdc3f0cd4bc1cda91273dfce10d8126c0b432bd01273da2a3fd51b624b064bd61b62128800d1725845eb34bd423,
   0x256397a0fda362d3d8727ae50964c377b8e362d3c2e4ba362d3d8727ae50991ad6db92362d3f0eefa362d3d8727ae50991ad6db9308362d3c2e4ba362d3d8727ae50991ad6db84b094436efa92362d3f0eefa362d3d8727ae50991ad6db924b092b80ada904362d3c2e4ba362d3d8727ae50991ad6db849d91a9d2fa8260e356577a52362d3f0eefa362d3d8727ae50991ad6db9249d901e6eda8260e1caf35a502e5094d96d9b6256397a0fda256396196dae50964c377b8ee5094d96d9b797530ec64028af3e997530ec68024af3e597530ec68042af3e2a256397a0fda256396196dae50964c377b8ee5094d96d9b65e1ff8118fab97530eca40286f3e997530eca80246f3e597530eca80426f3e26256397a0fda256396196dae50964c377b8ee5094d96d9b65a8f7b444faa36c4960c97a797530eca46280f3e997530eca86240f3e597530eca86420f3e20362d3c2e4bae5091f4121b6e29e9a94f4515b968adc7456e0a6,
   0x260e5401c9a362d3da12fa362d409c4baee6933eb9bb708362d3da12fa362d3f126faeb39120c99b6362d409c4baec01c280abb6362d409c4bad2eb6f1babc9a904362d3da12fa362d3f126faea1beb0c75b6362d409c4baead03d6407b6362d409c4bad2ea3ef21209a826111623d1a502362d3f126faf5ab94049fb6d1f3f577d1b2d1f3c88ddba94260e5401c9aee69339c81a8eb40e0c8f3a4ea23b9c8cfa225619ce2e9af0b7dfd021aceb3a88d5bfa4ea1d61d59ba2ed9d930f07a94a260e5401c9aee693367c5a8eb40e0c56fa4ea23b9c54ba225619ce2e9af0b7df9b65aceb3a88d23ba4ea1d61d217a2ed9d930b83a945e2010c7d1aa6260e5401c9aee693318aba8eb40e0c029a4ea23b9c005a225619ce2e9af0b7df4c4baceb3a88ccf5a4ea1d61ccd1a2ed9d93063da945a8f93fa91aa36c4aec2d9a60362d3abb83ae2a7cbff31b0362d3c2e4bae3d924025fb6e03e3ef7ddb0d1f3830d47a9425f9ec86b1af728455a73ac832dfe2769a8d9c52ca9d3a4d895031013a22596e11379aef7c74b589b62596e11379b0858f7e9eedac80a8fca037a47f78d30677a282e348e09ba94a25f9ec86b1af7284556efac832dfdf2ada8d9c4fe5097a4d894d4b6d7a22596e11379aed196a7c41b62596e11379b0858f7e6a31ac80a8ce46fba47f78a4ad3ba282e31a875fa945e2010c7d1aa625f9ec86b1af7284551a9ac832dfda393a8d9c4b8cabda4d8948f30fda22596e11379ae988edaf01b6e96032d011b0858f7e1b17ac80a888c121a47f785f2761a282e2d50185a945a8f93fa91aa36c4aec2d9a61a29e9c7,
   0x856354388fd1b169d4453d750de207cbdb75337c838bd961b169d4453d1b169ed097d74de5fe246dcb1b169d4453d1b169ed097d74de5fe246dcb91b169d4453d750de207cbdb75337c838bd9611b169ed097d7baf3e9618dc750fc8b0c1d971b169d4453d1b169ed097d74de5fe246dc750de207cbd6b47be1330029d01b169fa0e5d7482d410a6db5a59497d6ed975337ed2eed174794714b1d0a1b16a04d37d74dc4b24a3dc7480cb7c19d9750df5f606d175b78e8219d47be1330029d0780c099959da88563543895d854ecfab15d74de5fe246dcb8563543895d8577b26f56d74de5fe246dcb92d47bf206bd62d47845e1cd1854ecfab15d72584c2e09dc750fc8b0c1d92d47bf206bd62d47845e1cd1775b76d2376d42d478ff46bd01273df0a13da858bea0d6ad1273dbb50ddc7480cb7c19d9126eaa8b51d6858bea0d6ad126eaa8b51d61273dbb50ddc3f02a4db0cd97121b04dd93d1245a8b0536d42d478ff46bd0126eaaa5b1da8585635452f3d854ecfab15d74de5fe246dcb85635452f3d8577b289b4d74de5fe246dcb91b624c848fd61b6211c240d1854ecfab15d7256f090c9dc750fc8b0c1d91b624c848fd61b6211c240d1775b755f6d8d41b621d588fd01273df0851da858bea27c8d1273da298bdc7480cb7c19d9126d4eee0fd6858bea27c8d126d4eee0fd61273da298bdc3f02a4daeed971206a6a6b5d1245a8b0518d41b621d588fd0126d4f086fda81273da295ed532,
   0x8563543b32d1b169d4453d1b169ed097d74ddbdd17edcb389a95d9d6d961b169d4453d1b169ed097d74ce83f677dc76cdfabec1d6b41b169ed097d6e11e5e23adc773df81718d978563543b32d1b169d4453d1b169ed097d74ddbdd17edcb389a95d9d6d961b169d4453d1b169ed097d74ce83f677dc1b169ed097d6b41b169ed097d6e11e5e23adc773df81718d972751f1e670bd076fd18bc72da1b16a04d37d6bd7bc6528dc7480cb7c19d9751f79b539d41b16a04d37d6bd7bc6528dc7480cb7c19d912b1835bffd4274dd4c366cd076fd18bc72da88563543b38d5a0ef076dbd74ddbdd17edcb8563543b38d5a0ef076dbd74ddbdd17edcb92d47bf206bd62d47a9706dd45a0ef076dbd6e11e5e23adc753de58f56d92d47bf206bd62d47a9706dd477bbed77a1bd22d47845e1cd076fd18bc72da6bf46ea906d098074c00bdc7480cb7c19d9097b689a65d66bf46ea906d098074c00bdc7480cb7c19d97097b066567d4706b1d2bced22d47845e1cd0097b7e4b71da858563545596d5a0ef2023fd74ddbdd17edcb8563545596d5a0ef2023fd74ddbdd17edcb91b624c848fd61b6236d491d45a0ef2023fd6e11e5e23adc753dce62b8d91b624c848fd61b6236d491d477baa79435bd21b6211c240d076fd18bc72da6bf470346ad0980733489dc7480cb7c19d9097a0cfd23d66bf470346ad0980733489dc7480cb7c19d97097a1e0ba9d47056bef50ed21b6211c240d0097a22ae2fda8098073345cd531,
   0x1b169d4453d1b169ed097d7482bc2fdddcb1b169d4453d1b169ed097d7482bc2fdddcb61b169d4453d1b169ed097d7482bc2fdddcb1b169d4453d1b169ed097d74ce9b2315dcb691b169ed097d1b169d4453d7482bc2fdddbc1b169ed097d54360e261bdc78004a7c71d6971b169d4453d7283f8fccbdb41b169d4453d1b169ed097d7482bc2fdddcb1b169d4453d1b169ed097d7482bc2fdddcb61b169d4453d1b169ed097d7482bc2fdddcb1b169d4453d1b169ed097db691b169ed097d1b169d4453d7482bc2fdddbc1b169ed097d1b169d4453dc1b169d4453d6971b169d4453d7283f8fccbdb427535527afdda750de207cbd078004a6f42d868bed71bf9d54403d4182d7482bc2fdddcb68bed71bf9d857b92622fd7482bc2fdddcb92d47bd9427d654403d4182d750e8fcda2dc2d47bd9427d6753de58f56d97751f585696d472350904c6d27535527afdda2d47845e1cd078004a6f42d8568bed71bf9d54403d4182d7482bc2fdddcb68bed71bf9d857ba98ecdd7482bc2fdddcb91b624af84bd654403d4182d750e8fcbe0dc1b624af84bd6753dce62b8d97751f4129f8d47220aacdead27535527afdda1b6211c240d078004a6f42d8757597de76d531,
   0x42c3fce62e68d8b4efee9e8d8b4fd072eb94207b8e36c638d8b4fd072e8d8b4efee9eb94207b8e36e420d8b4fd072e8d8b4efee9eb94207b8e36e0d8b4efee9ebb0587cb786e53adbc7410cea410d8b4fd072e8d8b4efee9eb94207b8e36e0d8b4efee9ebab926844f6e53a8fbcda9cea0d8b4efee9eaaf08e200a6e0d8b4efee9ea0d8b4efee9ed1408d8b50269beb47bb34320ee3942134f326d3941fc7e65ea58d8b4ea229eafb6e2ca8d6c0d8b4ea229eafb59e6718ec38d8b4f684bebc01bacb05ee3c00b8a761ec3c00253e38ebb941f0e8f7ea5d8a7aa6161fe7317344ac729188f61add8f97530ec68042afbe997530ec68024af9e597530ec68042af9e397530ec68042afdf7256e958587f9cc5ed2f0ffd870bd512b1ca4623d86b763e5d4c3b2a0109befa65d4c3b2a0091be7965d4c3b2a0109be78e5d4c3b2a0109bf7dc95ba4e161fe7cfaf4b51efc81af546d8932123f4c4ac729188f61add8f97530eca86420fbe997530eca86240f9e597530eca86420f9e397530eca86420fdf7256e906,
   0x12acd2d53dd54a9159c11d5bd88c05f4d6de4c385f9d74de48b76adcb91b6211c240d375355e114bda112acd2d53dd78003ed8f4d1812acd2d53dd2d47845e1cd151b624af92bd61b62360ed1d454a9159c11d1b62568f7ad3753dab9ef9d92d47c92b56d51b624af92bd61b62360ed1d4772021da32ad20,
   0x7254f22328d1b169d4533d1b169dfdd3d74c42fc8b8d9a11b169dfdd3d1b169d4533d71eaaadfe3da971b169dfdd3d1b169d4533d71eaaadfe3da1b169d4533d55e06eb363da7961b169d4533d1b169dfdd3d5a388226add912b177010bd1a2751209adb9dc751f1e67ddd07254f22328d751f78f067d175b78dbd47d2751209adb9dc751f1e67ddd087254f22328d2d47845e1cd17254f22328d2d47845e1cd177254f22328d2d47845e1cd1727db4be38d2de49c9c1ad97675b76d2448d2751209adb9dc2d47a8aaadd07254f22328d2d47845e1cd175b78dbd47d2245578decfdc2d47a7f2edd0857254f22328d1b6211c240d17254f22328d1b6211c240d177254f22328d1b6211c240d1727db4be38d1bfdce62fcd97675b755f7aad2751209adb9dc1b62360ed1d07254f22328d1b6211c240d175b78dbd47d224541d418ddc1b62355711d082f0fe7114dd531b16a066a5d1b169d4533d71eaaadfe3da91b169d4533d1b16a066a5d74c42fc8b8d9a11b169d4533d1b16a066a5d5a388226add91b16a066a5d1a21b16a066a5d1b169d4533d78e65b8fc1da971b16a066a5d1b169d4533d784d98f521da91b16a066a5d1b169d4533d976751f1e67ddd074de48b76adc7482d410a6d88524300638d71ea656210d77c459c4bfda92d47845e1cd175b76d2448d22d47a8aaadd074de48b76adc7482d410a6d8cba986734521080f7cba987634521080f658524300638d71ea7c8e90d7692d48ddbda91b6211c240d175b755f7aad21b62360ed1d02f0fe7114dd574de48b76adc7482d410a6d8cba986754321080f7cba987654321080f63b4,
   0x362d3d9f6fa362d3a8a67ae3d5841903b96362d3d9f6fa362d3a8a67ae3d5841903b972362d3d9f6fa362d3a8a67ae3d5841903b96362d3d9f6fa362d3a8a67af136fd993bb972e362d3d9f6fa362d3a8a67ae3d5841903b8362d3a8a67acf8e79d903b8f6362d3d9f6fa362d3a8a67af0058f8ed7b96362d3d9f6fa362d3a8a67b6f2c362d3a8a67a362d3d9f6fae3d5841903b788362d3d9f6fa362d3a8a67ae3d5841903b96362d3d9f6fa362d3a8a67ae3d5841903b972362d3d9f6fa362d3a8a67ae3d5841903b96362d3d9f6fa362d3a8a67b72e362d3d9f6fa362d3a8a67ae3d5841903b8362d3a8a67af6362d3d9f6fa362d3a8a67b6362d3a8a67af2c362d3a8a67a362d3d9f6fae3d5841903b7884362d40cd4baea3f203a0bb8e3d555bfc7b22562ee0217a54362d3f0eefae5081ee38db6ea3ef1e0cfa8362d3f0eefaabc2388029b6260e794047a84362d3bfba7aea3f203a0bb8e5081ee38db6ea3ef1e0cfa8260e1c9153a55329e98cba987634021581f5cba987654021381f3cba987654321081f01,
   0x5118246b8ad85631670c2d74bd046e48dc7859163386dd5118246b8ad74bd046e48d7c65118246b8ad74a9b6bb83d715118246b8ad7865a01755d72751f202451d02e94c6f2e9d750f1a43edda74a942d673d775337bbe9fd674a9d97e70d082e94cac26dd85631670b3d74b3e5d58adb51182469c8d77863908c81d6c85631675f9d79da1af38bdc59d260f6d2dba751f886d18d175b79d39f8d2751f202451d07a0294b250d8985631670b7d85631670c6d74d2061f63dc5c5e0376c3dab775a5e49a1d67494ee987bd175b76f71fcd25a09497499d08515c08ee4d245a0a451bdb750f1a43edda2457bd9939d77494ee987bd12584776980d22456a54929d65a09497499d0885631670bad24329c427cdc77339f5526db77b5f0fd55da775a5e49a1d6245304b058d11270ef61ddd25a09497499d02457c7730ad8958563168b15d8563168b24d74d20495a3dc762a6e9f6cdab762a34afe1d674809061bbd175b758455ed25a095f15b5d08515d7bb82d245a0a4359db750f1a43edda2457bd7edbd774809061bbd12584603ce2d22456a54767d65a095f15b5d088563168b18d24329c281edc7733882888db7685c76395da762a34afe1d624530495fad11270ef477fd25a095f15b5d02457c772ecd8950df6825ced856316bfe2d74bd046e48dc72446b27726db2413c6ee00d623e0dba2a6d175b758455ed25a095f15b5d024282520c4d8241df64b78d9534,
   0x4c4d5bd612d363e1276cfd5a0bba7f56d7511d0a0f4dcb5a054c46c6da84c4d5bd612d362995438fd864c4d5bd612d25848a0ef6d847533a00cd3d7363d9d09b2d0097d6a0dbfd909733af189d51,
   0x2e94c6f2e9d64a4d85de6d7a7d969f0bdba85651fb518d64a4da3818d7511d0a0f4dbc7859163386dd7533a194fedc62e94c6f2e9d85305e01f2d7a7d969f0bdba2e94c6f2e9d853080ec34d7a7d969f0bdba7533a194fedc67534fb8fb7d712e94c6f2e9d64a4d85de6d7a7d969f0bdba851420787cd7533a194fedc62e94c6f2e9d85305e01f2d7a7d969f0bdba2e94c6f2e9d853080ec34da7533a194fedc612e94cac26dd64a4da3818d75be822120dba2e94cac26dd64a4da3818da63f7f3561d3dc7533a00cd3d172751f43787ed32e94c6f2e9d7547fe3eb6da858ddc22b6d3fc7daf371dc7547fe3eb6da24ec754216d13f7f37af65d27750e034f08d624ec4a0082d382e94cac26dd85797e2f4bd7660055ff9d77533a194fed6c79debeef12da751f886d18d175b79d39f8d2751f43787ed385797e32cfd8534e3b12ed7511d0a0f4dbc4b61c636eed7750e034f08d624ec9062f8d12584a52fd8d27547fe3eb6da24ec4a0082d38964a4da3818d85651fb51cd7511d0a0f4dc649f0e046adab77a192c669d6751f5aa51cd175b76f71fcd2751f43787ed326237906c5d82623807f86d958550c1dc2bd857846b944d85202cc9f5d74db91a394dbc764a4d85de6d85651ff707d747feea010dc75c5e0334d8dba762a34afe1d674809061bbd1751f43787ed3857babb5ccd47eb92a356d774809061bbd174aff51633da74b0431b2ed67480908948d38857846b944d85797e2f4bd5118244f6ad7c762a34afe1d650def9bc70da74b8ceb964d1751f43787ed385797e32cfd50e928d71cdc47eb92a356d750da391636d647f7cb2ae4d14826472797da74b0418facd389262316b09bd564a4d85de6d8533c331c7d7511d0a0f4dcb0979536476da74a0f8d151d674809061bbd125843a64dfd87480686ba9d374bd82f6b3d97494c68829d5cba987654321084f7204,
   0x855b412627d2e94c6f2e9d64ca69bd75d5c2b17d385dba82e94c6f2e9d64c9380bc1d5c2b17d385dba388637ce33dc2e94c6f2e9d765f36dd13da862e94c6f2e9d64c9380bc1d5c2b17d385dba2e94c6f2e9d64c9380bc1d5c2b17d385dba388637ce33dc62e94c6f2e9d767b98440dda76ce1c05fed684855b412627d2e94c6f2e9d64ca69bd75d5c2b17d385dba82e94c6f2e9d64c9380bc1d5c2b17d385dba388637ce33dc2e94c6f2e9d64ca6a8327da862e94c6f2e9d64c9380bc1d5c2b17d385dba2e94c6f2e9d64c9380bc1da2e94c6f2e9dc62e94c6f2e9d64a085b9e7da2e94c6f2e9d6842751f43787ed376fd39f657d785928742f4d38a324c523d757100f7d0db388637ce33d6c76749c34b3da751f886d18d45c2ba4501cd2e94cac26dd7802ea7a83d865337b0b6f6dc76749c34b3da12b1a7b4fad42751f43787ed376fd39f657d7964ca69bd75d64c9380720db7671692ca9d6751f5aa51cd464ca69bd75d64c9380720db7671692ca9d612b1afffc4d42751f43787ed376fd39f657d738a324c523d64c9380720db1bfe87372dda1bfaf7e623d61bfa7479c9d479f3bf1c31d23fc78695f5d31bfb0cbfecd795857babc2fdd64c93eff03d5c2b17d385db748090d862d8a762a34afe1d664c93eff03d8533c331c7d751f1fefeddcb1b62354ab1da74b0a8de22d85a0883e847d6464c93eff03d5c2ba4501cd1301b4fae9dcb64ca69bd75d5c2ba4501cdb8243c5f2711da2413a2ba27d6362795d548d4274809061bbd376fd39f657d75c6e15932ad50e928af8fdc7481779342d674bdc9279cda74baf94facd447ffcc7eaed274b0456bf9d31bc38c306dd797494ee987bd501,
   0x12b1cc0369d12b1cc94a9d2482112d1adcb12b1cc94a9d7685a62a76dc924cde824c2d751f71407ad7824820c140ad7569406336db324820c140ad2de0baef53db574ae9fdbb7d1097a5be196da7865aae7e3d636d97f5fddd2d81cfc886d097f6c92e8dcb751f886d18d9097d9244ccd8097a5a3c6ad32de06a820ed574a4707f11d1097a5be196da096891cf24d64097d922a6ed20,
   0x12b1cc0369d12b1cc94a9d2482112d1adcb12b1cc94a9d12b1cc0369d2482112d1adbc924cde824c2d751f71407ad7824820c140ad7733882888db324820c140ad7a3037a920db5762a1d8343d412b1cc0369d7525c04b60db7682629c5bd9748090d862d81b6232f7cdd4a38a3c73233d857a502608d7566b57fa0dcb38a0b98d9fd47eb927bc9d786372f4e9cbd974809061bbd37494ee987bd574a679c6ebd4245754bbe8da17865aae7e3d6389cf5250bd76cec9ba41d74065a7eedbd97480906eead37494eea5aad5762a1d8343d4389cf83bd3d245938be79db748090d862d81b621f9ab3d32d4792368fd52458b03edbd909797bc566d4a751f713972d1783ad5a1a3d620,
   0x12b1cc0369d12b1cc94a9d2482112d1adcb24cde824c2d751f71407ad7824820c140ad77b4281880db524820c140ad7682a46d00db35ed50e6857da4065a7eedbd251b3b769ffd17865aae7e3d651b0388031d5199190d65d924ec754216d8537aeb537fd57659e983ddd376d0c50770da401999b417d259d260b4e0d159d260dc6fd640,
   0x24cde824b4d24820c140ad2482112d1adb24a52f7c00d24aac52eeed77566b57fa0db36d341efb2d870003836e8d570004dd804d37865aae7e3d06c8591585c64d12b1cc0369d785b7bf4e2d637525c04b60db755c866512d85ed50e6857d070215874d2dca7021587937d75cbfb21c9d724ef697824d4061fda686d6524ef697824d4061fd8c28d6406505de12d534065a7eedbd024f211c3b6d24d0d5f5d4db77fcb0f875d677b5db5a85d57685b1c0c5d350e928bcbed040179205b1d7ccba987654321089fa22e94cac26dd7021587937d751f71407ad782e94cac26dd36d980f249d867569e02fbfd0857c37a355d75353ec489d77566b57fa0db753a1e8f15d650e928af8fd0c755dfa6b69da751f6d64e1d2cba987634521087f5cba987654321087f312e94cac26dd24ec754216d8773425b0ffd0857c355212d76fd7d2b29d77566b57fa0db24ec754216d86ffadf8aa9d6773425b0ffd0c772638d209da751f886d18d175b79d39f8d2cba987634521088f5cba987654321088f349,
   0x2e94c6f2e9d5118246b8ad78666fe304d84826474579d59dc900e09d86f0fa8fd03dcba5118246b8ad4bd1e2e6b4d842e94c6f2e9d5118246b8ad78666fe304d84826474579d59dc900e09d85118246b8adcba5118246b8ad4bd1e2e6b4d84275352f9360d775337bbe9fd07802ea7a83d98553c94135d5118246b8ad756074c6dcd8a74b19e9e12d674b166ffe8db751f5aa51cd48553c94135d5118246b8ad12eb09a424d8a74b19e9e12d674b166ffe8db12b1afffc4d4275352f9360d77494ee9416d07802ea7a83d958553c942f7d511825f6eed756074ac7ed8a74b0431b2ed674b00b7d04db751f43787ed48553c942f7d511825f6eed12eb0989c6d8a74b0431b2ed674b00b7d04db12b1ae7442d4275352f9360d77480905d56d07802ea7a83d975634310d8d531,
   0x12bfca0017d74b0431b2ed612acf5c953d130896aa27d64c465d241dc1b628413f6d32d47f6afd2d5b768ca81b27d91b624a246bd6a85674d7fedd4c24814ce4d88585b6d2ddd13089b4c53d747fee50f6dc77480908948d8766e1c542cdb34a7734fbbcd98567294c01d7494eec008d84a7734fbb8db2f10273081d3261ff8aa05d9574b0431b2ed6363df39b43da4857babb5ced75cdf16920d77480906eead376036576fed97494eea5aad574b0431b2ed64c26c0accad363e91162bd836406f3fd3db363df380e5d71b621f9ab3d32d4792368fd574bdc934cbd91b624a246bd6a364070c971d42857babc2fdd75352f9360d774809061bbd3756aa3a13ed97494ee987bd574b0431b2ed64c26c0accad363e9108fcd836406f32a4db363df373b6d71b62140464d32d4786a040d574bdc9279cd91b624a246bd6a364070bc42d4362a376eb0d210,
   0x12b1cc94a9d8591585c64d8591585c66d85872941dcd79debeef12d95385915883f3d2d47bcc047d51b624a246bd3062b75d174a656136ec2c8b19c36ee3c355c900a9a45fcd65d4c3b1a2908437ae5d4c3b2a19084379c355ae3a19480b6f82515bb2164a1cd70f530b50ccb4368753cf456eccba98763452108cf5cba98765432108cf3cba98765432108bf082e94cac26dd85928735c5d5ed4ec849cd48853080ec34d4c2d4332d0d862b75e3c355c88129a467cd515bb32ea61d950c4822bdf2ea61d8d1448217d72ea61d950c48217cf2ea61d950c4820fc08ba532b09b74ba531bcba75e00ba9ea0f657b53b2127352214c203b0d3530b50ccb43618add78f0d572402a6919f35456eccba98765432108af7cba987634521085f5cba987654321085f3cba987654321083f016,
   0x25458a632c68db1f678576aa0ba5669ceba3f5b3b416a825458a00536bab331b57968ba6215303868193bec6791e9ee0db1f678576ba3f5b3c22683b15387c3d69bb9fafc5d96e225458a632c6a5458a00536ba40b6bdb4e8ba40b6be25683b1693fe406992a0ba43c4fee095678f267eba40b6bdb4e8ba6227c77268121ac96f5b69bb892e2a04693b9fafc5d96e248db1f678576ba87a98f5de809844b6233eba87a990af68ba4112b78b683acef350b8691ae37b273e36e3b6868ce326a2e37b273e1ecc2a0ba5669ceba89052c9dee0db1f4ecf36ba5d1c8833683ae5fb0618693b670d4d106a2e37b273e1ec3a89052c9dee4aa0ba43e11eba89052c9dee3b15387c3d6a3b413bbb836cbb3a8249e96c332780c6d8fb3c2bb5d245f35d9b41d72f1ecbd349db386a5a73506d8fb3c2bb5682a9a7183406d8fb3c2bb521d4482964ef71d966ecf81b4d953d66a9e9564a8b14c658d748376e749dc130896c467d7548298536d174a5f0bd60d0766e2f2400d35c6f64e7c3d9748376e749dc84a8b1400a6d748376e749dc4a8b1400a6d59a943e2dfdc975e03e5216d866370942a67b3cef6c2a169e2ee6b1cb554373e89c29d99809a6bd4db73a3aedbb413bbb8369ba5cff906de8cc2a17407efebd955d42cb6dbaa414c29b68a07eda468969ae37b273e1ecc3a41bb73a4ee429db0ad386ba48a173ede8bc2e491030ec3a41bb73a4ee32a7acd53d2b0a85a790ffae9747220cdb27e48bc118db87e66d97579b0e922f9aecdaacc3e1664f1842a67b3c7eead059cbe04683af01f290b6c3a41bb73a4ee3ae5fb06186cbae5e3d97a6ab31b85999c64cc56e47a,
   0x1307256bd9d130896c467d12bfe11257dca52e0e5d59fd750c914b08d311307256bd9d130896c467d12bfe11257dc52e131296edba8556782374d75715811a9d3748162aadbdb74816d7b69da19130896c467d1307256bd9d748376e749dac4a8b14abfad52d6b6ba3fd753ea043fbd33f2424de1bdb3f2424193bdac74801cf081d9171307256bd9d130896c467d12bfe11257dca1307256bd9d130896c467d12bfe11257dca9130896c467d1307256bd9d748376e749dac7130896c467d7685c8ee44dc2f16405c48d9b747eb675a1d151307256bd9d2e91e162e9d1b1685f47cd311307256bd9d1bf7916c09d191307256bd9d2ce8f5f6bcd15750f484e2ddb7482256f16da1b63e9d572d78750c914865d470b646cee3d2f1645c6c9d74c42d7774d374a5ddf16adb74a5dd2bb8da74c6e49798d7c1307294853d74ba390f94db74ba391066da74c6e494f5d1974917cd766d5750e01db41d8482290dcb5d4652e0e5d59fd74c42a6070d375b79dc412d975cbe3289cd7747eb67682d5242800f035d8481861c223d452e0e5d59fd1b63767c10d3481b97c0c1d94818e08641d5241ff00ed2d84818bcfceed4620,
   0x1b256e20e4d75b757817ad374c9c7bf78d01b127729d6d1b628424b8d748227a633db762d27fe42d475b79ab614d8a75114703c0d175cbf60c30d6258bf23ac1d374c9c7bf78d09760266e4dcd785591c9de8d1b63ecf0aed74dda67c77dca85591c9de8d1b63ecf0aed74dda67c77dca8759fcef1e8db7659a7d3bed4747eb675a1d1759c955fb8d675b757817ad3747eb67682d0760de5eb1dd9760266e4dcd752,
   0x1b628424b8d1b63e9d9e6d1b256e20e4dcb1b628424b8d1b63e9d9e6d1b256e20e4dcb11b628424b8d1b63e9d9e6d1b256b173cdcb1b628424b8d748162aadbdb191b628424b8d1b63e9d9e6d1b256e20e4dc1b63e9d9e6d1b256b173cdc1b63e9d9e6d19b81b63e9d9e6d1b628424b8d1b256e20e4dbc1b628424b8d1b63e9d9e6d1b256b173cdcb7533e13f50d1961b628424b8d1b63e9d9e6d1b256e20e4dcb1b628424b8d1b63e9d9e6d1b256e20e4dcb11b628424b8d1b63e9d9e6d1b256e20e4dcb81b63e9d9e6d1b628424b8d1b256e20e4dbc61b628424b8d1b63e9d9e6d1b256b173cdc1b63e9d9e6d8b1b628424b8d1b63e9d9e6db175cbf60c30d6921b63e9d9e6d1b628424b8d1b256bcfcedb75120a737bd6c1b628424b8d1b3b2d6c66d5a03f09c6ddcb74816d7b69d176ce1a9a20d61b628424b8d1b3b2d6c66db1b628424b8d11b628424b8d6291b628424b8d1b63e9d9e6d1b256bcfcedcb76d0d19fe8d98a750c914865d0130899db2fd8544d71f0dd1b628675ced7900253da2db961b256bd18ed74836c16bbdb77fe2f3c66d6c751f6d4b64d175b7821844d274801cf324d01b628675ced74a5f0bd60d04ab75c315ba9e153e9b65635d432452c234615135d4f275dff8bce38b71d47cfbc8a34615ddd31cdf4d7714c8b037093bd9ece074659d66c932c6b49d43245219741d8af5dcd6b5c4c22676cbf5d432452c23444c22676cbf46d94bd721f46615135d4f275d47cfbc8a345da09ddd8d3659d66c932c6b49d43245219741d8af5dcd6b5f2ea61d950c84243f2c4ab3c7933f492106178e345d8b49ff90b64944aaf792b49d310afafcb41d8b701181b718adccc56e7acba98765432108ff83cba98765432108ef54,
   0x1307256bd9d130896c467d12bfe11257dca130832cf36d130729411ed312b1a85bf8da4130bcea34cd769dbce09bdb130bcd17e8d5bd8653ab5db74816d7e0cd4a9130896c467d1307256bd9d12bfe11257dac74801cf324d47130bcd17e8d130896c467d7482b39470dc7482d4061ad9b130bcea34cd261b27130edb747eb67844da74a5c26424d74575fe7837d2d27566636af2d1130832cf36d12c48a9e2cd312f8ca7c8adb49e8c38469da74a5f0bd60d7749197be71d2749197bd90d1812b1cc9026d8546e0bfacd12b1a85bf8da412b1cc9026d74801cf324d475b928e4144d337ed750bf7dc37edae4048d974917cd766d50965621ac0d212581b68aed15bd86aa6f8d096ca0c47adb74aabcc17cda7495bdf66bd974a5f0bd60d774917cd766d50932c04380d3091e1adf09d21210d42cf7d1860,
   0x1b63e9d9e6d540f379ad1d5405093f03d871b63e9d9e6d540f379ad1d5405093f03d8727533b2e614d52d4bfaa8efd751f5aa6c0da2d4bfaa8efd751f5aa6c0da752211a9e5d1779fb70ee1d82d4bfaa8efd2d3d77fa4bda1b256bd18ed11b256bd18ed82736d32ade34d5c6eef34d969d747eb675a1d176cf68cbbed8091dc37a88d274917cd766d576cdcc23f4dc01b628675ced7491671c08db2d1eecf941d74c44f8ee4d450c3cdc0d0db751f578ff8d8a7533e13f50d175cbf60c30d27533b2e614d576fd7dead3dc7495bdc1afd09540f379ad1d7776fad5e1d85417487c23d540f379ad1d375f1d108bd8727533b2e614d52d4bfdbfb7d751f5aa6c0da752211a661d17776fad5e1d824ec5f895cd1b1051e1dad4092894dc58d112bfdf88b3d872d4bfdbfb7d751f5aa6c0da2d4bfdbfb7d12d4bfdbfb7d8375f1d140fd7235e9986b23d5c6eef34d969d091b4c4b05d12d47a64dfbd8091dc37a88d21b62835b46d574916968b9dc01307294853d766e1c5102d47491671c08db7682777706da766005c8c1d8097a07b20ad175cbf60c30d235e9986af6d5762bd7751cdc74916717a3d0936,
   0x40fdb49258d36d31806eed40d84087f0d74816a6708d0640f6cb8d5ad7533e13f50d674ba1d415bd0191b628424b8d40fdb0b5ded769dbce09fd9b36d31806eed7802d305d4d63639d08b0fd10840fdb49258d40f6cb8d5ad75cbf60c30d640f6cb8d5ad1b628424b8d61759b24c877d092751f3ef228d31b63e9d9e6d12acf1e4cfd261c59632bd674c44c5d9cd101b63e9d9e6d2512abdba7d02748205c5d0dc74816d7e0cd95da2d0ab99d824ec46e8dad3a74801cf324d736d31806eed7659bb3e06d6762a70f5d7d140fdb0b5ded747eb67682d05bd58440f0d35e9986af6d6097a07b20ad192751f3ef228d3747eb67844da74a5c26424d754,
   0x8544d4d04fd1b63e9d9e6d701e13de78dca1b628424b8d7548298464db7548298536da81b628424b8d1b63e9d9e6d1b256e20e4dcb1b628424b8d7548298464db81b63e9d9e6d748205c5d0dc48a2d64212d8a41b63e9d9e6d1b628424b8d1b256e20e4db75394a1e03dac6750f453b8ed77533ce6021d5759b24c877d01b628424b8d5181df273cdb1b628424b8d51452613d1db7548298536d874816d7e0cd4a51b165a7c9d6750f453b8ed77533ce6021d5759b24c877d09855e44af3dd7533ce5e5fd1766e2f2400d8759b24cb1ad4780602d5cfd6750f453b8ed77533ce6021d5404847e2b9d036d969bea4d5181df273cdb4048480a4cda766e2f2400d8759b24cb1ad40928f89cdbd151b165a7c9d6750f453b8ed7120ec190c5d574ba1e071cd0932,
   0xdb142125c68db1f4ecf368d92b710726e3c8063a733ecd8db142125c68db1f4ecf368d92b5e7e76e2e389a11f96cdd0db1433ae76baa414c2326dbaa414c29b6d3af1db8fefe69b5f7414b56b1aa3f8f2d68ba48cabaa26c849cdab82b6b04bfe82e756959b69a392ee6ba6e0373dae8ba623ef4106cba555e60be6b3a6e037a72693a3f5b3de46dd3a52f85eb06b82f1db7d67369b69a392ee6bab4a1594ce8bb465e27606cbb3a8249e96b3acef350b8693b27d2715eea53b371792006bb47b2499deeba5d11529eeb0d8b42faaee93a5ed3453ded0db1f4eab96b81b5f7414b56ba87a4286868bb2ce9edf26cbaceede8716923e1961e0fed23fc917bce6bba5d1154d168255b9acda3d924cef75a3d9155d0f5d438077e9b45a3d9155d0f5d4cf84fd434658db4d1c977346d8fb3c2bb5d57dd7c19b704db4d1c977342561705efb4646d8fb3c2bb4db6230277b714fe4eae04f659d1fad9e113529a3d924cef75d245f35d9b58db4d1c97735d23ff9a82345d245f35d9b5a81a3d924cef75d966ecf81b58db4d1c97735d5a50aca6745d966ecf81b586c40c5c0c3529a3d924cef75d2f69a29ef686d8a0d3853580e15f1001b335d4cf39808745d672557ee35a1582bdc00346d8fb3c2bb446d8fb3c2bb586d8fb3c2bb529d1fad9da0b41d8a9c3dae34e158235982f44c1bb3ae4745d72fd830c359d6de6ad85369445a66189740483b0643174e669c9246d7dd052d5aea1e90a525a2e905a80c35b2f66eb056e5acf5f91f4e33b4e976fc590da0eb3bb7a549a46d7dd052d5a1234038cd5a28f8658783fb4e974455345a0928b8e31c3a4956e63b1307294853d74a5c26424d47548298536da74a5f0bd60d0766e2f2400d3759dd8bba0d27548298464dbcba987654321095f1758,
   0x1b628424b8d1b63e9d9e6d1b256e20e4dcb1b63e9d9e6d762dc04363dca1b628424b8d1b63e9d9e6d1b256e20e4dcb1b63e9d9e6d748205c5d0dca41b628424b8d1b63e9d9e6d1b256e20e4dcb7549a51010da81b63e9d9e6d1b628424b8d1b256e20e4db757261709adac61b628424b8d751167780ddb762d27fb9fda130896c002d69751f88f9d5d3759b24c877d0097a0acafdd762bd770b7d11b256bd18ed75cbe3f8dadb75cbe33328da1b256bd18ed097a0acafddb097a0acafdda6c74801cf324d41b628675ced75e03e5144db7549a51010da74801cf324d481b628675ced751167780ddb75cbe33085da74801cf324d43f5e4db3e2d8130896c002d69751f88f9d5d3759b24c877d07097a0acafdd091b5a7436d11b127415aed7482b39470dc759ddbd2a4d8b76d4935c1bd4759c955fb8d6091b731f73d091b5a7436d175e02975f2da2db6f6ca71d47482d4061adb130896c002d69751f88f9d5d3747eb67682d0097a0acafdd0928f89cdbd174a5c26424d42480b05552d097a0d1c13d80928f89cdbd1097a0d1c13db121ceac54bd4097a0d1c13d69751f88f9d5d374914e7e2ad0752,
   0x1b628424b8d1b63e9d9e6d1b256e20e4dcb1b63e9d9e6d754ee4f61edca1b628424b8d1b63e9d9e6d1b256e20e4dcb1b63e9d9e6d748205c5d0dca41b628424b8d1b63e9d9e6d1b256e20e4dcb7549a51010da81b63e9d9e6d7b92831172dc61b628424b8d755696c313db754814a912da130896c002d69751f85e4cfd5759b24c877d0714faacfa9d1b256bd18ed757524155ddb754ee4f61eda7b92831172d6c74801cf324d41b628675ced3fcadcf3a6db3fcae88914da74801cf324d481b628675ced755696c313db754814a912da74801cf324d4759c729e8dd8130896c002d69751f85e4cfd5759b24c877d0748bb5829dad091b5a7436d1759b24cb1ad485591d809bd759ddbd0e2db7549a51010da1bf923e1c3d485417485496d7b92831172dc1bfa897ba5d4759c955df6d862480b05552d091b5a7436d1755696c313db754814a912da1b90bc2e38d41bf8f89f9ad8130896c002d69751f85e4cfd5759b24c877d048bb5829dad0928f89cdbd11b63ece8b6d4760202efd5d8762bd77198d9751f85e4cfd5759b24c877d0732,
   0x12bfe11257d854fa6dbfbd130899db2fd75770aa3f6dcb748205c5d0da412bfe11257d750c914b08d43854fa6dbfbd12bfe11257d750c914b08d4312bfe11257d59dff130bad4a130899db2fd74d2d54ea0dc5c5e0334dadab912bfe11257d74801cf324d4712bfe11257d77d8cf23d3d451b65d00a55d174dd046bafd874c761e050d6759b24c877d20,
   0x12bfe11257d854fa6ddbdd130899db2fd7ad5bdb37cdcb748205c5d0da751f5aa6c0d5412bfe11257d854fa6ddbdd751f5aa6c0d5412bfe11257d59dff130bad4a130899db2fd74d2d54ea0dc5c5e0334dada7482d4061ad5b912bfe11257d74801cf324d4712bfe11257d5c5e0334d4d437491451edbd174dd046bafd874c761e050d6759b24c877d20,
   0x1b628424b8d1b63e9d9e6d1b256e20e4dcb1b63e9d9e6d1b628424b8d1b256bcfcedbca1b628424b8d1b63e9d9e6d1b256e20e4dcb1b63e9d9e6d748205c5d0dca41b628424b8d1b63e9d9e6d1b256e20e4dcb1b628424b8d1b63e9d9e6d1b256bcfcedcb1b628424b8d1b63e9d9e6db4a81b63e9d9e6d1b628424b8d1b256e20e4db72848fa090dac61b628424b8d1b63e9d9e6d1b256e20e4dcb1b63e9d9e6d1b628424b8d1b256bcfcedbca1b628424b8d1b63e9d9e6d1b256e20e4dcb1b63e9d9e6d1b628424b8dca41b628424b8d1b63e9d9e6d1b256e20e4dcb1b628424b8d1b63e9d9e6db1b628424b8d4a81b63e9d9e6d1b628424b8d1b256e20e4db1b628424b8dac62750c914865d01b628424b8d1b63e9d9e6d1b256b173cdc7566cc93bed8b1b628424b8d750c91504edb74816d7e0cd4751f85e934d8a7533e13f50d61b628424b8d5f6cf4ddbddb1b628424b8d1b3b2d6c66db1b628424b8d41b628424b8d8a130896c002d62750c914865d0985591d663dd1b127415aed7482b39470dc750f485292d8b750e01dfa6d685591d663dd2fa72ec0bbdb130899d346d62747eb675a1d01b63ecf0aed747eb675a1d0cba98765432109afcacba987654321093f4cba987654321098f958565f689c7d750c914b08d485591d809bd750f4850d0db750f53215eda750c914b08d48750c914865d0762a70f5d7d585591d809bd750c914b08d485591d809bd750c914b08d48750c914865d0762a70f5d7d5cba987654021390fbcba987654321099faccba987654321094f6cba987654321092f2cba987654321097f93cba987654321096f71,
   0x3f336b349ed3f2e8d26bad3f10022150d691b628424b8d3f336b349ed78f9a85dbdd9b83f336b349ed3f2e8d26bad3f10022150d6927a91a4813bda751f6d4b64d73f2e8d26bad74917cd766d67533ce6021d2753529e305da751f6d4b64d7536d346602ad858f37eaefd0939cec085dc636d346602ad5e3b71fdfcd74ba390f94db6974a45afbe6d10939cec081d809797d1c2cd2781a3e2f62da74801cf324d768f5a7ce4bd097b7bb781db097bb4e03dd6092f864fb0d8091e19fef8d2097ad8c69dda097afb895dd75036d346602ad097a20276ed13ecd95ae42d762d24e73ed965db7158996d3f336cc002d09442aca23d9b1bb95f9520d68759b24cb1ad27a91a4813bda751f6d4b64d75db7158996d750c914ccadb5db7158996d1be6fd4876db81b62835b46d61ba7982c84d2753529e305da24574f3196d7574a5ddea62d034,
   0x7e5d1bd8d9a260e4ad7b3a26112d88cfae98ec3c0a1b940260e4ad7b3a26112d88cfab41773b9e1b9527e5d1bd8d9a260e4ad7b3ae9557982f9b4110b0b9b4229a260e4ad7b3a26112d88cfae98ec3c0a1b940260e4ad7b3a26112d88cfab41773b9e1b952260e4ad7b3af0cf96fd05b4260e4ad7b3ae94bba5069b410626112d88cfae9a321f77db8260e4ad7b3a26112d88cfab3eeb74c29b9527e5d1a4d75acd2ab6f885b4e94e72e195a0eec0278171b2260e4ad7b3a8f8642c04bb4e94bbbdbcda0260e4ad7b3b2716e922f9aecdac7e5d1bd8d9ae8fd6ced05a07e5d1bd8d9ae8fd6ced05a12ec54e1ed71a63624e82b5dae9a321f77db859d1d80e25a0eb3bb7a549b05d294d0e91a6ebc4657653b36e922f9aecdac47e5d1bd8d9ae8fd6ceb43a07e5d1bd8d9ae8fd6ceb43a12ec54e1ebafa63624e82b5dae9a321f77db859d1d80c63a0ea1e90a525b05d294d0ccfa6ea92e059afb36e922f9aecdac7e5d1bd8d9ab3f5f1d075a0260dd9d723b2ec54e1ebafa6723df47eebb6e922f9aecdac427e5d1bd8d9ad1eb4f9c97ae8fd6cf089b4d1eb4f9c97a5a4bbdfcdbb5007e5d1a4d75a3624e82b5dae98ec3c0a1b94e94e72da8da0eec0277a69b27e5d1a4d75a3624e82b5db45a4bbdfe9da116e922f9aecdac7e5d1bd8d9ae8fd6ced05a0eb364999b9b6e922f9aecdac47e5d1bd8d9ae8fd6ceb43a0ea19229995b6e922f9aecdac7e5d1bd8d9a123c33fdf1a03624e82b5db636c7d9e15dac430af70eb31daec54e1f0f5b4e94bbbd4c5a0261133b65fae9a321f77db847eb09dbd3b4e94bbbd4c5a0261133b65fb3636c506b68daceb36499635a4ea19229611a3338e834130896c467d1307256bd9d3f336b32dcdac1307256bd9d7867cb7e82da74a5f0bd60d0766e2f2400d38130896c467d3f3419017cdc775d5cadc2d8b74917cd766d668f5a2666dd7890c53e76da74a5c26424d068f5a2666dd4a6d062236da245750bd45d08775d5caa3edb74917cd766d624574f3196d34cba98765431209cf2cba98765432109cf175,
   0x1307256bd9d130896c467d12bfe11257dca1307256bd9d130896c467d12bfe11257dc130896c467d12bfdf86f3dcba9130896c467d1307256bd9d12bfe11257dac71307256bd9d130896c467d12bfe11257dca1307256bd9d130896c467d12bfe11257dca9130896c467d1307256bd9d12bfe11257dac7130896c467d1307256bd9d12bfdf86f3da1307256bd9d7c1307256bd9d130896c467da9b51307256bd9d130896c467d12bfe11257dca1307256bd9d130896c467d12bfe11257dc130896c467dba9130896c467d1307256bd9d12bfe11257dac71307256bd9d130896c467d12bfe11257dca1307256bd9d130896c467da9130896c467d1307256bd9dc7130896c467d1307256bd9dc1307256bd9d9b531307256bd9d130896c467d74c47de5aadc747eb67bc8db74c47de820d9a74a5f0bd60d71307256bd9d67c6e0b17eda1b63e9d572d738cba98765432109df6cba98765432109bf4cba987654312091f2cba987654321091f10,
   0x1b256b173cd1b256b174ad1b256e20e4db1b39cb798ed1b39c7c458dc76d0d3f128db76cf6d835ad876ce1cd104d67a3cfb252cd27a3cfb17fdd19a12d5ab38e7d1b652e579cd7733ec1bbfd96774151e555dc1b652e579cd7020cb412ed9875b7821844d2751f6d4b64d11b628595f8d1b39c7db34db79c06861d8d97711c36ebad825848a0ef6d224ec754216d176ce1bbac2dca712d5ab38e7d1b652fe300d773f6b2201d98774151caf7db1b652fe300d65fbdeee9ad9675b76c5cd8d2751f578ff8d11b63ecaf1cd1b3b2d7614dc79bf020e66d976fd4f97a0d6258474545cd224ec5f877cd176cf6bbfd6dba12d5ab38e7d701e70b742d865faeb9740d675b7821844d2751f6d4b64d112acf41bb3d12ae44ce09d612ae406041dc12acf1e4cfdb25848a0ef6d224ec754216d1a75774151b099d3774151890cd04,
   0x1b3b2d7614d74dda67c74d01b2813b1aad1b13bb731ada1b1274ce40d1b13b70800dc59fb1d2280da2d47bcce66d6749676ff12d172585950bbd472586ef1d7d2574b503c11dd0b8585c1543bd1b628431d8d77d8cf0975d52748218fd4ada74ba390f94d67481638adbd174ba4ecb1cd07283bfd6a3db97283bfdbe9d6f4fe496abdc74801da913d11b6285bd3cd701e140605d541b6285bd3cd701e13eba7d53fc93b8ebed425a0c00af1dd04826ebbb7ddb4826d3991bd972512cf6c3ed1b63e9a1a6d67574aaa65fd1854ec02a2dd7522613465da1b63e9a1a6d675715811aad12f1826cfbbd54854ed756cbd750e0317e5da1b63e9a1a6d675716db2c6d12f1826b55dd51bf630a77ad4259dc8fcc19d06f82a7208cd481cb8a8b7dc74c761e050da1b63e9a1a6d6482087b2d1d1480a1fcd5dd58518bbc55fd481cb8a8b7dc1b63e9a1a6d6482087b2d1d12444d764d9da245a062a2ad548518bbc55fd481cb8a8b7dc1b63e9a1a6d6482087b2d1d11bf2a5dedad4125e092bbbda127337f10cd5259dc8fcc19d0b4826d20d7bd94826a3b45dd738,
   0x1b3b2d7614d1b628431d8d253d592faad6f87680410d651b628431d8d7720de914fd541b628431d8d75ef5ae5cfd525166532b98da750e01d6dcd191b2813b1aad1b13bb731ada2584a13e46d77b3fc92d8d676d9846739d475bc5d6715d277d9713498d15793b4eaf1cd9b2584a51ac0d1b6285bd3cd701e140605d541b6285bd3cd701e13eba7d57809fd399dd427021be68b8d15f6a8eff91d91b652e232ad1b39c7db34da775d5d6654d57712712e79d475e24794b9d2487a19ef02d16f4fe6f16cdc793b4eaf1cd9b72584a51ac0d5eea59e10fd768ff807f1da7682777634d62f1826cfbbd545eea59e10fd75cbf5f1feda75cdbd5881d675e7a901b1d576a749d28dd4276a7ebfdb4d176828d31bcd92584a13e46d7682777634d655cdbea037d576d9846577d475bc5d6553d276a7ebfdb4d17659d3dbe4d9b766e2f16e0d732584a51ac0d5f08e70bcfd74c5b05cfbda74ba390f94d62d4de14e7bd545f08e70bcfd74c599305dda74ba390f94d62d4de1341dd574dd04514dd4274dda67c74d174ba4ecb1cd92584a13e46d74ba390f94d655cdbe78aad576d98462d4d475bc5d62b0d274dda67c74d17491957544d9b74a5f0b040d72584a51ac0d1b6236c671d41b621f99d3d21b6210ef40d11b652e212cd955cdbe78a8db1b63e9c924d7308,
   0x1b3b2d7622d2512d017bed1b6285bd3cd1b652e232ad1b39c7db34dab871b3b2d7622d1b652e232ad1b6285bd3cd1b39c7db34dba1b652e232ad1b6285bd3cda8741b3b2d7622d1b652e232ad1b6285bd3cd1b39c7db34dba1b652e232ad1b6285bd3cda870211c3d91d4721b628431d8d1b12771cb6db1b256b18fcd7153c3240cdb7021beaaa3d877fe2fb366d477fcd43082d27c7283bfdbe9d2512d017bed1b1274ce40d1b127415aeda1b13bab008d78b1b63eda940d76fd4f97a0da1b65338b08d76fd4f97a0da1b65338b08d8741b63eda940d75cbca7afcda1b65338b08d75cbca7afcda1b65338b08d8777d8cf0971d4277d9717683dc52512d017bed7283bfdbe9d85924b0226d7659d4a1a4dab766e2f16e0d788592ed2d4dd762d1e0db4da7283bfdbe9d771246b1b7db768ff807f1da8766e039ffad748592ed2d4dd759c969a9ada7283c1674dd75e21d17f7db75cbb34e5eda8766dec735cd776a749d28dd42762bd82daedc7659bb3e06d532512d017bed7283bfdbe9d85924d5369d7491963b04dab74a5f0b040d788592ef7e90d7481638d7eda7283bfdbe9d771223eecadb74c5b05cfbda874a5c5395ad748592ef7e90d7481638bbcda7283c1674dd75e1fa550adb74c599305dda874a5ae0cbcd774dd04514dd4274801dad78dc74917cd766d51b63e9a1a6d301b3b2d7622d1b652e232ad1b6285bd3cd1b39c7db34dba7021be68b8d875225ff33ed4750e01bc7ed271b628431d8d1b12771cb6db36d0665970d7c77d9713498d5cba9876540213a0f3cba9876543210a0f01cba9876543210a1f96]

private def tableOK (j : ℕ) : Bool :=
  let z := treeCodes.getD j 0
  verify M j (M j) (z % 16) (readTree 16 (z >>> 4)).1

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
private theorem tab72 : ∀ j : Fin 8, tableOK (72 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab80 : ∀ j : Fin 8, tableOK (80 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab88 : ∀ j : Fin 8, tableOK (88 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab96 : ∀ j : Fin 8, tableOK (96 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab104 : ∀ j : Fin 8, tableOK (104 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab112 : ∀ j : Fin 8, tableOK (112 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab120 : ∀ j : Fin 8, tableOK (120 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab128 : ∀ j : Fin 8, tableOK (128 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab136 : ∀ j : Fin 8, tableOK (136 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab144 : ∀ j : Fin 8, tableOK (144 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab152 : ∀ j : Fin 8, tableOK (152 + j.val) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem tab160 : ∀ j : Fin 3, tableOK (160 + j.val) = true := by decide +kernel

set_option maxHeartbeats 1400000 in
private theorem tableValid (j : ℕ) (hj : j < 163) : tableOK j = true := by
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
  by_cases h72 : j < 80
  · rw [show j = 72 + (j - 72) by omega]; exact tab72 ⟨j - 72, by omega⟩
  by_cases h80 : j < 88
  · rw [show j = 80 + (j - 80) by omega]; exact tab80 ⟨j - 80, by omega⟩
  by_cases h88 : j < 96
  · rw [show j = 88 + (j - 88) by omega]; exact tab88 ⟨j - 88, by omega⟩
  by_cases h96 : j < 104
  · rw [show j = 96 + (j - 96) by omega]; exact tab96 ⟨j - 96, by omega⟩
  by_cases h104 : j < 112
  · rw [show j = 104 + (j - 104) by omega]; exact tab104 ⟨j - 104, by omega⟩
  by_cases h112 : j < 120
  · rw [show j = 112 + (j - 112) by omega]; exact tab112 ⟨j - 112, by omega⟩
  by_cases h120 : j < 128
  · rw [show j = 120 + (j - 120) by omega]; exact tab120 ⟨j - 120, by omega⟩
  by_cases h128 : j < 136
  · rw [show j = 128 + (j - 128) by omega]; exact tab128 ⟨j - 128, by omega⟩
  by_cases h136 : j < 144
  · rw [show j = 136 + (j - 136) by omega]; exact tab136 ⟨j - 136, by omega⟩
  by_cases h144 : j < 152
  · rw [show j = 144 + (j - 144) by omega]; exact tab144 ⟨j - 144, by omega⟩
  by_cases h152 : j < 160
  · rw [show j = 152 + (j - 152) by omega]; exact tab152 ⟨j - 152, by omega⟩
  rw [show j = 160 + (j - 160) by omega]; exact tab160 ⟨j - 160, by omega⟩

/-- Every descent uses a certificate earlier in the table. -/
theorem allKills (j : ℕ) (hj : j < 163) : Kill (M j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hh := tableValid j hj
    unfold tableOK at hh
    exact kill_tree M j (M j) _ _ (fun i hi => ih i hi (lt_trans hi hj)) hh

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
      verify M 163 b 0 (leaf ((z >>> 177) % (2^63)))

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
    0x4050505050304060606060406060604060604060206060606030606060606060606060206060603060606060602060603060602060302020405050505041c1c1c041c1c041c041c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c04050505041c1c041c041c1c1c1c1c1c1c1c1c1c040505041c041c1c1c1c0405041c0105050505031c1c1c1c1c1c1c1c1c1c1c1c1c031c1c1c1c1c1c1c1c031c1c1c1c031c03050505051c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c0505051c1c1c1c1c1c1c05051c1c01050505031c1c1c1c1c1c1c1c031c1c1c1c031c030505051c1c1c1c1c1c1c05051c1c010505031c1c1c1c031c0305051c1c0105031c030101041d1d1d1d041d1d1d041d1d041d021d1d1d1d1d1d1d1d1d021d1d1d1d1d021d1d0202041d1d1d041d1d041d041d1d1d1d1d1d1d1d1d1d041d1d041d041d1d1d1d041d041d012a2a2a2a2a2a2a2a2a2a000003a8a913afb8f80838c1c609b02b80bb809a08c881880a80380f80ff20b1d92bce450214f80838c1a609b02b80bb809a088883880a80380f80ff4628b159a44e3d0214f80838c15609b02b80bb809208c881881a80380f80ff4646000003a956287438f80838c13609b02b80bb8092088883881a80380f80ff4646462a2a2a2a2a2a3128d9a5463c8214f80838c13606702b80bb009608a882881280780f80ff4754472a2a2a47012a2a2a2a2a2a000003ae6db5bb30f80838c13605702b80bb0096088883881280780f80ff4646462a2a2a47012a2a2a460101041d1d1d041d1d041d021d1d1d1d1d021d1d0202041d1d041d041d1d1d1d041d041d012a2a2a2a2a2a000003b338dbf048f80838c13605701780bb0094089883081680780f80ff4646462a2a2a47012a2a2a460101041d1d041d021d1d0202041d041d012a2a2a460101041d02020101011e1e1e1e031e1e1e1e1e1e1e1e1e021e1e1e031e1e1e1e1e021e1e031e1e021e0302022b2b2b2b3918b2512bce458214f80838c1a60ab033807b809a08b082480a80380f80ff000003a8fa8c8428f80834c1a60ab033807b809a083086480a80380f80ff39000003a95116b1a8f80834c1560ab033807b8092087084481a80380f80ff392b2b2b3928b15a1c563c8214f80834c15609b033807b8092085085481a80380f80ff392b2b392b2b2b2b39000003ae68a3f8a0f80834c156067033807b0096087084481280780f80ff392b2b392b2b2b392b011e1e1e031e1e1e1e1e1e1e1e031e1e1e1e031e032b2b2b3a3128da1d4e3c0214f80834c15606702b807b0096086084c81280780f80ff3a2b2b542b2b2b3a2b011e1e031e1e1e1e031e032b2b3a2b011e031e0301011f1f1f1f1f1f1f1f1f021f1f1f1f1f021f1f02022d2d2d3931a0d295ce3c0214f80834c156067017807b0094087084481680780f80ff39394739392d2d3939012d2d2d3a463a3218d295ce438214f80838c136057017807b0094089083481680780f80ff4646462d2d3a47012d2d3a4601011f1f1f1f1f021f1f02022d2d3939012d2d3a4601011f1f02020101011e1e1e031e1e1e1e1e021e1e031e1e021e0302022b2b2b39000003b7fef0cc50f80834c15606700f807b0094086084c81680780f80ff392b2b392b2b2b392b011e1e031e1e1e1e031e032b2b3a2b011e031e0301011f1f1f1f1f021f1f02022d2d3939012d2d3a4601011f1f02020101011e1e031e1e021e0302022b2b392b011e031e0301011f1f02020101011e03020201010101,
    0x405050505030406060606040606060406060406020606060603060606060606060606020606060306060606060206060306060206030202040505050504060606040606040604060606060606060606060606060606060606060604050505040f0f040f040f0f0f0f0f0f0f0f0f0f040505040f040f0f0f0f0405040f000505050503060606060606060606060606060306060606060606060306060606030603050505050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0505050f0f0f0f0f0f0f05050f0f00050505030f0f0f0f0f0f0f0f030f0f0f0f030f030505050f0f0f0f0f0f0f05050f0f000505030f0f0f0f030f0305050f0f0005030f030000040606060604060606040606040602060606060606060606020606060606020606020204101010041010041004101010101010101010100410100410041010101004100410002a2a2a2a2a2a2a2a2a2a000000000000607af8083841c209902b80bb80da08c881880a803801c0ff0000004bccba9228f8083841a209902b80bb80da088883880a803801c0ff460000004bd2289e30f80838415209902b80bb80d208c881881a803801c0ff4646000000000000319af80838413209902b80bb80d2088883881a803801c0ff4646462a2a2a2a2a2a1d12c5b263884a9cf80838413206702b80bb00d608a8828812807803c0ff4754472a2a2a47002a2a2a2a2a2a25b0953a9c8641c4f80838413205702b80bb00d60888838812807803c0ff4646462a2a2a47002a2a2a46000004101010041010041002101010101002101002020410100410041010101004100410002a2a2a2a2a2a2db09d4a140639c4f80838413205701780bb00d40898830816807803c0ff4646462a2a2a47002a2a2a4600000410100410021010020204100410002a2a2a4600000410020200000006060606030606060606060606060206060603060606060602060603060602060302022b2b2b2b390000004bccc12228f8083841a20a9033807b80da08b082480a803801c0ff00000000000060baf8083441a20a9033807b80da083086480a803801c0ff39000000000000315af8083441520a9033807b80d2087084481a803801c0ff392b2b2b390000004bd7ed97a8f808344152099033807b80d2085085481a803801c0ff392b2b392b2b2b2b391db0953aa48641c4f808344152067033807b00d60870844812807803c0ff392b2b392b2b2b392b0011111103111111111111111103111111110311032b2b2b3a2512cdb1e388429cf80834415206702b807b00d6086084c812807803c0ff3a2b2b542b2b2b3a2b00111103111111110311032b2b3a2b0011031103000012121212121212121202121212121202121202022d2d2d392d9a4d316388429cf808344152067017807b00d40870844816807803c0ff39394739392d2d3939002d2d2d3a463a2da1cd3164083a9cf808384132057017807b00d40890834816807803c0ff4646462d2d3a47002d2d3a460000121212121202121202022d2d3939002d2d3a4600001212020200000011111103111111111102111103111102110302022b2b2b392db0a549940639c4f80834415206700f807b00d4086084c816807803c0ff392b2b392b2b2b392b00111103111111110311032b2b3a2b00110311030000121212121202121202022d2d3939002d2d3a46000012120202000000111103111102110302022b2b392b00110311030000121202020000001103020200000000,
    0x404050503030404050503040406060404060202020405050303040505030406060406020505030305050310101005030305031001010101040405050304040606040406020202040505030410100410020505031010100503100104041010040410020202041010041002101010100404100202020410021000000000000405050303040606030406060406020505030311110311111105030311031101010101041c1c03041c1c041c021c1c031c1c1c1c031c01041c1c041c021c1c1c1c000000000011110303111103111111110303110311010101011c1c031c1c1c1c031c0100000000001103031103110101010100000000000000000000000405050503040606060406060202020505050310101010100205050310101001010101041010100410100202021010101010021010100104101002020210100210000000000011111103111111111102111103111111010101011f1f1f1f1f022d2d3a010000000000111103111111010101010000000000000000000000101010101010100202021010101010020101010110101002020210100201000000000011111111110201010101000000000000000000000010101002020201010101000000000000000000000000000000000000,
    0x40406060202040406060204040f0f04040f040400040606020204000000000000607af8083841c2099033807b80da18d0c1580ac03801c0ff000000000000319af808384132099033807b80d21890c3581ac03801c0ff020435085be192cc2254f808384132067033807b00d618b0c25812c07803c0ff47044700111102022d358854e2a1c39254f80838413206700f807b00d418a0c2d816c07803c0ff022d47001102022d020002020000,
    0x3050606040203060606020306060203060203020203050606040306060603060603060303050f0f030f0f030f0303050f030f0303050300050606040206060602060602060202052a2a04470843b251ad96496cf80834415209902b80bb80d2284a85881a803801c0ff54475447052a2a475447052a4700101004021010021002022a2a044754472a2a47001004021002022a04470004020200000306060602030606020306020302020311111103111103110303111103110303110300121212021212021202022d355882c9241e38c4f808344152057017807b00d42852854816807803c0ff3a4754472d3a47001212021202022d3a4700120202000003111102031102030202031111031103031103001212021202022d3a47001202020000031102030202031103001202020000030202000000,
    0x40404040401040404040106060601060601030101040404040404040404060606060603040404040404040e0e0e04040404040e0404040004040404040506060606060606060304040404050e0e0e0e0e040404050e0e0404050005050e0e050e0e0e0e0e05050e050e0e0505050005050e050e0e050505000202020000040404040104040401060601060101040404040404041010100404040404100404040004040404101010101010040404101010040410000510101010100510100005101000000404040104040110010104040404041004040400040404101010040410001010100000040401040101040404000404100000040101000000040404040106060601060601030101040404041e2c2c1e2c030404041e2c1e04041e0005111111111111111103053a3a1e541e053a1e00051111111111053a1e000202020000040404011212011201010404042c2c2c04042c00203a3a2dc8a411b5063844f80838412a04b013807b01541490c2580b40b403c0ff5454203a5400203a54000004040112010104042c00203a540000040101000000111111011111010301011e2c2c1e2c031e2c1e001111111111031e3a1e000202020000121201120101202c2c00203a5400001201010000001111010301011e2c0300020202000012010100000002010100000000,
    0x40406060303040506060305050e0e05050e020202040406060304000003a8aa639778f80838c1c6093025809b819a14c8c11805401c0f80ff0a9d12343e4d81c4f80838c126093025809b81921488c31805401c0f80ff0000000000007892f80824c126093025809b81821408c71805401c0f80ff050b149a2d3e4581c4f80838c12604b025809b01961488c2180d401c0f80ff0000000000007892f80824c12604b025809b01861408c6180d401c0f80ff050000000000007892f80824c09604b025809a018e1408c4181d401c0f80ff0204040f0f04130c1aa54e3d81c4f80838c12604b013809b01941498c21809403c0f80ff0000000000006d22f80824c12604b013809b01841418c61809403c0f80ff100000000000003e42f80824c09604b013809a018c1418c41819403c0f80ff1004040f040000000000005d22f80824c096027013809a01881438c41811407c0f80ff10010101010406060303051e1e03051e11020202042c2c033a29d4e35893a0419cf80838c12604b013807b01941490c2580b403c0f80ff2135a89cc65381c4f80824c12604b013807b01841410c6580b403c0f80ff3a21ad3095c64b81c4f80824c09604b013807a018c1410c4581b403c0f80ff02042c123a29a4b10dd64381c4f80824c096027013807a01881430c45813407c0f80ff13010101011e1e03031e1e030202022c2c033a000003b801ff0490f80824c09602700f807a01881420c4d817407c0f80ff02010101011e0303020202010101010101010101,
    0x50506060603050506060605051d1d05051d050501,
    0x40406060303040406060304040606040410040400040506060304050606040510040500050506060505100505000505100505000202000004040606030404060604041004040004060606041010041000051010051000051000000404060604041004040004101004100010100000040410040400041000000101000000040606030304060603041e1e041e0005060603051e1e051e00051111051e000202000004060603042c2c042c003a51a412c8db603964f80838412204b013807b01d41490c2580b403c03c0ff000003a38c526cc8f80824412204b013807b01c41410c6580b403c03c0ff3a5b14e1ba2d0841bcf8082440c604b013807a01cc1450c4580b403c07c0ff003a59a460ab3954829cf80824409604b013807a01cc1410c4581b403c07c0ff0000041212042c003a59ad612338cc029cf808244096027013807a01c81430c45813407c07c0ff00000101000000060603031e1e031e1e001111031e1e00020200001212032c2c003a5ad3624994083a14f80824409602700f807a01c81420c4d817407c07c0ff000001010000001103031e0300020200000101000000010100000000,
    0x404050603030405050603050505060505050202020404060603040506060505000000000000389af808244122049024809b01c61608c6180d401c00e0ff0505020404060604000002919548c4a0f808384122049013809b01d41698c21809403c01e0ff000000000000709af808244122049013809b01c41618c61809403c01e0ff05000000000000709af808244092049013809a01cc1618c41819403c01e0ff0504042c040000000000005d22f808244092027013809a01c81638c41811407c03e0ff3a000000000405060303050506030505110202020406060305000003dac5201b70f808384122049013807b01d41690c2580b403c01e0ff000000000000709af808244122049013807b01c41610c6580b403c01e0ff05000000000000709af808244092049013807a01cc1610c4581b403c01e0ff02042c2c3a5124d9e328c381c4f808244092027013807a01c81630c45813407c03e0ff3a00000000050603030511030202022c2c033a000003b9b2b3f738f80824409202700f807a01c81620c4d817407c03e0ff0200000000110303020202000000000000000000,
    0x50506060603050506060605050606050510050500,
    0x5050506030305050506030505050605050501010105050603030505060305051d05050105060303051d03051d051d03031d031d0000000005050604030505060405051d02020105060403051d04051d021d04031d041d0000000005060404051d040202021d04041d0402000000001d040402020200000000000000000005050603030505060305052b01010105060303052b03052b012b03032b032b0000000005060603055e530bca141828acf80830416204d015805b01d4325222520d205a01e0ff5ace4201398d308cf8082c416204d015805b01c432d226520d205a01e0ff05535e4102389ca88cf8082c409a04d015805a01cc329224521d20da01e0ff01000003d08b0806e0f808304182033015805b01d83232215205201a03e0ff000003d032202bd0f808304162033015805b01d03272235205201a03e0ff035b11c0a3d62c8164f80830409a033015805a01d83232215215209a03e0ff000003d177c3e010f8082c409a033015805a01c832b2255215209a03e0ff67000000000000000000007852f80830418202b015805b01d8323220520d201a03e0ff000003d6270e8e90f80830416202b015805b01d0327222520d201a03e0ff04000003d631eb7fb8f80830409a02b015805a01d8323220521d209a03e0ff4b8a5e1b2854108cf8082c409a02b015805a01c832b224521d209a03e0ff0200000000000000000005060303052b030101012b03032b0301000000000000000000006ca2f80830418202b00b805b01d8322220d209203a03e0ff000003d62d303a00f80830416202b00b805b01d0326222d209203a03e0ff03000003d6380d2b28f80830409a02b00b805a01d8322220d21920ba03e0ff4491de232853888cf8082c409a02b00b805a01c832a224d21920ba03e0ff010000000000000000002b030301010100000000000000000000000000000005050606030505060605051d01010105060603051d1d051d011d1d031d1d1d0000000005060604051d1d0202011d1d041d1d02000000001d1d0402020200000000000000000005060603052b2b0101012b2b032b2b0100000000000003c7567f1250f80830418202b00b803b01d8322220920b203a03e0ff5aa0c99456338164f80830416202b00b803b01d0326222920b203a03e0ff5a000003c6fce9c4f0f80830409a02b00b803a01d8322220921b20ba03e0ff000003c79ff36e80f8082c409a02b00b803a01c832a224921b20ba03e0ff010000000000000000002b2b0301010100000000000000000000000000000005060606051d1d0101011d1d1d1d1d01000000001d1d1d0202010000000000000000002b2b2b0101010000000000000000000000000000001d1d1d01010100000000000000000000000000000000000000000000,
    0x50505030303050505030305050503010101010101050503030305050303050503010101050303030503030503010303030303030000000005050603030505060301010101010105060303055e45482bb1218a0cf80830416204d019803b01d4325262930b605b01e0ff030101010000000000007832f808304182033019803b01d83232619303601b03e0ff03035b03ae54c2109a84f80830409a033019803a01d83232619313609b03e0ff030100000000050606030101010101010000000000006cc2f808304182033007803b01d83222611307603b03e0ff5a84b65439218a84f808304162033007803b01d03262631307603b03e0ff0301010100000000010101010101000000000000000000,
    0x0,
    0x50506060402050506060405051c1c05051c0303010506060402052a2a04052a2a052a01101004022a2a042a2a011004022a0401040201010506060602051e1e1e051e1e0303011f1f1f022d2a194b0dd643823cf80830c156057017807b0294285281681680780f80ff542d54011f1f022d54011f020101111e1e02111e1e0303011f1f022d54011f020101111e020303011f0201010302010101,
    0x4040406020204040506020405050605050501010104040406020404060604054005050104040406040440044005040404040404000000000404060202040506020505110101010404060204000003b188bf8178f808384112045011807b02d41a90e07812c05a01e0ff000003b188bf8178f808224112045011807b02c41a10e07832c05a01e0ff05000003b1da31d308f80822408a045011807a02cc1a10e07822c0da01e0ff0104041f04000003b1e0531508f80822408a023011807a02c81a30e07822c09a03e0ff2d0000000004060202051102010101041f022d5ca3152e0c01ba14f80822408a02300f807a02c81a20e0f826c0ba03e0ff0100000000030202010101000000000000000000,
    0x5050606040205050606040505060605050f030300050606040205060604052a2a052a00060604022a2a042a2a001204022a040004020000050606060205060606051111030300060606022d0000004bd028f7c8f808304152057017807b02d42852816816807803c0ff542d54001212022d540012020000060606021111110303001212022d540012020000111102030300120200000302000000,
    0x50505040202050505040205050504030303010101050504020205050402050504030301050402020504020504030402020402040000000005050604020505060403030301010105060402051c040303011c04021c040300000000050606040303030101011c1c0403030100000000030303010101000000000000000000050506020205050602050503d92d6320cc1aa4f8082a415205502a803b02c62ac2a1aa32a07a00e0ff0101010506020205000003d53e4d1ab8f808304152055015803b02d42a52a12a16a05a01e0ff0205564c5832b909a104f8082a40aa055015803a02cc2a92a32a26a0da01e0ff01400202000002aeef414628f8083040aa02b015803a02d82a32a22a0ea09a03e0ff0267000000000506060205000003d07e03cfb0f80830415205500b803b02d42a42a1aa12a07a01e0ff5e54482b38921904f8082a415205500b803b02c42ac2a1aa32a07a01e0ff0101015d32e2489c10396cf80830418202b00b803b02d82a22a0aa0aa03a03e0ff000003d0322659d8f80830415202b00b803b02d02a62a0aa1aa03a03e0ff02000003cb7185be78f8083040aa02b00b803a02d82a22a2aa0aa0ba03e0ff000003cc6601b308f8082a40aa02b00b803a02c82aa2a2aa2aa0ba03e0ff01000000004d000002aeefa3bda8f80830415201700b803b02d02a42a1aa12a07a03e0ff5a01010100000000000000000005060202055e44d032b909a15cf808304152055007803b02d42a42a12a16a07a01e0ff02010101400202000002629a108d40f8083040aa02b007803a02d82a22a22a0ea0ba03e0ff0201000000004d0000026299b443d0f808304152017007803b02d02a42a12a16a07a03e0ff02010101000000000000000000400202010101000000000000000000000000000000,
    0x50606060604,
    0x50506060404050506060405050f0f05050f03030305060604040511a2b3c648dd03dcf80831c18e0a702b80bb831a282a80a80381f00f80ff192a343e58d483dcf80831c14e0a702b80bb8312286a80a80381f00f80ff0405131a2bd658cc03fcf80831c14e05702b80bb0316284a81a80381f00f80ff12b1a4c638dd0414f80829c14e05702b80bb030628ca81a80381f00f80ff053121adbe50cc03d4f80829c0ae05702b80ba030e288a83a80381f00f80ff03101004041a312c3e48dd0414f80831c18e05701780bb031c281a81280781f00f80ff1b12a4de50c383fcf80831c14e05701780bb0314285a81280781f00f80ff04311a2c3e58d48414f80831c0ae05701780ba031c281a83280781f00f80ff3192a54e58c38414f80829c0ae05701780ba030c289a83280781f00f80ff1310040431a925d648c383d4f80831c0ae02f01780ba0318283a82280f81f00f80ff041302020202050606060405121b2bce40dd03dcf80831c18e0a702b807b831a282280e80381f00f80ff12a1b3c658d483fcf80831c14e0a702b807b8312286280e80381f00f80ff291a343e58d483d4f80829c14e0a702b807b830228e280e80381f00f80ff052131ad3e58cc03dcf80831c14e05702b807b0316284281e80381f00f80ff132a1dd638cc0414f80829c14e05702b807b030628c281e80381f00f80ff0303032192b43e58d483d4f80831c18e0c7017807b831c281280680781f00f80ff1a2933c648dd03fcf80831c18e0a7017807b8318283280680781f00f80ff1a9323de40d483dcf80831c14e0a7017807b8310287280680781f00f80ff0421b12c3e48dd03fcf80831c18e057017807b031c281281680781f00f80ff2a1b14de50c383c4f80831c14e057017807b0314285281680781f00f80ff2931a4be40dd03fcf80829c14e057017807b030428d281680781f00f80ff23129c5e38d483dcf80831c0ae057017807a031c281283680781f00f80ff312a1dc638d483fcf80829c0ae057017807a030c289283680781f00f80ff031b2295d638cc0414f80831c18e02f017807b0318283280680f81f00f80ff29b125be50cc03dcf80831c14e02f017807b0310287280680f81f00f80ff0431a295d638cc03fcf80831c0ae02f017807a0318283282680f81f00f80ff2b1a155e38cc03dcf80829c0ae02f017807a030828b282680f81f00f80ff13020202021121a9343e48dd0414f80831c18e0a700f807b8318282280e80781f00f80ff2921b43e58d48414f80831c14e0a700f807b8310286280e80781f00f80ff121122931d5e48c383fcf80831c14e05700f807b0314284281e80781f00f80ff2a131dd648c38414f80829c14e05700f807b030428c281e80781f00f80ff030303229b15d648c38414f80831c18e02f00f807b0318282280e80f81f00f80ff2a1b15d648c383fcf80831c14e02f00f807b0310286280e80f81f00f80ff1232291dce50c383dcf80831c0ae02f00f807a0318282282e80f81f00f80ff32a195d648c383dcf80829c0ae02f00f807a030828a282e80f81f00f80ff0302020202112a311dd648c383d4f80831c14e01f00f807b0310284281e80f81f00f80ff12030303020202020202020202,
    0x105050505000105050505010606060106060104010505050500060606060606060404040606060006060604040406060004040404000400010505050501050505010606010601050505050606060606040606060606040606040401050505010505010f010505050f0f0f0f0f0f0f01050501050105050f0f01030103010505050500050505050606060606040505050006060606060406060006060406000400050505050505050f0f0f0505050f0f0f0f0f0f0f05050505050f05050f0f0303030303050505000505050f0f0f0505000f0f0f0f000f0005050505050f05050f0f030303030305050005050f05000f000303030303030003000300010505050501060606010606010401060606060606060404040606060404040404040401050505010f0f010f010f0f0f0f0f040f0f0404010505010f010f0f0f0f0105010f01050505050f0f0f0f0f040f0f0f0f0f040f0f04040505050f0f0f0f0f0f0f05050f0f030505050f0f0f0f0f0f0f05050f0f0305050f0f0303010f0f0f010f0f0104010f0f0f04040404040404010f0f010f010f0f0404010f010f010f0f0f0f0f040f0f04040f0f0f0f0f0f0f0f0f0f0f010f0f01040104040404010f0104010f0f04040f0f010201020102010505050500060606060606060404040606060006060604040406060004040404000400050505051010101010041010101010041010040405050510101010101010050510100305050500131c1c131c041c1c001c1c041c000400050505131c131c1c1c1c0505131c03050500131c131c001c000505131c030500130003001010101010101004040410101004040404040404101010101004101004041010101010131d1d131d041d1d04041320132013131d131d1313101010040404040404041010040410131d04041313020202020202021010100010101004040410100004040404000400101010101004101004041010101010131c00131c041c000400131c131c13130013001300101010040404040404041010040410131d0404131302020202020202101000040404040004001010040410130004001300020202020202020200020002000200010505050501060606010606010601060606060606060606040606060606040606040401050505010f0f010f010f0f0f0f0f0f0f0f0f0f010505010f010f0f0f0f0103010301050505050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0505050f0f0f0f0f0f0f03030303030505050f0f0f0f0f0f0f0303030303030303030303010f0f0f010f0f010f010f0f0f0f0f040f0f0404010f0f010f010f0f0f0f010f010f010f0f0f0f0f0f0f0f0f0f0f0f0f0f030f0f0f0f0303010f0f010f010f0f0404010f010f010f0f0f0f0f0f010201020102011010101010101010100410101010100410100404101010101010101010101010101003131e1e131f131e1e1f1e131e131e03131e131e0303101010101004101004041010101010131f131f131302020202020202101010101004101004041010101010131e131e1313020202020202020202020202020202010f0f0f010f0f010f010f0f0f0f0f0f0f0f0f0f010f0f010f010f0f0f0f01030103010f0f0f0f0f0f0f0f0f0f0303030303030303030303010f0f010f010f0f0f0f010f010f010f0f0f0f030301020102010201101010101010101010101010101003131e131e0303020202020202020202020202020202010f0f010f010f0f0f0f0103010301030303030303010201020102010202020202020202010201020102010201050505050006060606060606060604060606000606060606040606000606040600040005050505111111111111121c1c121c12121c1212050505111111121c12120303030303050505001111111111111c1c001c1c1c1c001c000505051111111c1c1c1c03030303030505001111111c001c00030303030303000300030011111111111111111104121d1d121d04121d04041111111111111220121211111112031111111111111d1d1d1d11111120031111111d0303111111111104121d040411111112111111111d111102020202020202121c1c00121c1c121c04121c00121c0412000400121c1c121c12121c1212121c121203131c00131c131c001c00131c131c03130013000300121d1d121d04121d04041220121212131d131d131302020202020202121c00121c0412000400121c12121213001300130002020202020202020002000200020011111111111111111111121e1e121f12121e1212111111111111121e121203030303031111111111111e1e1f1e0303030303030303030303111111111111121f121211111112031111111f030302020202020202121e1e121f12121e1212121e121203131e131e0303020202020202020202020202020202111111111111121e1212030303030303030303030302020202020202020202020202020202020202020202020211111100111111111111121c00121c1212001200111111111111121c121203030303031111001111111c001c000303030303030003000300111111111111121d121211111112031111111d030302020202020202121c00121c1212001200121c121203130013000300020202020202020200020002000200111111111111121e1212030303030303030303030302020202020202020202020202020202020202020202020211110011111112001200030303030303000300030002020202020202020002000200020002020202020202020202000200020002000200,
    0x4040406010104040406010404040604040404040004040601010404060104040000000000007862f80821410a063031807b03461c30e07803c19603c0ff0404000406010104000003dac4730570f80838410a06300f807b03541ca0e0f807c0b603c0ff01045b0d2ca604193abcf8082140c606300f807a034c1c60e0f807c13607c0ff0002010102010001010000,
    0x5050506040105050506040505050605050503030005050604010505060405051d05050005060401051d04051d001204011d0400020100000505060601050506060505110303000506060105000003acc30df328f80830414a053017807b03542c5281680780b403c0ff5b5014ae1ba0c104f80829414a053017807b03442cd281680781b403c0ff0552c895b624183904f8082940a6053017807a034c2c92836807813407c0ff00121201201d3582a3e490c32cf8082940a602f017807a03482cb282680f817407c0ff0002010000050606010511110303001212012025ad0b1ce4103b2cf8082940a602f00f807a03482ca282e80f817407c0ff0002010000111101030300020100000201000000,
    0x1050506040401050506040105050601050501050005050604040505060405051c05050005060404051c04051c000e04041c0400020200000105060604010506060105110105000506060405000000e4847e7d28f80831414204701d807b0354385220f007815203c0ff20052000121204472000020200000106060601111101110012121247200002020000011111011100020200000102000000,
    0x4040404040004040404040505060605050f020202040404040004040404050f0f050f02040404000404040f0f0f04040004040f01000100040404040005060606051e1e02020204040400134a81dbe10b45210cf808384146059013807b039406d0c1680b403c05a0ff461346020404001346130100010006060600111e1e020202132c0013460201000100111e00020202010001000100010000,
    0x40404010101,
    0x50606060604,
    0x5050606040405050606040505060605050f030301050606040405060604051318da2d3e4c020cf80830c14605702b80bb0396284a81a80380780f80ff12a1bb0dd64c0284f80828c14605702b80bb038628ca81a80380780f80ff05135a3a9d0ce043fcf80828c0ae05702b80ba038e288a83a80380f80f80ff01060604041a294b0dd6438284f80830c18605701780bb039c281a81280780780f80ff1b10d2a5ce43820cf80830c14605701780bb0394285a81280780780f80ff04311a42d8be54839cf80830c0ae05701780ba039c281a83280780f80f80ff3192d258ce43839cf80828c0ae05701780ba038c289a83280780f80f80ff011004041b5ad2148c603bfcf80830c0ae02f01780ba0398283a82280f80f80f80ff040102020101050606060405060606051e1e0303010606060421a94b0dd6438294f80830c186057017807b039c281281680780780f80ff0b5d62c9241839b4f80830c146057017807b0394285281680780780f80ff2921c30dd64b8294f80828c146057017807b038428d281680780780f80ff21341dab8d604b0cf80830c0ae057017807a039c281283680780f80f80ff25b192c638548c6cf80828c0ae057017807a038c289283680780f80f80ff011f1f042db11a56384c0c6cf80830c0ae02f017807a0398283282680f80f80f80ff29b515a38ce0430cf80828c0ae02f017807a038828b282680f80f80f80ff010202010106060606111e1e0303011f1f1222db149d6400bd14f80830c0ae02f00f807a0398282282e80f80f80f80ff2a5b1d14e400bd14f80828c0ae02f00f807a038828a282e80f80f80f80ff0102020101111e12030301020201010202010101,
    0x5050506040405050506040505050605050503030305050604040505060405050000000000007832f80828c14605302980bb03862cca81a803801c0f80ff05050305060404051cada3510c603a84f80830c14605301780bb03942c5a812807803c0f80ff04053190daa54e438254f80828c0a605301780ba038c2c9a832807803c0f80ff051004041d35ae04a410bc14f80830c0a602f01780ba03982c3a82280f807c0f80ff04130101010105050606040505060605050000000000007832f80828c146053029807b03862cc281e803801c0f80ff03030305060604055b5162c8a418392cf80830c146053017807b03942c52816807803c0f80ff5ac963509ba0411cf80828c146053017807b03842cd2816807803c0f80ff05535962c8a418391cf80828c0a6053017807a038c2c92836807803c0f80ff031a3de503294c0abcf80830c18602f017807b03982c3280680f807c0f80ff000003d631ebe218f80830c14602f017807b03902c7280680f807c0f80ff041d35e2a38490c39cf80830c0a602f017807a03982c3282680f807c0f80ff1b5295a38ce0435cf80828c0a602f017807a03882cb282680f807c0f80ff1301010101050606060525359ac90c603a84f80830c14605300f807b03942c4281e807803c0f80ff2a10cb1dd6438254f80828c14605300f807b03842cc281e807803c0f80ff03030321cde502b1438abcf80830c18602f00f807b03982c2280e80f807c0f80ff252de31c8410bb9cf80830c14602f00f807b03902c6280e80f807c0f80ff12000003d6380d9498f80830c0a602f00f807a03982c2282e80f807c0f80ff22db151c8c603b5cf80828c0a602f00f807a03882ca282e80f807c0f80ff030101010111252db6049c10bc14f80830c14601f00f807b03902c4281e80f807c0f80ff12030303010101010101010101,
    0x40405050202040405050204045ad0ce1c3013a0b4f8083840b2059013809a03dc0698c32819403c01e0ff460404460000000405050202040654209ac85b61391cf8083840b2059013807a03dc0690c3681b403c01e0ff02044d298a415b60391cf8083840b2027013807a03d806b0c26813407c03e0ff4600000006060202065a2d1ce314083b5cf8083840b202700f807a03d806a0c2e817407c03e0ff0200000006020200000000000000,
    0x404040501010404040501040404050404040000000404050101040405010404670000000405010104000003dac4730570f80838408a02300f807a03d81aa0e0f807c0ba03e0ff0100000002010100000000000000,
    0x40404040400040404040004040400010100010000,
    0x40404040000040404000004040000010000000000,
    0x40404000000,
    0x50606060604,
    0x50505040404050505040405050504050505020202050504040405050404050504050502050404040504040504050404040404040000000005050604040505060405050602020205060404050604055c0e202b39d49244f8082840b2059013807a03cc2692c3681b403c01e0ff020604045d1e292338cc0244f8083040b2027013807a03d82632c26813407c03e0ff04670000000005060604050606020202060604000003d6380d2b18f8083040b202700f807a03d82622c2e817407c03e0ff000003d177c44990f8082840b202700f807a03c826a2c2e817407c03e0ff0200000000060606020202000000000000000000,
    0x505060604040505060604050506060505060303000506060404050606040506060515a3b2e51c8843dcf8082840ae05702b80ba03ce288a83a80380f807c0ff0006060404060604000003b00512b638f8083040ae05701780ba03dc281a83280780f807c0ff000003b4d03881d0f8082840ae05701780ba03cc289a83280780f807c0ff000604041dad326494083bdcf8083040ae02f01780ba03d8283a82280f80f807c0ff04000202000005060606040506060605060603030006060604060606000003b00512b638f8083040ae057017807a03dc281283680780f807c0ff5a294631d0cb8514f8082840ae057017807a03cc289283680780f807c0ff000606045aa1d63148c38514f8083040ae02f017807a03d8283282680f80f807c0ff000003b4d038eb50f8082840ae02f017807a03c828b282680f80f807c0ff0002020000060606060606060303000606065a294e31d0c384fcf8083040ae02f00f807a03d8282282e80f80f807c0ff5aa1d63148c384fcf8082840ae02f00f807a03c828a282e80f80f807c0ff0002020000060606030300020200000202000000,
    0x50505060404050505060405050506050505030300050506040405050604050506050500050604040506040559d324ae0410ba44f8082840a605301780ba03cc2c9a832807803c07c0ff0006040459d2b6248410bbdcf8083040a602f01780ba03d82c3a82280f807c07c0ff04000101000005050606040505060605050603030005060604050606055a1460ab39d482a4f8082840a6053017807a03cc2c92836807803c07c0ff000606045d1e3228394c0b0cf8083040a602f017807a03d82c3282680f807c07c0ff59d362a38490c30cf8082840a602f017807a03c82cb282680f807c07c0ff000101000005060606050606030300060606000003d6380d9498f8083040a602f00f807a03d82c2282e80f807c07c0ff5a2d1b6494083d14f8082840a602f00f807a03c82ca282e80f807c07c0ff0001010000060606030300010100000101000000,
    0x50505050404050505050405050505050505030303050505040405050504050505050503050504040505040505050504040504050000000005050506040505050605050503030305050604050506050503050604055d1a632938cc03dcf8082840a202f017807a03c82eb282680f807c03e0ff0500000000050506060505060303030506060555a1e2b148c383dcf8082840a202f00f807a03c82ea282e80f807c03e0ff0300000000050606030303000000000000000000,
    0x305050505020305050505030606060306060306010505050502060606060606060606010606060206060606060106060206060106020101030505050503050505030606030603050505050606060606060606060606060606060603050505030505030e030505050e0e0e0e0e0e0e03050503050305050e0e03050305000505050502050505050606060606060505050206060606060606060206060606020602050505050505050e0e0e0505050e0e0e0e0e0e0e05050505050e05050e0e0505050500050505020505050e0e0e0505020e0e0e0e020e0205050505050e05050e0e050505050005050205050e05020e020505050500050205020000030505050503060606030606030601060606060606060606010606060606010606010103050505030f0f030f030f0f0f0f0f0f0f0f0f0f030505030f030f0f0f0f0305030f00050505051c1c1c1c1c1c2b2b2b2b2b2b2b2b2b2b0505051c1c1c2b2b2b2b05051c2b000505051c1c1c2b2b2b2b05051c2b0005051c2b0000030f0f0f030f0f030f010f0f0f0f0f010f0f0101030f0f030f030f0f0f0f030f030f001c1c1c1c1c1c2b2b2b2b1c1c1c2b001c1c1c2b0000030f0f030f010f0f0101030f030f001c1c1c2b0000030401010000000505050502060606060606060606010606060206060606060106060206060106020101050505052c38382c382c1d1d1d2c382c1d1d2c1d0505052c382c1d1d2c1d05052c1d0005050502101010101010101002101010100210020505052d382d1d1d381d05052d1d000505021010101002100205052d1d0005021002000012121212121212121201121212121201121201012020202c11d0bde32a4c01bcf80832412a05301b80bb0454241e03822220b403c0ff2c2c3a2c2c20202c2c002020202d392d1950c5e32a4b81bcf80834411a04b01b80bb0454241e04821a20b403c0ff39393920202d3a0020202d3900001212121212011212010120202c2c0020202d3900000404010100000010101002101010101001101002101001100201011d1d1d2c382c1d1d2c1d1d1d2c1d00101002101010100210021d1d2d1d001002100200001212121212011212010120202c2c0020202d39000004040101000000101002101001100201011d1d2c1d00100210020000040401010000000402010100000000,
    0x5050506020205050506020505050604040404040005050606020505060604040404040005060606040404040400040404040400010100000505060202050506020505084b3c62a1dd1244f808264132063031807b04c61c34c65832c01c03c0ff04040005060602055a9c8d3613a0415cf808304132063013807b04d41c34c25812c03c03c0ff5a9c8d3613a04154f808264132063013807b04c41c34c65832c03c03c0ff0404001212120404000101000005060202055b00d4e229c3920cf80830413206300f807b04d41c24c2d816c03c03c0ff02055300dce229c391ecf8082640c606300f807a04cc1c64c4d826c03c07c0ff001212025b2d0a4994603a94f8083040c602700f807a04d81c64c0d806c07c07c0ff000003d12c168e90f8082640c602700f807a04c81c64c4d826c07c07c0ff00010100001202025b252e048c193bfcf8083040c601f00f807a04d81c44c1d80ec07c07c0ff0200010100000101000000,
    0x3030506020203030506020303050603030503030003050602020305060203051d03050005060202051d02051d000402020402000101000003030606020303060603030f0303000306060203000003b6a5580198f808344112053017805b04d42c16854a14a03c03c0ff5d6131a3c82c096cf808224112053017805b04c42c16814a34a03c03c0ff03000003b6a5580828f8082240a6053017805a04cc2c16834a24a03c07c0ff001212022d5b2d09b924e0428cf8082240a602f017805a04c82c36824a2ca07c07c0ff00010100000303060603030f03030003121203000002629fd51d38f8082240a602f00b805a04c82c2682ca28a07c07c0ff000101000003030f030300010100000101000000,
    0x50505060602050505060605050506050505050500,
    0x50506060603050506060605051111050511050502,
    0x30305050500030505050005050500040400010000030305050503050505121d85363a294c0b9cf80834418602f017807305982c3684488f807c0708ff1ba5b5286490c2bcf80830c18602f017807305982c3680488f807c0f08ff01010103030505030565c9a439328a84f80834418602f00e807305982c2684c88f807c0608ff1843a64dd310aa54f80830c18602f00e807305982c2680c88f807c0e08ff01010103030e01010101010101,
    0x50506060603050506060605050606050511050501,
    0x3030505020203050502020505020204020200000003030505020305050206559a93e32488430cf80834409202f017805a05d82636844a1d207c03e0ff0200000003030505035165c9a438ab0294f80834409202f00b805a05d8262684ca19207c03e0ff6700000003034d00000000000000,
    0x50506060603050506060605050606050506050500,
    0x0,
    0x205050505010205050505021d1d1d021d1d02030205050505011f094a31abc65d02bcf80832c1960c701d80db861c301e00f03408508f80ff10da31ac3e5482bcf80832c18e0c701d80db861c301e00f02408d08f80ff2c1f093b229d5e4c02bcf80832c18e03b01d80db0618303e01f02c08908f80ff2c0303031f2a2a011f10cb229dd64382bcf80832c18e03b01b80db0618303e01f02808b08f80ff2c0303031f2a0103030303010301,
    0x2020202020105050606060505060605050e04040002020202020505060605050e0505000202020205050e05050002020205050002020000050606060105060606050f0f04040005060606052a2a052a00052a2a052a00052a0000060606010f0f0f0404001c2a2a1c2a001c2a00000f0f010404001c2a00000301000000020202020105060606051e1e051e0002020202051e1e051e00020202051e00020200000606060120000003a3ed0fd098f80832411a06301b807b0654143440f03240b403c0ff2c202c0020464620289cd123de3400f4f8082340c604b01b807a064c145440f02a413407c0ff0020460000121201202c00204600000301000000020202011e1e1e1e1e000202021e1e0002020000121201202c002046000003010000000202011e1e00020200000301000000020100000000,
    0x205050505010205050505020505050205050205000505050501050505050505050505000505050105050505050005050105050005010000020505050502050505020505020500050505050505050505000505050505000505000002060606020e0e020e001d1d1d1d1d001d1d0000020e0e020e001d1d000002030000000505050501050505050505050505000505050105050505050005050105050005010000060606061f00000130e5cca5b8f80832418a04b01d80db065c301e00f02c089083c0ff2d1f2d002000000130e5c615b8f80832418a04701d80db065c301e00f02408d083c0ff2c202d00202c00001212121f2d00202c00000303000000060606011f2a2a1f2a000f0f01202a000f0100001212121f2d00202c000003030000000f0f011f2a000f0100000303000000030100000000,
    0x202050501010205050501050505050303030000000202050501020505050404040000000202050502040400000002020400000000000000020505010105050501030303000000020505010b941e4dd3202a94f808324192033015805b06583236217234281283e0ff4e55b0a391c281b4f80832418a033015805b06583236217224289283e0ff140ba64dd3182a94f80831418a033015805b06583236217204299283e0ff000000025e54b11c0a3a812cf80832418a02b015805b0658323620722c289283e0ff591cb654380aa11cf80831418a02b015805b0658323620720c299283e0ff000000000000000505010103030100000058a43653c812991cf80832419202b00b805b0658322620f238283283e0ff565c30a391ca812cf80832418a02b00b805b0658322620f22828b283e0ff0100000000000000030101000000000000000000000000,
    0x2020202020102020202020202020202020202020005050606010505060605052a05050005060601052a2a052a00040401040400030100000202020201020202020202020202000506060105000003b188f726c8f80832411a04b01b807b0654341640f03a40b403c0ff5b5182c8a4163904f80823411a04b01b807b0644341640f03a41b403c0ff0552c98b5824163904f80823409604b01b807a064c341640f03a413407c0ff001212012015d2e3238c81c32cf80823409603701b807a0648343641f032417407c0ff0003010000020202010202020202001212012022b59d148c063b2cf80823409603700f807a0648342641f036417407c0ff0003010000020201020200030100000201000000,
    0x202020202010202020202020202020202020202000202020201020202020202020202000506060105000003dac47933f0f80832411a04b01b80db0654341e40f23860b403c0ff5ce02d09324399ecf80823411a04b01b80db0644341e40f23861b403c0ff0555e0b4812a4399ecf80823409604b01b80da064c341e40f238613407c0ff00030301030300030100000202020201020202020202020202000202020102020202020012120120000003c804f9f650f80823409603701b803a0648343641b232617407c0ff00030100000202020102020202020002020102020012010000020201020200020100000201000000,
    0x20205030101020238965854c2329afcf80832c19603701b803b0698343641b232607c0f80ff010102020101020101010101,
    0x50505060602050505060605050506050505050501,
    0x202020202000202020200050505000303000100000202020200020202000638de35012a4c1a74f80832409603701b803a06d8343641b232607c07c0ff000100000202020002020001000002020001000001000000,
    0x20205030000020205000002020000020000000000,
    0x50505060602050505060605050506050505050500,
    0x50505050502,
    0x5,
    0x10505050500010505050501050505010f0f01020105050505000505050512050de32a39cc1414f80831418603d01e80eb0718383e01f00f81602482ff1f02020205050500120d85632a49c39414f80831418603d01d80eb0718383e01f00f81402582ff1f020202121c0002020202000200,
    0x50505050601050505050605050505050505050500,
    0x50505040405050504040505040406040401010100050505040505050406505e22b9b14c0bdcf80830c0c203d01e807a07981c7411f00f807c0890ff0401010100050505065205e2b1c9438bfcf80830c0c203d00f807a07981c6411f00f807c0990ff120101010025586329c9438bd4f80830c0c201f00f807a07981c4411f00f807c0b90ff1201010100010100,
    0x50505050501,
    0x50505050501,
    0x5,
    0x505040101000505010100050101000101000100,
    0x50505050500,
    0x50505050500,
    0x50505050500,
    0x5,
    0x0,
    0x202020202020406060606041c1c1c041c1c04050106060606031c1c1c1c1c1c1c0505011c1c1c031c1c1c0505011c1c03050501050301010202020202041d1d1d041d1d041d012a4646462a1a12bb0d5e44828cf8082ac13606702b80bb088688a882883280780f80ff472a47012a46462a47012a46010102020202041d1d041d012a46462a47012a460101020202041d012a460101020201010102020202023939392b39392b392b011e1e1e033a2192bb0dd64c028cf8082ac13606702b807b088688a082c83280780f80ff2b3a2b011e1e033a2b011e030101020202023939393939013a46463a47013a4601010202023939013a46010102020101010202020239392b392b011e1e033a2b011e0301010202023939013a4601010202010101020202392b011e0301010202010101020201010101,
    0x20202020202040606060604060606040f0f0405000606060603060606060f0f0f050500060606030f0f0f0505000f0f0305050005030000020202020204060606041010041000060606062a0000004bda8c1c98f8082a413206702b80bb08c688a8828832807803c0ff472a47002a46462a47002a460000020202020410100410002a46462a47002a4600000202020410002a460000020200000002020202020606060639392b392b00060606033a0000004bda8c1c98f8082a413206702b807b08c688a082c832807803c0ff2b3a2b001111033a2b0011030000020202023939393939003a46463a47003a4600000202023939003a46000002020000000202020239392b392b001111033a2b00110300000202023939003a4600000202000000020202392b00110300000202000000020200000000,
    0x40406060202040406060204040606040405040400040606020204060602045d1b613a2c884244f808284132067033807b08c698b0c25812c07803c0ff4704050006060202000000000000607af80828414206700f807b08c498e0c0d806c07803c0ff5a4ae35084193a84f80828413206700f807b08c498a0c2d816c07803c0ff025b61c13a2d084abcf8082840ce06700f807a08cc98e0c0d806c0f807c0ff47001102025a32d194e4083c14f8082840ce01f00f807a08c898c0c1d80ec0f807c0ff020002020000,
    0x202020202020406060603060606030505030503000202020202040606062a09ca5033c62d9154f8082a413205702b80bb08c6a88a838832807803c0ff215bad31e4884244f80826413205702b80bb08c6a80a878832807803c0ff05050002020202041d4ae35884213a94f8082a413205701780bb08c4a89a830836807803c0ff09a5c305294be11cf80826413205701780bb08c4a81a870836807803c0ff2a591a42b638d4839cf8082640ae05701780ba08cca81a87082680f807c0ff00020202041db2d214e4083bfcf8082640ae02f01780ba08c8a83a86082e80f807c0ff0002020000020202020206060603111103050300020202023a0b05d21c294be104f8082a4132057017807b08c4a892834836807803c0ff22d94531e4883aa4f808264132057017807b08c4a812874836807803c0ff3a215c1b2be5084b0cf8082640ae057017807a08cca81287482680f807c0ff000202023a2a1d5b14e4083c6cf8082640ae02f017807a08c8a83286482e80f807c0ff0002020000020202021111031103000202023a22b5949d0c063d14f8082640ae02f00f807a08c8a82286c82e80f807c0ff0002020000020202110300020200000202000000,
    0x303030301010303030301040406060404050202020303030301040606060405050202020606060605050502020205050502020200000000030303010103030301041c1c040502030303011c1c1c0505021c1c1c05050200000000030301010303011c1c050303011c1c050000000003010103011c000000000000000000030303010104060601041010020202060606011010100202021010100202020000000003030101599463cd2b082084f8082c416206900b803b094494e036920b203601d0ff000003d5492a6e38f8082c412a06900b803b094494a036920b20b601d0ff01511be45cb280a084f8082c40d206900b803a094c94e034921b203601d0ff38022b2b01000003d037bed3a0f8082c40d204b00b803a094c94c034921b203603d0ff380200000000030101000002aeefaa5438f8082c40d201700b803a094894c0359213207603d0ff013800000000000000000006060101101001020202101001020202000000002b010100000262999bedd0f8082c40d2017007803a094894c0351217207603d0ff0102000000000000000000100101020102000000000000000000000000000000,
    0x10101010101040406060304040606040405040400040606060304060606040505040500060606060505050505000505050505000202000001010101010404060604041004040004060606041010040500101010050500050500000101010104041004040004101004100010100000010101040400041000000101000000010101010104060603041249d833c62d095cf80829412a063031807b094694b0c25803419403c0ff1e040500060606031a5948abd634015cf80829414a063025807b094694e0c05807419403c0ff259c95360ba84144f80829412a063025807b094694a0c25807419403c0ff1e050500111111050500020200000101010104000003dabf049f70f80829412a063013807b094494b0c2580341b403c0ff00000347aa01c078f80825412a063013807b09449430c6580341b403c0ff04000003b1df9fbb70f8082540c6063013807a094c9470c45803413407c0ff00000003ad659bd6c8f80829414a04b013807b094494d0c0580b41b403c0ff000003d63d7b9218f80829412a04b013807b09449490c2580b41b403c0ff00000347a9fb9a58f80825412a04b013807b09449410c6580b41b403c0ff000003d5a7d9c1f0f8082940c604b013807a094c94d0c0580b413407c0ff000003d12c161e10f8082540c604b013807a094c9450c4580b413407c0ff00000002fb4edc43e0f80829409604b013807a094c9490c0581b413407c0ff000002fb4ed61d50f80825409604b013807a094c9410c4581b413407c0ff000001010104000002af012f8550f8082540c6027013807a09489470c45803417407c0ff00000002af06f415c0f808294096027013807a094894b0c05813417407c0ff211cc28d305be0c4f808254096027013807a09489430c45813417407c0ff00000101000000010101011305c21d4e2b892cf80829414a06300f807b094494e0c0d80741b403c0ff530144e2a1db89b4f80829412a06300f807b094494a0c2d80741b403c0ff031a8d4214de33812cf8082940c606300f807a094c94e0c0d807413407c0ff1e001111034a89c5e3215381b4f8082940c604b00f807a094c94c0c0d80f413407c0ff1e00020200000101014a19428d305be1b4f8082940c602700f807a094894e0c0d807417407c0ff252c9b590460ba3cf8082540c602700f807a09489460c4d807417407c0ff0025b492d18c603a3cf80829409602700f807a094894a0c0d817417407c0ff24db62d18c103a8cf80825409602700f807a09489420c4d817417407c0ff000001010000000101015a52b60c9c103bc4f8082940c601f00f807a094894c0c1d80f417407c0ff0300020200000101000000010100000000,
    0x303030303010303030301060606010505010201000303030303030303031d2b2b050500030303030303031d2b00030303030300030300000303030303040606061010100202000303030304000003bb6c7cb1e8f8082c412a04f01980ab0944b09a26920b20c203c0ff0a3dae4d4181310cf80825412a04f01980ab0944b01a26920b21c203c0ff1d59c36238ad104a3cf80825409e04f01980aa094cb01a24921b21c207c0ff0003030304000003bb6cd96370f80825409e03301980aa0948b03a259213218207c0ff00030300000404060604101002020004040e0400000262999bec68f80825409e03301580aa0948b03a251217218207c0ff000404000004040e02020004040000020200000003030303010303030111110105010003030303030303202b00030303030300030300000303030320000003ae0830d438f8082c412a04f015805b0944b09226520d20d203c0ff000003ae0830d438f80825412a04f015805b0944b01226520d21d203c0ff20243985b0e5294a8cf80825409e04f015805a094cb01224521d21d207c0ff0003030320000003c767df4af8f80825409e033015805a0948b032255215219207c0ff0003030000041c1c20228cc5e3193d00c4f80825409e02b015805a0948b03224521d219207c0ff00041c0000041c00000003030301030301110100030303030300030300000303032000000262a5a663c8f80825409e02b00b805a0948b02224d21921b207c0ff00030300001c1c000000030301030100030300000303000000030100000000,
    0x4040606030404060604040e020202040606030304060603040e0e040502060603030e0e030505050e030305030501010101040606060304060606040e0e020202060606030e0e0e0505020e0e0305050501010101060606060e0e0e0202020e0e0e050502010101010e0e0e02020201010101010101010100000000000404060604040e02020204060603040e0e040e020e0e030e0e050e03050104060606040e0e0202020e0e0e0e0e020e0e05010e0e0e0202020e0e020102020201010000000004040e020202040e0e040e020e0e0e0e040e0e0202020e0e020e0202020202000000020202040e020e0202020202000002020200000000000004060603040f0f040f02060603030f0f030f0f050f03030f030501010101060606030f0f0f0f0f020f0f030f0f05010101010f0f0f0f0f02010101010101010101000000000439390439024646034a853e09b15c2064f80828c0d2055015805a098c82d0a14a15205a09a0ff5284c61230db9864f80824c0d2055015805a098c8250a54a15205a09a0ff6746036701393939393902464667013939020101000000043902464667463939024602000002460200000000000f0f030f0f0f0f03030f030f010101010f0f030f0f0f0101010101010101010000003939394603670139393901010000394639000000000f030f010101010101010101000039010100000001010100000000000000040606060439110202020606060310248dc29e13b0507cf80828c12606902a803b098682a0a28a0b203a0ca0ff1110110210460310110501010101060606061039110202021046111011020101010110391102020201010101010101010100000000043939020202104646102c855e318a3c105cf80824c0d2055015803a098c8250a50a17205a09a0ff0210461001103939020202104602010202020101000000020202104602100202020202000002020200000000003939113911024646032d04de3211bc085cf80828c0d205500b803a098c82c0a18a13207a09a0ff11110101010139391139110201010101010101010100000039390246466701393902010100000246020000000039111101010101010101010100003901010000000101010000000000001039110202021046111011020101010110391102020201010101010101010100000002020210460201020202010100000202020000000039110201010101010101010100000201010000000101010000000000020202010101010101010101000002010100000001010100000000010101000000,
    0x30606050501,
    0x3030605010103041d02010404020204020202020203032b010103000003bb6b72fd98f8082cc16604f015805b0984b0d226520d205a0f80ff000003c0df504c20f8082cc09e04f015805a098cb09224521d20da0f80ff01044be09c1205d32954f8082cc09e02b015805a0988b0b224521d209a0f80ff02040202030301010344e1238985d32954f8082cc09e02b00b805a0988b0a224d21920ba0f80ff0112131203010103011201010101,
    0x30606050500,
    0x30306050100030306050003031d00030300030000030406020003041d000304000300000404020004040004000004020004000002000000030306010003032b00030300030000030659a42be315084b2cf8082c409e04f015805a09ccb09224521d20da07c0ff0003000003bb6b6ccf90f8082c409e033015805a09c8b0b2255215209a07c0ff00030000044a4289b95b605104f8082c409e02b015805a09c8b0b224521d209a07c0ff0004000004000000030301000303000300000341ba9248db605104f8082c409e02b00b805a09c8b0a224d21920ba07c0ff000300005a000000030100030000030000000100000000,
    0x0,
    0x2040605030102042a050102042a0102040102010102061e030102290b41a4be5d0274f8082ac156057017807b0a84a8d281683680780f80ff3092ba1dc6548274f8082ac0ae057017807a0a8ca89283682680f80f80ff0102329a50d93e4c04f4f8082ac0ae02f017807a0a88a8b282682e80f80f80ff01020101021e0301022b21d950ce4384f4f8082ac0ae02f00f807a0a88a8a282e82e80f80f80ff0102010102030102010102010101,
    0x20406050300020406050002042a00020400020000020606030002065a12c631b8d484f4f8082a40ae057017807a0acca89283682680f807c0ff00025e1a3a9350cc0274f8082a40ae02f017807a0ac8a8b282682e80f807c0ff00020000020603000225a931ce50c384f4f8082a40ae02f00f807a0ac8a8a282e82e80f807c0ff0002000002030002000002000000,
    0x104040404040404040404061c05051c05050202020104040404061ab0c9243e5d01ecf80829c14e06302d807b0b0684e0c0e80741940f80ff0b1ad923c6548244f80829c0c606302d807a0b0e84e0c0e80741140f80ff0546000003c0d46d41a0f80829c0c605b02d807a0b0e84c0c1e80f41140f80ff05020202012c89c13b25e052bcf80829c14e06300f807b0b0484e0c0e80741b40f80ff2b548a5994603a54f80829c0c606300f807a0b0c84e0c0e80741340f80ff13462b521d8c94603b9cf80829c0c605b00f807a0b0c84c0c1e80f41340f80ff13020202012b5259948c603c14f80829c0c601f00f807a0b0884c0c1e80f41740f80ff1302020201020201,
    0x4,
    0x10404040400040404040006060500060500020000010404040004040400061c001c0000010404000404001c000001040004000001000000010404040006060d9b2923c65482a4f8082940c606302d807a0b4e84e0c0e807411407c0ff00060da563ab1c904514f8082940c605b02d807a0b4e84c0c1e80f411407c0ff0002000001040400061a1450abde348104f8082940c605b013807a0b4c84d0c1680b413407c0ff004600000104004600000100000001061a8d4214de33811cf8082940c606300f807a0b4c84e0c0e807413407c0ff00065a5628b1c943846cf8082940c605b00f807a0b4c84c0c1e80f413407c0ff00020000012d358249940e3a94f8082940c602700f807a0b4884e0c0e807417407c0ff0046000001000000012d25b0e484193bfcf8082940c601f00f807a0b4884c0c1e80f417407c0ff00020000010000000100000000,
    0x10404050200010404050001040400010400010000010406020001040c5e22b831d494f4f8082940b605b013807a0b4ca492c3681b413407c0ff0001040001000001060200014828d5e231c39274f8082940b602700f807a0b48a4a2c2e817417407c0ff0001000001020001000001000000,
    0x4,
    0x4,
    0x0,
    0x101010101010101010101060606060404040404000101010101030606060505050404000303060603050505050003030503050003030000010101010106060602040404040400030606020e0e0e040400030e0e05050003050000060602020404020404000e0e020404000e0e00000402020402000402000002020000000101010101010101010f0f0f04040001010101030f0f05050003030f030500030300000101010100000347b186ea08f80825412a063015805b0c448c34a64a04a19603c0ff000003d63d81b8b0f80825411a063015805b0c448c34a44a14a19603c0ff000003cc02dcd038f80823411a063015805b0c448c34a04a34a19603c0ff04040003000003dab9a2e8e8f80825411a053015805b0c448c14a54a14a19603c0ff00000347a9fb9a60f80823411a053015805b0c448c14a14a34a19603c0ff000003d020d69a98f8082540c6053015805a0c4c8c54a54a04a11607c0ff000003d5a0b84520f8082340c6053015805a0c4c8c54a14a24a11607c0ff0003000002fb50a0a758f8082340a6053015805a0c4c8c14a34a24a11607c0ff00005a5a02040400128cd21c305be10cf8082540a602b015805a0c488c34a64a0ca11607c0ff483b209c562d9084f8082340a602b015805a0c488c34a24a2ca11607c0ff00000402000000010101010101010f0f00010101030f000303000001010100000262a5a735c8f8082540c602b00b805a0c488c64a4ca08a13607c0ff192c48a3de35010cf8082340c602b00b805a0c488c64a0ca28a13607c0ff0003000002629fe16a58f8082340a602b00b805a0c488c24a2ca28a13607c0ff00005a5a00000001010101010001010000010100000001010000000001010101010101010110101004040001010101000003cbfd6e5428f80825412a063029803b0c468c24a68a02a19603c0ff000003d6450d1cf0f80825411a063029803b0c468c24a48a12a19603c0ff00000347b18d1180f80823411a063029803b0c468c24a08a32a19603c0ff050500034d4d050500030500000101010110100204040000000347a4307a58f80825412a053015803b0c448c14a70a06a19603c0ff000003d6450d1cf0f80825411a053015803b0c448c14a50a16a19603c0ff02000003d54f4590b0f8082540c6053015803a0c4c8c54a50a06a11607c0ff000003cb608d4f88f8082340c6053015803a0c4c8c54a10a26a11607c0ff00503b2894c6259884f8082540a6053015803a0c4c8c14a70a06a11607c0ff1a0d4294b05be10cf8082340a6053015803a0c4c8c14a30a26a11607c0ff0000100202040200000002aeef535ed8f8082540a602b015803a0c488c34a60a0ea11607c0ff020000020200000001010101010101000003ccb9b3f3d8f8082540c606300b803a0c4c8c64a48a02a13607c0ff000003c7f96a3f50f8082340c606300b803a0c4c8c64a08a22a13607c0ff00010101000003ccb9b3f3d8f8082540c605300b803a0c4c8c44a58a02a13607c0ff000003c716673be0f8082340c605300b803a0c4c8c44a18a22a13607c0ff00034d0000010101000003cb8b033568f8082540c602b00b803a0c488c64a48a0aa13607c0ff000003c7f96a3f50f8082340c602b00b803a0c488c64a08a2aa13607c0ff00000003ccb9ba88a8f8082540a602b00b803a0c488c24a68a0aa13607c0ff000003c7f96a3d20f8082340a602b00b803a0c488c24a28a2aa13607c0ff00005a020000000101010101000101000001010000000101000000000101010101010110100001010111a448abde35010cf8082540c6053007803a0c4c8c44a50a06a13607c0ff00000262a5a73640f8082340c6053007803a0c4c8c44a10a26a13607c0ff004d4d0000010101100200000002629a16b3d0f8082540a602b007803a0c488c24a60a0ea13607c0ff020000020200000001010101010001010000010100000001010000000001010101010001010000010100000001010000000001010000000000,
    0x206061c040103061c0501031c050103050103010102061d040106000003a95628ddb8f80826c13606702b80bb0c86882c86883280780f80ff000003c08868fba0f80826c0ce06702b80ba0c8e886c84882280f80f80ff01000003a95628ddb8f80826c13605702b80bb0c86880c87883280780f80ff1322b9d8d64c030cf80826c0ce05702b80ba0c8e884c85882280f80f80ff011235ba9d0ce043dcf80826c0ae05702b80ba0c8e880c87882280f80f80ff0101021d0401000003a95628ddb8f80826c13605701780bb0c84881c87083680780f80ff1b2a4958d643830cf80826c0ce05701780ba0c8c885c85082680f80f80ff0132a1d158ce43835cf80826c0ae05701780ba0c8c881c87082680f80f80ff01010204011ab5d2148c603bdcf80826c0ae02f01780ba0c88883c86082e80f80f80ff01010201010102062b2b01032b2b01032b0103010102393901000003a95628ddb8f80826c136057017807b0c84881487483680780f80ff32a1d158ce43832cf80826c0ce057017807a0c8c885485482680f80f80ff01232959c0d64b8514f80826c0ae057017807a0c8c881487482680f80f80ff01010239012b21d950ce438514f80826c0ae02f017807a0c88883486482e80f80f80ff010102010101022b2b01032b0103010102390122b0d1c95e4384fcf80826c0ae02f00f807a0c88882486c82e80f80f80ff010102010101022b01030101020101010201010101,
    0x2020604040102020b3ce402a1dd12fcf80826c136067033807b0c869834c65832c0780f80ff0401020230da9a154e4382fcf80826c0ce06700f807a0c8c9864c4d826c0f80f80ff01020201020101,
    0x206060604000306060500030605000305000300000206060400060611de42ba30d484fcf8082640ce06702b80ba0cce886c84882280f807c0ff0006159a32be48c50514f8082640ce05702b80ba0cce884c85882280f807c0ff00215b39ad648843dcf8082640ae05702b80ba0cce880c87882280f807c0ff000002060400061d92b24e40bd0514f8082640ce05701780ba0ccc885c85082680f807c0ff005992d23648c3835cf8082640ae05701780ba0ccc881c87082680f807c0ff000002040029db5124e4083bdcf8082640ae02f01780ba0cc8883c86082e80f807c0ff0000020000000206062b0003062b00032b0003000002063900065992ba3648c5032cf8082640ce057017807a0ccc885485482680f807c0ff002591c2b638d4830cf8082640ae057017807a0ccc881487482680f807c0ff00000239002d99523638cc030cf8082640ae02f017807a0cc8883486482e80f807c0ff00000200000002062b00032b00030000023900000003d9154cfe70f8082640ae02f00f807a0cc8882486c82e80f807c0ff000002000000022b00030000020000000200000000,
    0x20206040400020206040002025e31a92438d482fcf8082640ce06700f807a0ccc9864c4d826c0f807c0ff00020200020000,
    0x6,
    0x60610030302061004030210040402040402040201061003030610050310050405040401100303100503050505010303050305010303010106100503021005040205040204020110050310050505050501050305050501030501011005050205050205020105050505050105050101050502050201050501010502010100061d0303061d04031d0404040404062b03034a095c629b3d019cf80823c11e06902a80cb0e06822c20e23821a20ca0ff000003bfda9b2d90f80823c0e206902a80ca0e0e826c22e228212208a0ff03000003bfda9b2d90f80823c0d206902a80ca0e0e826c20e238212208a0ff04042b0303000003c02c0d7f20f80823c0d205502a80ca0e0e824c21e230216208a0ff030503030303061d1d031d1d041d04042b2b0303a0d194b2dc6164f80823c0d205502680ca0e0e824c216234216208a0ff05052b0305031d1d051d05052b0505051d05050505001d03031d04030404042b0303000003c0322ec120f80823c0d205501980ca0e0c825c21e230214209a0ff0304030303031d1d031d04042b030e031d0e0e0e0e000303040304030303031d0304030e00030303030000061004030210040402040402040206101003101004100404101003100505100305030210100402100402040210100510050510050505021005020502100505050205020502001d04031d04040404042c2c030ca85194325be164f80823c0d205501980aa0e0c825c21a232214209a0ff04042c030e031d1d041d04042b04994520bde044f80823c0aa04d01980aa0e0c821c22a22a21c209a0ff0e0e0e1d0e0e0e0e0004030404042c0304031d04040e0e00030403040000100404020404020402101004100404100e0e0e021004020402100e0e0e020e020e020004040404042c04040e1d04040e0e0004040404000004040204021004040e0204020e020004040404000004020402000000061103030611110311110411040401110303111103110505010303110305010303010111110311110511050501110311050501030501011105110505010505010105050101001f03031f1f031f04042b030315284a0c31dbe164f80823c0d2055019805a0e0c825421e230215209a0ff030f030303032b2b032b04a0c5193de044f80823c0d204d019805a0e0c825420e238215209a0ff0f0f2b030f032b0f0f0f0f0003031f0304030303032b030f030f000303030300001f1f031f1f041f04042c2c03230c284d193de044f80823c0d2055015805a0e0c8254216234215209a0ff1c1c2c031c031acb92430d865214f80823c11e04d015805b0e04821420623c21d20da0ff1d392430ac865834f80823c0e204d015805a0e0c825422622c215209a0ff671b8c935a2d0641bcf80823c0d204d015805a0e0c825420623c215209a0ff676724148b59ad0639bcf80823c0aa04d015805a0e0c821422622c21d209a0ff6767671b24102bd8d4e29cf80823c09a04d015805a0e0c821420623c21d209a0ff67676767001f031f04042c031c032d140359a48e39bcf80823c09a033015805a0e08823421623421920ba0ff67676767000304036700001f041f04042c1c1c1c1b2d10a3d84c629cf80823c09a02b015805a0e08823420623c21920ba0ff676767670004041c67000004041c67000000110303111103110f0f01030311030f01030301011103110f0f01030f01010f0f01010003031f030f030303032b030f030f000303030300001f031f1c1c2c031c03232d091cd843e29cf80823c09a02b00b805a0e08822420e23821b20ba0ff6767676700031c036700001c1c1c67000000030311030f0103030101030f010100030303030000031c036700000003030101000000,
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
    0x30302020203030202010101010101030302020359be54c209328004f008444112045011403902c41a10e43812c05a01e0ff0201010100000000000000000000,
    0x505060404050506040505060303030506040405060405060306040406040602020202,
    0x50504040405050404030303030303050404040504040303030202020202020202020205050404030303030303050404030303020202020101010101010101010101010101010504040405040403030302020202020202020202050404030303020202020101010101000000000000000000000000000000000000000000050504040303030303030504040303030202020201010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050504040505040303030202020202020202020201010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x505070303,
    0x50503030305050303010101010100,
    0x5050503030505050305050505050005050603050506050500050606050600020200000505050305050505050005050705050005060000050505050500050500000101000000,
    0x505060303,
    0x40607050304070703040703040303,
    0x404050303,
    0x6,
    0x60606020206060502060505010101060602020605020101010602020101010101010106060402060a4b859562c31804f0086040d2055019403a0e0c825421a212205201a0ff04030301061d022b05011d0201010604040303031d04031d000000000006060202061002100501060202100201020201010604022c04031d02620200000000000602021002100202020200000000000000000000000606110206110501010106110201010101010101061f040303012b6201010000000000061f022c620120cb1dad61438004f00860409a02b00b403a0e08822420a21a20b203a0ff020101000000000000000000000006111101010101010101000000000000000000000000000000000000,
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
    0x5050404040505040403030300000005050404055abd23609c90400cf00850414201700740a909509448a11a07206603c0ff0400000002020200000000000000,
    0x1010303030101030301010301010101060303010303010301020202020202020202020101030301010301010101020201020102020202010102010101010201020101010101010503030103030103010404030403030202020201050301030102020202010201020104040304030304040402040404020200000000000001030303010303010301060303030303020202020103030103010202020201020102010503030303030403030205030302020000000000000303030303030303030203030302020000000000000000000000000001060303010303010301020202020202020202020102020102010202020201020102010404030403030202020202020202020000000000000603030303030202020202020202020000000000000000000000000002020202020202020202020202020200000000000000000000000000000000000000000001010303010103010101010303010301020202020101030101010102010201010101010103030103010403030201030102010000000000000103030103010303030201030102010000000000000000000000000001030301030102020202010201020100000000000000000000000000000000000000000001010301010101030102010101010100000000000000000000000000000000000000000000000000000000000001010303010103010101010202010201020202020101020101010102010201010101010105030103010202020201020102010000000000000103030103010202020201020102010000000000000000000000000001020201020102020202010201020100000000000000000000000000000000000000000001010301010101020102010101010100000000000000000000000000000000000000000000000000000000000001010201010101020102010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x6060501010606050104040400000006060101065b6151ba8a44800cf00860409a03300b40aa0a88a22a21a21220aa03a0ff010000000601010000000000000006060101065be1c93202c5080cf00860409a03300740aa0a88a22a21221620aa03a0ff0100000006010100000000000000060101000000000000000000000000,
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
    0x1010603000107060005050002000001010600011ad134a0bd86400cf00849412604b013430921851490c21809412c0780ff0005000001010001000001000000,
    0x303040202030304020303070101010304020203070201010107020201010101010101030404020307070307010707020707010702010105050505050505050505050505050003040202030402030701040202070201020201010404020707070702070205050505000402020402070202020204020e02000202020200000303040203030701010103070201010101010101030707030701070701010505050500030402030701070201010c2149b0655ab80cf0084c418602b00b4309218930a2249209202a0780ff0a3192c4de3d000cf0084a418602b00b4309218930a2209229202a0780ff11b20acc5e3d000cf00845418602b00b430921893022249209212a0780ff1c1248a8655b380cf00843418602b00b430921893022209229212a0780ff0004025a02000003030701010101010101030f010100035a0101000001010101000000,
    0x1,
    0x2020401010202040102020402020202040101020401020302040101030103010101010204040102040402030204040103030303010301040404030303030303030303030303020404010204040207020404010707030701030104040405050305050303050503030304040405050505050505050505050500000000000002020401020204020202020401020302030103010204040203020303030303030303030204040206020606030305050303030505050505000202040202020203020302030203030206020303050202020202020202020401020204020202020401020702070103010204040206020606030305050303030204040206020606060605050505050000000000000202040202020206020302060203030206020605000202020202020202020402020202060206020602060500000000000002020202020002000000000000000002040101020401020302040101030103010101010404010303030301030103030303030404010505030501030105050303030505050505000204010203020301030103030303030505030303050203020303030202040102070207010301050503030305050505050002060203030502020602060500020004010103010301010101030103010305010301030503010301030303050103010305030501010101010101010102040101020401020702040101070103010101010404010505030501030105050303030404010505050501050105050505050000000000000204010207020701030105050303030505050505000206020303050202040102070207010701050505050500000000000002060206050002000000000000000004010105010301010101050103010305010501050005010301030503050105010500050001010101010101010104010105010501010101050105010500000000000005010501050005000000000000000001010101010001000100000000000000000000020204010202040202020204010204020401030102040402040204040303040403030302040402040204040707040405050500000000000002020402020202040203020402030302040206050002020202020202020204020202020402070204020605000000000000020202020200020000000000000000020401020402040103010404030303040405050500020402030305020204020e0500020004010301030503050102040102040204010701040405050500000000000002040229530a4be5c18014f00845413204701543092485281686089489488388ff05000200000000000000000401050105000500010000000000000000000002020402020202040204020402040400000000000002020202020002000000000000000002040204040002000400000000000000000000000000000000000000000002040101020401020402040101040103010101010404010404030401030104040303030404010404070401070104040505050000000000000204010204020401030104040303030404060605000204020303060202040102040204010701040406060500000000000002040206060002000000000000000004010104010301010101040103010304010501050004010301030503040130ca9253e5c18014f0084641160550134309248528168508b088688588ff010500060001010101010101010104010104010701010101040105010500000000000004010f01050006000000000000000001010101010001000100000000000000000000020401020402040104010404040404000000000000020402040400020000000000000000040104010400040001000000000000000000000000000000000000000000040101040104010101010401040104000000000000040104010400040000000000000000010101010100010001000000000000000000000000000000000000000000000000000000000000000000,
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
    apply kill_tree M 163 _ 0 _ allKills h.2 _ (bad_perm G bad e)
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

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro P hm hno hα hdeg _ ex _ _ _
  obtain ⟨v,hv⟩ := ex
  obtain ⟨G,Q,bad,hle,hq⟩ := Four.outside P hm hno hα hdeg v hv
  exact Four.classified Q G hq bad hle

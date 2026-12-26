import FormalConjectures.ErdosProblems.«766»
import Mathlib

/-!
# Leafless templates and a signed sieve for the minimum extremal number
Erdős problem 766, the fixed-pattern version at https://www.erdosproblems.com/766
Proof by @asieke with GPT-6.3 Astra.

Write F for the minimum of ex(n,H) over k-vertex graphs with l edges.
For k < l ≤ k²/4 the integer calculation V below gives, uniformly,

    V ≤ F ≤ V + kn.

Moreover V/F tends to one for fixed k,l. In particular we obtain the
requested Theta estimate. No conjectured power law for a Zarankiewicz
number is assumed. This gives a computable scale and a reduction to a
smaller family of patterns. Simple growth exponents remain open.

Use N = binom(n,2), a = floor(k/2), b = k−a. Make one list of subsets
A of the pairs of [k]. Keep A if

* every label occurs either zero times or at least twice,
* e = |A| ≤ l, and
* e − v ≥ l − k, where v is the number of labels used.

In particular this is an excess budget, with no equality constraint.
For each j from 0 through N−1 put d = floor(j/(2n)). Discard j unless

    n binom(d,a) ≤ b binom(n,a).

For each remaining j and each A on the list, start a fresh integer table
indexed by sets P of at most j+1 pairs of [n]. Missing keys read as zero.
Initialize and update by the following rules

    T(P) = binom(N−|P|, j+1−|P|),
    T(P) ← T(P) − T(P ∪ f(A))    simultaneously for all keys,

with one update for each injective substitution f of labels in [k] by
labels in [n]. Count j if the final empty entry is nonzero for every A.
The number counted is V. The formula itself uses finite arithmetic.

Why the reduction works. Delete pendant edges from a test pattern
until it is leafless. This preserves the excess inequality, and any
host avoiding the smaller pattern avoids the larger. Conversely we
can attach the required number of leaves to a used label of any retained
template. In a host, peel away vertices of positive degree less than k.
This costs at most kn edges in total. Any occurrence of the template in
the remainder extends, by changing the images of isolated labels one
at a time. The loss does not accumulate across different templates.
See reduce, expand, peel, sufficient and necessary.

The quantitative lower estimate floor_lower uses a random set of 2nr
pairs, counting injections and deleting one pair per occurrence.
It yields F ≥ nr whenever n ≥ 8 max(l,r), r ≥ 1 and
8^l r^(l−1) ≤ n^(l+1−k). This proves the vanishing relative error.

For the cutoff we need a common-neighbor bound only for one choice of
the original pattern, namely l pairs of an a by b rectangle. Double
counting and a degree truncation give the cutoff above. The signed
updates count completions avoiding the processed list. Each table has
at most (j+2)(N+1)^(j+1) keys and at most n^k updates. By width_bound,
d < k or d^a ≤ C(k)n^(a−1) at retained levels, so the logarithm of the
number of keys is O_k(n^(2−1/a) log n), subquadratic. The computation
is still very expensive.

The common-neighbor count is the Kővári–Sós–Turán argument. The desk
notes by @max-x-x discuss the balanced boundary and individual cases.
Our companion proof in PR 263900 treated the other forcing question.
Here there is no splitting of high-degree vertices, which might merge
distinct vertices of a forbidden pattern when transporting an occurrence.
-/

open Finset
namespace Cores766

abbrev Edge (n : ℕ) := Sym2 (Fin n)
abbrev Bag (n : ℕ) := Finset (Edge n)
variable {k n l : ℕ} {A B : Bag k} {G : Bag n}

def allPairs (k : ℕ) := (univ : Bag k).filter fun p => ¬p.IsDiag

def supp (A : Bag k) := A.biUnion Sym2.toFinset

lemma uses {v : Fin k} : v ∈ supp A ↔ ∃ e ∈ A, v ∈ e := by simp [supp]

lemma uses_iff {v : Fin k} : v ∈ supp A ↔ ∃ u, s(v,u) ∈ A := by
  rw [uses]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact ⟨_,he⟩
  · rintro ⟨u,hu⟩
    exact ⟨_,hu,by simp⟩

lemma allowed {x y : Fin k} : s(x,y) ∈ allPairs k ↔ x ≠ y := by
  simp [allPairs,Sym2.mk_isDiag_iff]

def stable (A : Bag k) := ∀ e ∈ A, ∀ v ∈ e.toFinset, v ∈ supp (A.erase e)

instance (A : Bag k) : Decidable (stable A) := by unfold stable; infer_instance

def family (k l : ℕ) := ((allPairs k).powerset).filter fun A =>
  A.card ≤ l ∧ l + (supp A).card ≤ A.card + k ∧ stable A

lemma reduce (ha : A ⊆ allPairs k) (he : A.card ≤ l)
    (hc : l + (supp A).card ≤ A.card + k) :
    ∃ B ∈ family k l, B ⊆ A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : stable A
    · exact ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,he,hc,h⟩,Subset.rfl⟩
    unfold stable at h
    push Not at h
    obtain ⟨e,hx,v,hv,hv'⟩ := h
    have hs : supp (A.erase e) ⊆ (supp A).erase v := by
      intro x h
      obtain ⟨p,hp,hu⟩ := uses.mp h
      exact mem_erase.mpr ⟨fun ex => hv' (ex ▸ h), uses.mpr ⟨p,(mem_erase.mp hp).2,hu⟩⟩
    have hv₀ : v ∈ supp A := uses.mpr ⟨_,hx,Sym2.mem_toFinset.mp hv⟩
    have ht := (card_le_card hs).trans_lt (card_erase_lt_of_mem hv₀)
    have hcard := card_erase_of_mem hx
    obtain ⟨B,hB,hsub⟩ := ih _ (erase_ssubset hx) ((erase_subset ..).trans ha)
      (by omega) (by omega)
    exact ⟨B,hB,hsub.trans (erase_subset ..)⟩

def copied (A : Bag k) (G : Bag n) :=
  ∃ f : Fin k ↪ Fin n, ∀ e ∈ A, e.map f ∈ G

lemma copy_more (h : A ⊆ B) (hc : copied B G) : copied A G := by
  obtain ⟨f,hf⟩ := hc
  exact ⟨f,fun e he => hf _ (h he)⟩

lemma copy_host {F : Bag n} (h : F ⊆ G) (hc : copied A F) : copied A G := by
  obtain ⟨f,hf⟩ := hc
  exact ⟨f,fun e he => h (hf _ he)⟩

def row (G : Bag n) (x : Fin n) := univ.filter fun y => s(x,y) ∈ G

lemma in_row {x y : Fin n} : y ∈ row G x ↔ s(x,y) ∈ G := by simp [row]

def thick (k : ℕ) (G : Bag n) := ∀ v ∈ supp G, k ≤ (row G v).card

end Cores766

open Finset
namespace Cores766
variable {n k l : ℕ} {G : Bag n} {A : Bag k}

lemma peel_aux (k : ℕ) (G : Bag n) : ∃ E ⊆ G, thick k E ∧
    G.card ≤ E.card + (supp G).card * k := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases ht : thick k G
    · exact ⟨G,Subset.rfl,ht,Nat.le_add_right ..⟩
    unfold thick at ht
    push Not at ht
    obtain ⟨x,hx,hl⟩ := ht
    let F := G.filter fun p => x ∉ p
    have hf : F ⊆ G := filter_subset _ _
    have hs : F ⊂ G := by
      obtain ⟨e,he,hex⟩ := uses.mp hx
      exact ⟨hf,fun h => (mem_filter.mp (h he)).2 hex⟩
    obtain ⟨E,hE,hthick,hcount⟩ := ih _ hs
    have h₁ : supp F ⊆ (supp G).erase x := by
      intro v hv
      obtain ⟨p,hp,hv⟩ := uses.mp hv
      exact mem_erase.mpr ⟨fun e => (mem_filter.mp hp).2 (e ▸ hv),uses.mpr ⟨_,hf hp,hv⟩⟩
    have h₂ := (card_le_card h₁).trans_lt (card_erase_lt_of_mem hx)
    have h₃ : G ⊆ F ∪ (row G x).image (fun y => s(x,y)) := by
      intro e he
      by_cases h : x ∈ e
      · obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp h
        exact mem_union_right _ (mem_image_of_mem _ (in_row.mpr he))
      · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    have h₄ := ((card_le_card h₃).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left (card_image_le.trans hl.le) _)
    have h₅ := Nat.mul_le_mul_right k h₂
    rw [Nat.succ_mul] at h₅
    exact ⟨E,hE.trans hf,hthick,by omega⟩

lemma peel (k : ℕ) (G : Bag n) : ∃ E ⊆ G, thick k E ∧ G.card ≤ E.card + n*k := by
  obtain ⟨E,hE,ht,hc⟩ := peel_aux k G
  have h : (supp G).card ≤ n := by simpa using card_le_univ (supp G)
  exact ⟨E,hE,ht,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)⟩

lemma attach {x v : Fin k} (hx : x ∈ supp A) (hv : v ∉ supp A)
    (ht : thick k G) (h : copied A G) : copied (insert s(x,v) A) G := by
  obtain ⟨f,hf⟩ := h
  have hfx : f x ∈ supp G := by
    obtain ⟨u,hu⟩ := uses_iff.mp hx
    exact uses_iff.mpr ⟨f u,hf _ hu⟩
  have he : ((univ.erase v).image f).card < (row G (f x)).card := by
    apply lt_of_lt_of_le _ (ht _ hfx)
    exact card_image_le.trans_lt ((card_erase_lt_of_mem (mem_univ v)).trans_eq (by simp))
  obtain ⟨y,hy,hnot⟩ := exists_mem_notMem_of_card_lt_card he
  let g : Fin k → Fin n := fun i => if i = v then y else f i
  have hdiff (i : Fin k) (hi : i ≠ v) : f i ≠ y := by
    intro h
    exact hnot (mem_image.mpr ⟨_,mem_erase.mpr ⟨hi,mem_univ _⟩,h⟩)
  have hinj : Function.Injective g := by
    intro i j h
    by_cases hi : i = v <;> by_cases hj : j = v
    · exact hi.trans hj.symm
    · rw [show g i = y from if_pos hi,show g j = f j from if_neg hj] at h
      exact (hdiff j hj h.symm).elim
    · rw [show g i = f i from if_neg hi,show g j = y from if_pos hj] at h
      exact (hdiff i hi h).elim
    · exact f.injective (by simpa only [g,if_neg hi,if_neg hj] using h)
  have same (i : Fin k) (hi : i ∈ supp A) : g i = f i :=
    if_neg (fun e : i = v => hv (e ▸ hi))
  refine ⟨⟨g,hinj⟩,?_⟩
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · change s(g x,g v) ∈ G
    rw [same x hx,show g v = y from if_pos rfl]
    exact in_row.mp hy
  · obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective p
    change s(g a,g b) ∈ G
    rw [same a (uses.mpr ⟨_,hp,by simp⟩),same b (uses.mpr ⟨_,hp,by simp⟩)]
    exact hf _ hp

lemma expand {A : Bag k} (ha : A ⊆ allPairs k) (hl : k < l)
    (he : A.card ≤ l) (hc : l + (supp A).card ≤ A.card + k) :
    ∃ B ⊆ allPairs k, B.card = l ∧
      ∀ {m} {F : Bag m}, thick k F → copied A F → copied B F := by
  by_cases h : A.card = l
  · exact ⟨A,ha,h,fun _ h' => h'⟩
  obtain ⟨v,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show (supp A).card < (univ : Finset (Fin k)).card by simp; omega)
  obtain ⟨x,hx⟩ : (supp A).Nonempty := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨⟨i,j⟩,rfl⟩ := Sym2.mk_surjective e
    exact ⟨i,uses.mpr ⟨_,he,by simp⟩⟩
  let B := insert s(x,v) A
  have hB : B ⊆ allPairs k :=
    insert_subset (allowed.mpr (fun e => hv.2 (e ▸ hx))) ha
  have heB : B.card = A.card+1 :=
    card_insert_of_notMem (fun h' => hv.2 (uses.mpr ⟨_,h',by simp⟩))
  have hs : supp B ⊆ insert v (supp A) := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := uses.mp hz
    rcases mem_insert.mp hp with rfl|hp
    · rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact mem_insert_of_mem hx
      · exact mem_insert_self ..
    · exact mem_insert_of_mem (uses.mpr ⟨_,hp,hz⟩)
  have hh := (card_le_card hs).trans (card_insert_le ..)
  obtain ⟨C,hC,hsize,hstep⟩ := expand hB hl (by omega) (by omega)
  exact ⟨C,hC,hsize,fun ht hh => hstep ht (attach hx hv.2 ht hh)⟩
termination_by l - A.card
decreasing_by
  change l - B.card < l - A.card
  rw [heB]
  omega

end Cores766

open Finset SimpleGraph
namespace Cores766
variable {k l n j : ℕ} {A : Bag k} {G : Bag n}

open scoped Classical in
noncomputable def pairs (H : SimpleGraph (Fin k)) := H.edgeSet.toFinset

lemma in_pairs {x y : Fin k} {H : SimpleGraph (Fin k)} :
    s(x,y) ∈ pairs H ↔ H.Adj x y := by
  classical
  simp [pairs]

lemma legal (H : SimpleGraph (Fin k)) : pairs H ⊆ allPairs k := by
  intro p hp
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective p
  exact allowed.mpr (in_pairs.mp hp).ne

lemma returned (ha : A ⊆ allPairs k) : pairs (fromEdgeSet A) = A := by
  ext p
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective p
  simp only [Function.uncurry]
  rw [in_pairs,fromEdgeSet_adj]
  exact and_iff_left_of_imp fun h => allowed.mp (ha h)

lemma as_finset (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : pairs H = H.edgeFinset := by
  ext p
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective p
  simp only [Function.uncurry]
  rw [in_pairs, mem_edgeFinset, mem_edgeSet]

lemma as_card (H : SimpleGraph (Fin k)) : (pairs H).card = H.edgeSet.ncard := by
  classical
  rw [as_finset,← coe_edgeFinset,Set.ncard_coe_finset]

lemma size_all (k : ℕ) : (allPairs k).card = k.choose 2 := by
  have e : (allPairs k) = (⊤ : SimpleGraph (Fin k)).edgeFinset := by
    ext p
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective p
    simp [allowed]
  rw [e,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]

lemma match_copy (H : SimpleGraph (Fin k)) (F : SimpleGraph (Fin n)) :
    copied (pairs H) (pairs F) ↔ H ⊑ F := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨⟨⟨f,fun h => in_pairs.mp (hf _ (in_pairs.mpr h))⟩,f.injective⟩⟩
  · rintro ⟨f⟩
    refine ⟨⟨f,f.injective⟩,?_⟩
    intro p hp
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective p
    exact in_pairs.mpr (f.toHom.map_adj (in_pairs.mp hp))

def possible (n j : ℕ) (A : Bag k) := ∃ E ⊆ allPairs n, E.card = j ∧ ¬copied A E

lemma exact_order (H : SimpleGraph (Fin k)) :
    possible n (j+1) (pairs H) ↔ j < extremalNumber n H := by
  have he := @lt_extremalNumber_iff (Fin n) _ _ H j
  rw [Fintype.card_fin] at he
  rw [he]
  constructor
  · rintro ⟨E,he,hc,h⟩
    classical
    refine ⟨fromEdgeSet E,inferInstance,?_,?_⟩
    · intro h'
      exact h (by simpa only [returned he] using (match_copy H _).mpr h')
    · rw [← as_finset,returned he,hc]
      omega
  · rintro ⟨F,inst,hf,hh⟩
    rw [← as_finset] at hh
    obtain ⟨E,hE,hc⟩ := exists_subset_card_eq (show j+1 ≤ (pairs F).card from hh)
    exact ⟨E,hE.trans (legal F),hc,
      fun h => hf ((match_copy H F).mp (copy_host hE h))⟩

end Cores766

open Finset SimpleGraph
namespace Cores766
variable {k l n j : ℕ}

lemma large (hk : k < l) (hl : l ≤ k^2/4) : 2 ≤ k := by
  by_contra! h
  interval_cases k <;> norm_num at hl <;> omega

lemma fit (hk : k < l) (hl : l ≤ k^2/4) : l ≤ (allPairs k).card := by
  rw [size_all,Nat.choose_two_right]
  have hh := large hk hl
  have he : k^2 ≤ 2 * (k*(k-1)) := by
    have := Nat.mul_le_mul_left k (show k ≤ k-1 + (k-1) by omega)
    rw [Nat.mul_add] at this
    rw [pow_two]
    omega
  omega

noncomputable def goal (n k l : ℕ) := (Erdos766.minExtremalNumber n k l).toNat

lemma finite_min (n : ℕ) (hk : k < l) (hl : l ≤ k^2/4) :
    Erdos766.minExtremalNumber n k l ≠ ⊤ := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (fit hk hl)
  have he : (fromEdgeSet (A : Set (Edge k))).edgeSet.ncard = l := by
    rw [← as_card,returned ha,hc]
  exact ne_of_lt (lt_of_le_of_lt (Erdos766.minExtremalNumber_le n _ he) (ENat.natCast_lt_top _))

lemma levels (hk : k < l) (hl : l ≤ k^2/4) :
    j < goal n k l ↔ ∀ A ⊆ allPairs k, A.card = l → possible n (j+1) A := by
  change j+1 ≤ (Erdos766.minExtremalNumber n k l).toNat ↔ _
  rw [← ENat.natCast_le_natCast,ENat.natCast_toNat (finite_min n hk hl)]
  constructor
  · intro h A ha he
    have hE : (fromEdgeSet (A : Set (Edge k))).edgeSet.ncard = l := by
      rw [← as_card,returned ha,he]
    have hs := ENat.natCast_le_natCast.mp (h.trans (Erdos766.minExtremalNumber_le n _ hE))
    exact (returned ha) ▸ (exact_order _).mpr hs
  · intro h
    apply le_iInf₂
    intro H he
    exact ENat.natCast_le_natCast.mpr ((exact_order H).mp (h _ (legal H) ((as_card H).trans he)))

def holds (n k l j : ℕ) := ∀ A ∈ family k l, possible n (j+1) A

lemma sufficient (hk : k < l) (hl : l ≤ k^2/4) (h : holds n k l j) :
    j < goal n k l := by
  rw [levels hk hl]
  intro A ha he
  obtain ⟨B,hB,hsub⟩ := reduce ha he.le (by rw [he]; gcongr; simpa using card_le_univ (supp A))
  obtain ⟨G,hG,hsize,hfree⟩ := h B hB
  exact ⟨G,hG,hsize,fun h => hfree (copy_more hsub h)⟩

lemma necessary (hk : k < l) (hl : l ≤ k^2/4) (h : j+n*k < goal n k l) :
    holds n k l j := by
  intro A hA
  obtain ⟨ha,he,hc,_⟩ := mem_filter.mp hA
  obtain ⟨B,hB,hsize,hlift⟩ := expand (mem_powerset.mp ha) hk he hc
  obtain ⟨G,hG,hc,hfree⟩ := (levels hk hl).mp h B hB hsize
  obtain ⟨F,hF,ht,hnum⟩ := peel k G
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq (show j+1 ≤ F.card by omega)
  exact ⟨E,hE.trans (hF.trans hG),he,fun h => hfree
    (copy_host hF (hlift ht (copy_host hE h)))⟩

end Cores766

open Finset
namespace Cores766
variable {n k l j : ℕ} {A : Bag k} {P : Bag n}

def place (A : Bag k) (f : Fin k ↪ Fin n) := A.image (Sym2.map f)

lemma placed (ha : A ⊆ allPairs k) (f : Fin k ↪ Fin n) : place A f ⊆ allPairs n := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
  exact allowed.mpr (f.injective.ne (allowed.mp (ha he)))

lemma placed_size (A : Bag k) (f : Fin k ↪ Fin n) : (place A f).card = A.card :=
  card_image_of_injective _ (Sym2.map.injective f.injective)

lemma placed_iff {G : Bag n} : copied A G ↔ ∃ f : Fin k ↪ Fin n, place A f ⊆ G := by
  simp only [copied,place,image_subset_iff]

def extend (j : ℕ) (P : Bag n) :=
  ((allPairs n).powersetCard j).filter fun G => P ⊆ G

lemma num_extend (hp : P ⊆ allPairs n) (he : P.card ≤ j) :
    (extend j P).card = ((allPairs n).card - P.card).choose (j-P.card) := by
  rw [← card_sdiff_of_subset hp,← card_powersetCard]
  apply card_bij' (fun G _ => G \ P) (fun T _ => T ∪ P)
  · intro G h
    obtain ⟨hg,hP⟩ := mem_filter.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hg
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs Subset.rfl,
      by rw [card_sdiff_of_subset hP,hc]⟩
  · intro T h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    have hd : Disjoint T P := disjoint_left.mpr (fun _ ht hx => (mem_sdiff.mp (hs ht)).2 hx)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hs.trans sdiff_subset) hp,
      by rw [card_union_of_disjoint hd,hc,Nat.sub_add_cancel he]⟩,subset_union_right⟩
  · intro G h
    exact sdiff_union_of_subset (mem_filter.mp h).2
  · intro T h
    have ht := (mem_powersetCard.mp h).1
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun hx => ⟨Or.inl hx,(mem_sdiff.mp (ht hx)).2⟩⟩

lemma missing (ha : A ⊆ allPairs k) (he : A.card = l) (hj : j ≤ (allPairs n).card)
    (h : n^k * j.choose l < (allPairs n).card.choose l) : possible n j A := by
  classical
  by_contra hn
  let N := (allPairs n).card
  have any (G : Bag n) (hg : G ∈ (allPairs n).powersetCard j) : copied A G := by
    by_contra h
    exact hn ⟨_,(mem_powersetCard.mp hg).1,(mem_powersetCard.mp hg).2,h⟩
  have hlj : l ≤ j := by
    obtain ⟨E,hs,hc⟩ := exists_subset_card_eq hj
    obtain ⟨f,hf⟩ := placed_iff.mp (any E (mem_powersetCard.mpr ⟨hs,hc⟩))
    have := card_le_card hf
    rwa [placed_size,he,hc] at this
  have hs : (allPairs n).powersetCard j ⊆
      univ.biUnion fun f : Fin k ↪ Fin n => extend j (place A f) := by
    intro G hg
    obtain ⟨f,hf⟩ := placed_iff.mp (any G hg)
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨hg,hf⟩⟩
  have hb : N.choose j ≤ n^k * (N-l).choose (j-l) := by
    rw [show N.choose j = ((allPairs n).powersetCard j).card from (card_powersetCard ..).symm]
    apply ((card_le_card hs).trans card_biUnion_le).trans
    calc
      _ = ∑ _f : Fin k ↪ Fin n, (N-l).choose (j-l) := by
        apply sum_congr rfl
        intro f _
        rw [num_extend (placed ha f) (by rwa [placed_size,he]),placed_size,he]
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow ..)
  have hx := Nat.mul_le_mul_right (j.choose l) hb
  rw [Nat.choose_mul hlj,mul_right_comm (n^k)] at hx
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.choose_pos (Nat.sub_le_sub_right hj l))).not_ge hx

end Cores766

open Finset
namespace Cores766
variable {k l n j w : ℕ} {A : Bag k}

noncomputable def marked (A : Bag k) (E : Bag n) := univ.filter fun f : Fin k ↪ Fin n => place A f ⊆ E

lemma average (ha : A ⊆ allPairs k) (he : A.card = l)
    (hl : l ≤ j) (hj : j ≤ (allPairs n).card)
    (h : n^k * j.choose l ≤ w * (allPairs n).card.choose l) :
    ∃ E ∈ (allPairs n).powersetCard j, (marked A E).card ≤ w := by
  let N := (allPairs n).card
  let D := (allPairs n).powersetCard j
  have hb : ∑ E ∈ D, (marked A E).card ≤ D.card * w := by
    calc
      _ = ∑ E ∈ D, ∑ f : Fin k ↪ Fin n, if place A f ⊆ E then 1 else 0 := by
        simp only [sum_boole, Nat.cast_id, marked]
      _ = ∑ _f : Fin k ↪ Fin n, (N-l).choose (j-l) := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro f _
        rw [sum_boole,Nat.cast_id]
        change (extend j (place A f)).card = _
        rw [num_extend (placed ha f) (by rwa [placed_size,he]),placed_size,he]
      _ ≤ n^k * (N-l).choose (j-l) := by
        rw [sum_const,smul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow ..)
      _ ≤ _ := by
        have hc : D.card = N.choose j := card_powersetCard ..
        rw [hc]
        apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hl)
        rw [mul_right_comm (n^k),mul_right_comm (N.choose j),Nat.choose_mul hl]
        exact (Nat.mul_le_mul_right _ h).trans_eq (by unfold N; ring)
  by_contra! he
  have hd : D.Nonempty := card_pos.mp (by
    unfold D
    rw [card_powersetCard]
    exact Nat.choose_pos hj)
  have := sum_lt_sum_of_nonempty hd (fun E hE => he E hE)
  rw [sum_const,smul_eq_mul] at this
  exact this.not_ge hb

lemma alter (ha : A ⊆ allPairs k) (he : A.card = l) (hp : 0 < l)
    (hl : l ≤ j) (hj : j ≤ (allPairs n).card)
    (h : n^k * j.choose l ≤ w * (allPairs n).card.choose l) :
    possible n (j-w) A := by
  classical
  obtain ⟨E,hE,hc⟩ := average ha he hl hj h
  obtain ⟨hs,hsz⟩ := mem_powersetCard.mp hE
  obtain ⟨e,hae⟩ := card_pos.mp (he.symm ▸ hp : 0 < A.card)
  let U := (marked A E).image fun f : Fin k ↪ Fin n => e.map f
  have hu : U.card ≤ w := card_image_le.trans hc
  have hd : j-w ≤ (E \ U).card := by
    have ht := le_card_sdiff U E
    omega
  obtain ⟨F,hF,hsize⟩ := exists_subset_card_eq hd
  refine ⟨F,hF.trans (sdiff_subset.trans hs),hsize,?_⟩
  rintro ⟨f,hf⟩
  have hm : f ∈ marked A E := mem_filter.mpr ⟨mem_univ _,
    image_subset_iff.mpr (fun p he => (mem_sdiff.mp (hF (hf p he))).1)⟩
  exact (mem_sdiff.mp (hF (hf _ hae))).2 (mem_image_of_mem _ hm)

lemma multiplied {N : ℕ} (h : n^k * j^l ≤ w * (N+1-l)^l) :
    n^k * j.choose l ≤ w * N.choose l := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos l)
  rw [mul_left_comm l.factorial, mul_left_comm l.factorial w,
    ← Nat.descFactorial_eq_factorial_mul_choose,← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)).trans
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N l)))

end Cores766

open Finset Filter
namespace Cores766
variable {n k l r : ℕ}

lemma floor_lower (hk : k < l) (hl : l ≤ k^2/4) (hn : 8*l ≤ n)
    (hr : 0 < r) (hrn : 8*r ≤ n)
    (h : n^k*(8*r)^l ≤ n*r*n^l) : n*r ≤ goal n k l := by
  have hn' : 0 < n := by omega
  have hm : 0 < n*r := Nat.mul_pos hn' hr
  have hj : l ≤ 2*(n*r) := by have := Nat.le_mul_of_pos_right n hr; omega
  let N := (allPairs n).card
  have hN : n*n + 4*l ≤ 4*N := by
    unfold N
    rw [size_all,Nat.choose_two_right]
    have ha : n*(n-1) + n = n*n := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn']
    have hb : 8*n ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    omega
  have hh : 2*(n*r) ≤ (allPairs n).card := by
    have : 8*(n*r) ≤ n*n := by rw [← mul_assoc,mul_comm 8,mul_assoc]; gcongr
    unfold N at hN
    omega
  have ht : n^k * (2*(n*r))^l ≤ n*r*(N+1-l)^l := by
    have he : n*n ≤ 4*(N+1-l) := by omega
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4^l)
    calc
      _ = (n^k*(8*r)^l) * n^l := by simp only [mul_pow]; rw [show 8 = 2*4 by rfl,mul_pow]; ring
      _ ≤ (n*r*n^l) * n^l := Nat.mul_le_mul_right _ h
      _ = n*r*(n*n)^l := by rw [mul_pow,mul_assoc (n*r)]
      _ ≤ n*r*(4*(N+1-l))^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
      _ = _ := by rw [mul_pow]; ring
  suffices n*r-1 < goal n k l by omega
  rw [levels hk hl]
  intro A ha hc
  rw [Nat.sub_add_cancel hm]
  have ho := alter ha hc (by omega) hj hh (multiplied ht)
  rwa [show 2*(n*r)-n*r=n*r by omega] at ho

lemma dominates (hk : k < l) (hl : l ≤ k^2/4) (r : ℕ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, n*r ≤ goal n k l := by
  filter_upwards [eventually_ge_atTop (8*l),eventually_ge_atTop (8*r),
    eventually_ge_atTop ((8*r)^l)] with n hn h₁ h₂
  apply floor_lower hk hl hn hr h₁
  rw [mul_comm (n^k)]
  exact Nat.mul_le_mul (h₂.trans (Nat.le_mul_of_pos_right n hr))
    (Nat.pow_le_pow_right (by omega) hk.le)

end Cores766

open Finset
namespace Cores766
variable {n k l j a b d : ℕ} {G : Bag n}

def grid (S T : Finset (Fin k)) : Bag k :=
  (S ×ˢ T).image fun p => s(p.1,p.2)

lemma pack {S T : Finset (Fin k)} (hd : Disjoint S T) :
    grid S T ⊆ allPairs k ∧ (grid S T).card = S.card*T.card := by
  constructor
  · intro z hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact allowed.mpr fun h => disjoint_left.mp hd hx (h.symm ▸ hy)
  · unfold grid
    rw [card_image_of_injOn,card_product]
    rintro ⟨x,y⟩ h ⟨u,v⟩ e he
    obtain ⟨hx,_⟩ := mem_product.mp h
    obtain ⟨_,hv⟩ := mem_product.mp e
    rcases Sym2.eq_iff.mp he with ht|ht
    · exact Prod.ext ht.1 ht.2
    · exact (disjoint_left.mp hd hx (ht.1.symm ▸ hv)).elim

lemma send {S : Finset (Fin k)} {T U : Finset (Fin n)}
    (ht : T.card = S.card) (hu : U.card = Sᶜ.card)
    (hg : G ⊆ allPairs n) (h : ∀ i ∈ U, T ⊆ row G i) :
    copied (grid Sᶜ S) G := by
  classical
  have hd : Disjoint T U := disjoint_left.mpr fun x hx hy =>
    (allowed.mp (hg (in_row.mp (h x hy hx)))) rfl
  let e : S ≃ T := Finset.equivOfCardEq ht.symm
  let f : (Sᶜ : Finset (Fin k)) ≃ U := Finset.equivOfCardEq hu.symm
  let g (i : Fin k) : Fin n := if hi : i ∈ S then e ⟨i,hi⟩ else f ⟨i,mem_compl.mpr hi⟩
  have left (i) (hi : i ∈ S) : g i ∈ T := by
    unfold g
    rw [dif_pos hi]
    exact Subtype.property _
  have right (i) (hi : i ∉ S) : g i ∈ U := by
    unfold g
    rw [dif_neg hi]
    exact Subtype.property _
  have inj : Function.Injective g := by
    intro i j he
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · unfold g at he
      rw [dif_pos hi,dif_pos hj] at he
      exact congrArg Subtype.val (e.injective (Subtype.ext he))
    · exact (disjoint_left.mp hd (left _ hi) (he.symm ▸ right _ hj)).elim
    · exact (disjoint_left.mp hd (left _ hj) (he ▸ right _ hi)).elim
    · unfold g at he
      rw [dif_neg hi,dif_neg hj] at he
      exact congrArg Subtype.val (f.injective (Subtype.ext he))
  refine ⟨⟨g,inj⟩,?_⟩
  intro z hz
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact in_row.mp (h _ (right _ (mem_compl.mp hx)) (left _ hy))

lemma balanced (hl : l ≤ k^2/4) : l ≤ (k-k/2)*(k/2) := by
  let a := k/2
  have hh : k = a+a ∨ k = a+a+1 := by unfold a; omega
  change l ≤ (k-a)*a
  rw [Nat.le_div_iff_mul_le (by decide)] at hl
  rcases hh with h|h
  · rw [h] at hl ⊢
    rw [Nat.add_sub_cancel]
    nlinarith
  · have he : k-a = a+1 := by omega
    rw [he]; nlinarith

lemma rows (hk : k < l) (hl : l ≤ k^2/4) (hj : j < goal n k l) :
    ∃ G : Bag n, G.card = j+1 ∧
      ∑ i, (row G i).card.choose (k/2) ≤ (k-k/2)*n.choose (k/2) := by
  let a := k/2
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show a ≤ (univ : Finset (Fin k)).card by simp [a]; omega)
  obtain ⟨hS,hsize⟩ := pack (disjoint_compl_left (a := S))
  rw [card_compl, Fintype.card_fin,hs] at hsize
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq ((balanced hl).trans_eq hsize.symm)
  obtain ⟨G,hg,hc,hfree⟩ := (levels hk hl).mp hj _ (ha.trans hS) he
  refine ⟨G,hc,?_⟩
  let C := (univ : Finset (Fin n)).powersetCard a
  have common (T) (ht : T ∈ C) : (univ.filter fun i => T ⊆ row G i).card ≤ k-a := by
    by_contra! hn
    obtain ⟨U,hu,hnum⟩ := exists_subset_card_eq hn.le
    apply hfree
    apply copy_more ha
    exact send ((mem_powersetCard.mp ht).2.trans hs.symm)
      (by rw [card_compl,Fintype.card_fin,hs,hnum]) hg (fun _ h => (mem_filter.mp (hu h)).2)
  have hrow (i : Fin n) : (∑ T ∈ C, if T ⊆ row G i then 1 else 0 : ℕ) =
      (row G i).card.choose a := by
    have he : C.filter (· ⊆ row G i) = (row G i).powersetCard a := by
      ext z
      simp [C,and_comm]
    rw [sum_boole,he,card_powersetCard,Nat.cast_id]
  change ∑ i, (row G i).card.choose a ≤ (k-a)*n.choose a
  simp_rw [← hrow]
  rw [sum_comm]
  simp only [sum_boole,Nat.cast_id]
  exact (sum_le_sum common).trans_eq (by simp [C,mul_comm])

end Cores766

open Finset
namespace Cores766
variable {k n j l a d r : ℕ}

lemma row_total (G : Bag n) : G.card ≤ ∑ i, (row G i).card := by
  have hs : G ⊆ univ.biUnion fun i => (row G i).image (fun y => s(i,y)) := by
    intro p hp
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective p
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ (in_row.mpr hp)⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

lemma extrapolate (ha : 0 < a) (r d : ℕ) :
    r*d.choose a ≤ d*d.choose a + d*r.choose a := by
  by_cases h : r ≤ d
  · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right ..)
  apply le_add_left
  obtain _|a := a
  · omega
  obtain _|d := d
  · simp
  obtain _|r := r
  · omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
  rw [mul_assoc,mul_assoc (d+1),← Nat.add_one_mul_choose_eq,← Nat.add_one_mul_choose_eq,
    ← mul_assoc,← mul_assoc,mul_comm (r+1)]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

def cutoff (n k j : ℕ) :=
  decide (n * (j/(2*n)).choose (k/2) ≤ (k-k/2)*n.choose (k/2))

lemma within (hk : k < l) (hl : l ≤ k^2/4) (hj : j < goal n k l) :
    cutoff n k j = true := by
  obtain ⟨G,hsize,hc⟩ := rows hk hl hj
  let d := j/(2*n)
  let a := k/2
  have ha : 0 < a := by have := large hk hl; unfold a; omega
  rw [cutoff,decide_eq_true_eq]
  change n * d.choose a ≤ (k-a) * n.choose a
  by_cases h : d = 0
  · simp [h,Nat.choose_eq_zero_of_lt ha]
  have hs : 2*n*d ≤ ∑ i, (row G i).card := by
    exact (Nat.mul_div_le j (2*n)).trans
      ((show j ≤ G.card by omega).trans (row_total _))
  have he : 2*(d*(n*d.choose a)) ≤ d*(n*d.choose a) + d*((k-a)*n.choose a) := by
    calc
      _ = (2*n*d)*d.choose a := by ring
      _ ≤ (∑ i, (row G i).card) * d.choose a := Nat.mul_le_mul_right _ hs
      _ = ∑ i, (row G i).card * d.choose a := sum_mul ..
      _ ≤ ∑ i, (d*d.choose a + d*(row G i).card.choose a) :=
        sum_le_sum (fun i _ => extrapolate ha _ _)
      _ = d*(n*d.choose a) + d * ∑ i, (row G i).card.choose a := by
        rw [sum_add_distrib,sum_const,← mul_sum,smul_eq_mul,card_univ,Fintype.card_fin,mul_left_comm n d]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
  exact Nat.le_of_mul_le_mul_left (by omega) (Nat.pos_of_ne_zero h)

lemma width_bound {m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (h : m*d.choose (k/2) ≤ (k-k/2)*m.choose (k/2)) :
    d < k ∨ d^(k/2) ≤ 2^(k/2) * ((k/2).factorial * (k-k/2)) * m^(k/2-1) := by
  by_cases hdk : d < k
  · exact .inl hdk
  right
  let a := k/2
  have ha : 1 ≤ a := by unfold a; omega
  have hd : a ≤ d := by unfold a; omega
  have hl : d^a ≤ 2^a * (a.factorial * d.choose a) := by
    have hlo := Nat.pow_succ_le_ascFactorial (d-a+1) a
    rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.sub_add_cancel hd] at hlo
    calc
      _ ≤ (2*(d-a+1))^a := Nat.pow_le_pow_left (by unfold a; omega) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hlo
  have hc := h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow m a))
  apply Nat.le_of_mul_le_mul_left _ hm
  change m*d^a ≤ m*(2^a * (a.factorial * (k-a)) * m^(a-1))
  calc
    _ ≤ m*(2^a*(a.factorial*d.choose a)) := Nat.mul_le_mul_left _ hl
    _ = 2^a*a.factorial*(m*d.choose a) := by ring
    _ ≤ 2^a*a.factorial*((k-a)*m^a) := Nat.mul_le_mul_left _ hc
    _ = _ := by
      have he : m^a = m^(a-1)*m := by rw [← pow_succ,Nat.sub_add_cancel ha]
      rw [he]; ring

end Cores766

open Finset
namespace Cores766
variable {k n j : ℕ}

def maps (n : ℕ) : (k : ℕ) → List (Fin k → Fin n)
  | 0 => [Fin.elim0]
  | k+1 => (List.finRange n).flatMap fun i =>
    (maps n k).map (fun f => Fin.cons i f)

lemma every (f : Fin k → Fin n) : f ∈ maps n k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ k ih =>
    rw [maps, List.mem_flatMap]
    refine ⟨f 0,by simp,List.mem_map.mpr ⟨fun j => f j.succ, ih _,?_⟩⟩
    funext j
    cases j using Fin.cases <;> simp

lemma length_maps (n k : ℕ) : (maps n k).length = n^k := by
  induction k with
  | zero => simp [maps]
  | succ k ih =>
    rw [maps,List.length_flatMap]
    simp [ih,pow_succ']

def script (n : ℕ) (A : Bag k) : List (Bag n) :=
  (maps n k).filterMap fun f =>
    if ∀ x y, f x = f y → x = y then some (A.image (Sym2.map f)) else none

lemma length_script (n : ℕ) (A : Bag k) : (script n A).length ≤ n^k :=
  (List.length_filterMap_le ..).trans_eq (length_maps ..)

lemma in_script (P : Bag n) (A : Bag k) :
    P ∈ script n A ↔ ∃ f : Fin k ↪ Fin n, place A f = P := by
  rw [script,List.mem_filterMap]
  constructor
  · rintro ⟨f,_,hh⟩
    split at hh
    · rename_i h
      exact ⟨⟨f,fun _ _ => h _ _⟩, Option.some.inj hh⟩
    · contradiction
  · rintro ⟨f,rfl⟩
    exact ⟨f,every _,if_pos (show ∀ x y, f x = f y → x = y from fun _ _ he => f.injective he)⟩

def pool (n j : ℕ) : Finset (Bag n) :=
  (range (j+1)).biUnion fun t => (allPairs n).powersetCard t

lemma in_pool {P : Bag n} : P ∈ pool n j ↔ P ⊆ allPairs n ∧ P.card ≤ j := by
  simp only [pool,mem_biUnion,mem_range,mem_powersetCard]
  exact ⟨fun ⟨_,h,hp,hc⟩ => ⟨hp,by omega⟩,fun ⟨hp,h⟩ => ⟨_,Nat.lt_succ_of_le h,hp,rfl⟩⟩

lemma pool_size (n j : ℕ) : (pool n j).card ≤ (j+1) * (n.choose 2 + 1)^j := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _t ∈ range (j+1), (n.choose 2 + 1)^j := by
      refine sum_le_sum fun t ht => ?_
      rw [card_powersetCard,size_all]
      exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp ht))))
    _ = _ := by simp

end Cores766

open Finset
namespace Cores766
variable {n k l j : ℕ}

abbrev Table (n : ℕ) := Finset (Bag n × ℤ)

def put (n j : ℕ) (v : Bag n → ℤ) : Table n :=
  (pool n j).image fun P => (P,v P)

def get (T : Table n) (P : Bag n) := ∑ u ∈ T, if u.1 = P then u.2 else 0

lemma at_pool (v : Bag n → ℤ) (P : Bag n) (h : P ∈ pool n j) :
    get (put n j v) P = v P := by
  unfold put get
  rw [sum_image]
  · simp [h]
  exact fun _ _ _ _ he => (Prod.mk.inj he).1

lemma not_at_pool (v : Bag n → ℤ) (P : Bag n) (h : P ∉ pool n j) :
    get (put n j v) P = 0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact if_neg (show p ≠ P from fun e => h (e ▸ hp))

def updates (j : ℕ) : List (Bag n) → Table n
  | [] => put n j (fun P => (n.choose 2 - P.card).choose (j-P.card))
  | a :: L =>
    let T := updates j L
    put n j fun P => get T P - get T (P ∪ a)

lemma entries (j : ℕ) (L : List (Bag n)) :
    (updates j L).card ≤ (j+1)*(n.choose 2 + 1)^j := by
  cases L <;> rw [updates] <;> exact card_image_le.trans (pool_size ..)

def clean (E P : Bag n) (L : List (Bag n)) := P ⊆ E ∧ ∀ a ∈ L, ¬ a ⊆ E

instance (E P : Bag n) (L : List (Bag n)) : Decidable (clean E P L) := by
  unfold clean
  infer_instance

def count (j : ℕ) (L : List (Bag n)) (P : Bag n) :=
  ∑ E ∈ (allPairs n).powersetCard j, if clean E P L then (1:ℤ) else 0

lemma count_cons (j : ℕ) (L : List (Bag n)) (P a : Bag n) :
    count j (a :: L) P = count j L P - count j L (P ∪ a) := by
  unfold count
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro E _
  by_cases h : a ⊆ E <;> simp [clean,union_subset_iff,h]

lemma outside (L : List (Bag n)) (P : Bag n) (h : P ∉ pool n j) :
    count j L P = 0 := by
  apply sum_eq_zero
  intro E hE
  obtain ⟨he,hc⟩ := mem_powersetCard.mp hE
  apply if_neg
  intro hc'
  exact h (in_pool.mpr ⟨hc'.1.trans he, (card_le_card hc'.1).trans_eq hc⟩)

lemma computes (j : ℕ) (L : List (Bag n)) (P : Bag n) :
    get (updates j L) P = count j L P := by
  induction L generalizing P with
  | nil =>
    rw [updates]
    by_cases h : P ∈ pool n j
    · rw [at_pool _ _ h]
      simp only [count,clean,List.not_mem_nil,false_implies,implies_true,and_true,sum_boole]
      obtain ⟨hp,he⟩ := in_pool.mp h
      simpa only [extend,size_all] using congrArg (fun v : ℕ => (v:ℤ)) (num_extend hp he).symm
    · rw [not_at_pool _ _ h,outside _ _ h]
  | cons a L ih =>
    rw [updates]
    by_cases h : P ∈ pool n j
    · rw [at_pool _ _ h]
      simp only [ih,count_cons]
    · rw [not_at_pool _ _ h,outside _ _ h]

def score (n j : ℕ) (A : Bag k) := get (updates j (script n A)) ∅

lemma score_ne (n j : ℕ) (A : Bag k) : score n j A ≠ 0 ↔ possible n j A := by
  rw [score,computes,count,sum_boole,Ne,Int.natCast_eq_zero,← ne_eq,← Nat.pos_iff_ne_zero,card_pos]
  have h (E : Bag n) : clean E ∅ (script n A) ↔ ¬copied A E := by
    rw [placed_iff,clean]
    constructor
    · rintro ⟨_,hs⟩ ⟨f,hf⟩
      exact hs _ ((in_script _ _).mpr ⟨f,rfl⟩) hf
    · intro ha
      refine ⟨empty_subset _,?_⟩
      intro P hp h
      obtain ⟨f,rfl⟩ := (in_script _ _).mp hp
      exact ha ⟨f,h⟩
  simp [Finset.Nonempty,possible,h,and_assoc]

def value (n k l : ℕ) :=
  ((range (n.choose 2)).filter fun j =>
    if cutoff n k j then ∀ A ∈ family k l, score n (j+1) A ≠ 0 else False).card

lemma test (hk : k < l) (hl : l ≤ k^2/4) (j : ℕ) :
    (if cutoff n k j then ∀ A ∈ family k l, score n (j+1) A ≠ 0 else False) ↔ holds n k l j := by
  split
  · simp only [score_ne,holds]
  · rename_i h
    exact iff_of_false id (fun he => h (within hk hl (sufficient hk hl he)))

end Cores766

open Finset Filter Asymptotics
namespace Cores766
variable {n k l j : ℕ}

lemma ceiling (hk : k < l) (hl : l ≤ k^2/4) (hj : j < goal n k l) :
    j < n.choose 2 := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (fit hk hl)
  obtain ⟨E,hE,he,_⟩ := (levels hk hl).mp hj A ha hc
  rw [← size_all]
  exact he.ge.trans (card_le_card hE)

lemma comparison (n : ℕ) (hk : k < l) (hl : l ≤ k^2/4) :
    value n k l ≤ goal n k l ∧ goal n k l ≤ value n k l + n*k := by
  constructor
  · rw [← card_range (goal n k l)]
    apply card_le_card
    intro j hj
    exact mem_range.mpr (sufficient hk hl ((test hk hl _).mp (mem_filter.mp hj).2))
  · apply Nat.sub_le_iff_le_add.mp
    rw [← card_range (goal n k l - n*k)]
    apply card_le_card
    intro j hj
    rw [mem_range] at hj
    have h := necessary hk hl (n := n) (j := j) (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr (ceiling hk hl (sufficient hk hl h)), (test hk hl _).mpr h⟩

lemma relative (hk : k < l) (hl : l ≤ k^2/4) :
    Tendsto (fun n => (value n k l : ℝ) / goal n k l) atTop (nhds 1) := by
  have positive : ∀ᶠ n in atTop, 0 < (goal n k l : ℝ) := by
    filter_upwards [dominates hk hl 1 (by decide),eventually_ge_atTop 1] with n hn h
    exact_mod_cast (show 0 < goal n k l by omega)
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨r,hr⟩ := exists_nat_gt ((k:ℝ)/(1-b))
    have h₁ : 0 < 1-b := sub_pos.mpr hb
    have hr' : 0 < r := by
      exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ (k:ℝ)/(1-b)) hr)
    have he := (div_lt_iff₀ h₁).mp hr
    filter_upwards [dominates hk hl r hr',positive,eventually_ge_atTop 1] with n hn hp h
    have hn' : (n:ℝ) * r ≤ goal n k l := by exact_mod_cast hn
    have hh : (goal n k l : ℝ) ≤ value n k l + (n:ℝ) * k := by
      exact_mod_cast (comparison n hk hl).2
    have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n from h)
    rw [lt_div_iff₀ hp]
    nlinarith [mul_lt_mul_of_pos_left he hn₀,mul_le_mul_of_nonneg_right hn' h₁.le]
  · intro b hb
    filter_upwards [positive] with n hn
    apply lt_of_le_of_lt _ hb
    rw [div_le_one hn]
    exact_mod_cast (comparison n hk hl).1

lemma asymptotic (hk : k < l) (hl : l ≤ k^2/4) :
    (fun n => (goal n k l : ℝ)) =Θ[atTop] (fun n => (value n k l : ℝ)) := by
  constructor
  · apply IsBigO.of_bound (2:ℝ)
    filter_upwards [dominates hk hl (2*k) (by have := large hk hl; omega)] with n hn
    simp only [Real.norm_natCast]
    rw [show n * (2 * k) = 2 * (n * k) by ring] at hn
    have := (comparison n hk hl).2
    exact_mod_cast (show goal n k l ≤ 2 * value n k l by omega)
  · apply IsBigO.of_bound (1:ℝ)
    filter_upwards with n
    simp only [Real.norm_natCast,one_mul]
    exact_mod_cast (comparison n hk hl).1

end Cores766

noncomputable def OMA.answer (k l n : ℕ) : ℝ := Cores766.value n k l

theorem OMA.solution :
    Erdos766.erdos_766.variants.minExtremalNumber_estimate.answer = OMA.answer →
    type_of% @Erdos766.erdos_766.variants.minExtremalNumber_estimate := by
  intro h
  rw [h]
  exact fun _ _ hk hl => Cores766.asymptotic hk hl

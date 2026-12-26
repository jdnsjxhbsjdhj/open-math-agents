import FormalConjectures.ErdosProblems.«1033»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace OMA.E1033
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {A B T R : Finset V}

private inductive Block (G : SimpleGraph V) : Finset V → Prop
  | clique {B : Finset V} : 3 ≤ B.card → G.IsClique (B : Set V) → Block G B
  | bow {T R : Finset V} {z : V} : G.IsNClique 3 T → G.IsNClique 3 R → T ∩ R = {z} → Block G (T ∪ R)

private lemma Block.card_ge (h : Block G B) : 3 ≤ B.card := by
  cases h with
  | clique h _ => exact h
  | bow h _ _ => exact h.card_eq.ge.trans (card_le_card subset_union_left)

private lemma bow_sz {z : V} (hT : G.IsNClique 3 T) (hR : G.IsNClique 3 R) (hi : T ∩ R = {z}) : (T ∪ R).card = 5 := by
  have := card_union_add_card_inter T R; rw [hi, card_singleton, hT.card_eq, hR.card_eq] at this; omega

private abbrev cv (P : Finset (Finset V)) : Finset V := P.biUnion id
private abbrev rst [Fintype V] (P : Finset (Finset V)) := univ \ cv P
private def Pack (G : SimpleGraph V) (P : Finset (Finset V)) := (P : Set (Finset V)).PairwiseDisjoint id ∧ ∀ B ∈ P, Block G B

private lemma Pack.union {P Q} (hP : Pack G P) (hQ : Pack G Q) (hd : Disjoint (cv P) (cv Q)) : Pack G (P ∪ Q) :=
  ⟨by rw [coe_union, Set.pairwiseDisjoint_union]; exact ⟨hP.1, hQ.1, fun _ hA _ hB _ => hd.mono (subset_biUnion_of_mem id hA) (subset_biUnion_of_mem id hB)⟩,
   fun B hB => (mem_union.1 hB).elim (hP.2 B) (hQ.2 B)⟩

private structure Opt (G : SimpleGraph V) (P : Finset (Finset V)) : Prop where
  pack : Pack G P
  max : ∀ Q, Pack G Q → (cv Q).card ≤ (cv P).card

section Ex
variable [Fintype V] {P Q : Finset (Finset V)} (p : Opt G P)
include p

private lemma Opt.swap {S : Finset (Finset V)} (hs : S ⊆ P) (hQ : Pack G Q) (hq : cv Q ⊆ cv S ∪ rst P) : (cv Q).card ≤ (cv S).card := by
  have hd : Disjoint (cv (P \ S)) (cv S) := by
    rw [disjoint_biUnion_left]; intro A hA; rw [disjoint_biUnion_right]
    exact fun B hB => p.pack.1 (sdiff_subset hA) (hs hB) fun e => (mem_sdiff.1 hA).2 (e ▸ hB)
  have hqdis := (disjoint_union_right.2 ⟨hd, sdiff_disjoint.symm.mono_left (biUnion_subset_biUnion_of_subset_left id sdiff_subset)⟩).mono_right hq
  have h := p.max _ (Pack.union ⟨p.pack.1.subset sdiff_subset, fun B hB => p.pack.2 B (sdiff_subset hB)⟩ hQ hqdis)
  rw [show cv (P \ S ∪ Q) = cv (P \ S) ∪ cv Q from union_biUnion, card_union_of_disjoint hqdis, ← show cv (P \ S) ∪ cv S = cv P by rw [← union_biUnion, sdiff_union_of_subset hs],
    card_union_of_disjoint hd] at h; omega

private lemma Opt.one (hB : B ∈ P) (hT : Block G T) (hs : T ⊆ B ∪ rst P) : T.card ≤ B.card := by
  simpa using p.swap (Q := {T}) (singleton_subset_iff.2 hB) (by simp [Pack, hT]) (by simpa using hs)

private lemma Opt.two (hB : B ∈ P) (hT : Block G T) (hR : Block G R) (hd : Disjoint T R) (hs : T ∪ R ⊆ B ∪ rst P) : T.card + R.card ≤ B.card := by
  have hp : Pack G ({T} ∪ {R}) := Pack.union (by simp [Pack, hT]) (by simp [Pack, hR]) (by simpa using hd)
  simpa [union_biUnion, card_union_of_disjoint hd] using p.swap (singleton_subset_iff.2 hB) hp (by simpa [union_biUnion] using hs)

private lemma Opt.tri_swap (hB : B ∈ P) (hc : G.IsClique (B : Set V)) (hT : G.IsNClique 3 T) (hs : T ⊆ B ∪ rst P) (hn : ¬ T ⊆ B) : (B \ T).card < 3 := by
  by_contra! hr
  have h := p.two hB (.clique hT.card_eq.ge hT.isClique) (.clique hr (hc.subset sdiff_subset)) sdiff_disjoint.symm
    (union_subset hs (sdiff_subset.trans subset_union_left))
  have hlt : B.card < (B ∪ T).card := card_lt_card (ssubset_of_subset_of_ne subset_union_left fun e => hn (e ▸ subset_union_right))
  have := card_sdiff_add_card B T; omega

private lemma Opt.no_common (hB : B ∈ P) (hc : G.IsClique (B : Set V)) {x y z : V}
    (hx : x ∈ rst P) (hy : y ∈ rst P) (hz : z ∈ B) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  have hxb : x ∉ B := fun h => (mem_sdiff.1 hx).2 (subset_biUnion_of_mem id hB h)
  have hyb : y ∉ B := fun h => (mem_sdiff.1 hy).2 (subset_biUnion_of_mem id hB h)
  let T : Finset V := {x, y, z}
  have hT : G.IsNClique 3 T := is3Clique_iff.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hsub : T ⊆ B ∪ rst P := by simp [T, insert_subset_iff, mem_union, hx, hy, hz]
  have hi : B ∩ T = {z} := by ext w; simp [T]; grind
  have hs := p.tri_swap hB hc hT hsub fun h => hxb (h (by simp [T]))
  have hcard := card_sdiff_add_card_inter B T; rw [hi, card_singleton] at hcard
  have hb := (p.pack.2 B hB).card_ge; have hb3 : B.card = 3 := by omega
  have hl := p.one hB (.bow ⟨hc, hb3⟩ hT hi) (union_subset subset_union_left hsub)
  have := bow_sz ⟨hc, hb3⟩ hT hi; omega

private lemma Opt.pt_bound (hB : B ∈ P) (hc : G.IsClique (B : Set V)) {x : V} (hx : x ∈ rst P) :
    4 * (B.filter (G.Adj x)).card ≤ 3 * B.card := by
  let N := B.filter (G.Adj x)
  have hxb : x ∉ B := fun h => (mem_sdiff.1 hx).2 (subset_biUnion_of_mem id hB h)
  have hcard := card_insert_of_notMem hxb; have hb := (p.pack.2 B hB).card_ge
  have hlt : N.card < B.card := card_lt_card (ssubset_of_subset_of_ne (filter_subset _ _) fun h => by
    have hcl : G.IsClique ((insert x B : Finset V) : Set V) := by
      rw [coe_insert, isClique_insert_of_notMem hxb]; exact ⟨hc, fun z hz => (mem_filter.1 (show z ∈ N by rwa [h])).2⟩
    have := p.one hB (.clique (by omega) hcl) (by simp [insert_subset_iff, mem_union, hx]); omega)
  change 4 * N.card ≤ _; by_cases hsm : B.card ≤ 4; · omega
  suffices N.card ≤ 1 by omega
  apply card_le_one_iff.2; intro y z hy hz
  by_contra! hne
  obtain ⟨hyB, hxy⟩ := mem_filter.1 hy; obtain ⟨hzB, hxz⟩ := mem_filter.1 hz
  have h := p.tri_swap hB hc (is3Clique_iff.2 ⟨x, y, z, hxy, hxz, hc hyB hzB hne, rfl⟩)
    (by simp [insert_subset_iff, mem_union, hx, hyB, hzB]) fun h => hxb (h (by simp))
  have hi : B ∩ ({x, y, z} : Finset V) = {y, z} := by ext w; simp; grind
  have hcard := card_sdiff_add_card_inter B {x, y, z}; rw [hi, card_pair hne] at hcard; omega

end Ex

private def eb (G : SimpleGraph V) (A B : Finset V) : ℝ := ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0

private lemma eb_comm (G : SimpleGraph V) (A B : Finset V) : eb G A B = eb G B A := by
  unfold eb; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [G.adj_comm]

private lemma eb_pair {x y : V} (hne : x ≠ y) (B : Finset V) (h : ∀ z ∈ B, G.Adj x z → ¬ G.Adj y z) : eb G {x, y} B ≤ B.card := by
  unfold eb; rw [sum_pair hne, ← sum_add_distrib]
  refine (sum_le_sum fun z hz => ?_).trans_eq (by simp : ∑ _ ∈ B, (1 : ℝ) = B.card)
  by_cases hx : G.Adj x z
  · simp [hx, h z hz hx]
  · by_cases hy : G.Adj y z <;> simp [hx, hy]

private lemma tri_avg {f : V → ℝ} {τ : ℝ} (B : Finset V) (hb : 3 ≤ B.card) (h : ∀ T ⊆ B, T.card = 3 → ∑ x ∈ T, f x ≤ τ) :
    ∑ x ∈ B, f x ≤ B.card * (τ / 3) := by
  induction B using Finset.eraseInduction with
  | _ B ih =>
    by_cases he : B.card = 3
    · rw [he, Nat.cast_ofNat]; linarith only [h B Subset.rfl he]
    obtain ⟨x, hx, hm⟩ := exists_min_image B f (card_pos.1 (by omega))
    obtain ⟨T, ht, hc⟩ := exists_subset_card_eq hb
    have hm' := sum_le_sum (s := T) fun y hy => hm y (ht hy); simp [hc, nsmul_eq_mul] at hm'
    have hcard := card_erase_add_one hx
    have hh := ih x hx (by omega) fun S hs => h S (hs.trans (erase_subset _ _))
    have hc' : ((B.erase x).card : ℝ) + 1 = B.card := by exact_mod_cast hcard
    rw [← sum_erase_add _ f hx, ← hc', add_mul, one_mul]; linarith only [hh, hm', h T ht hc]

variable [Fintype V] {P : Finset (Finset V)} (p : Opt G P)

private lemma deg_sum [DecidableRel G.Adj] (A : Finset V) : eb G A univ = ∑ x ∈ A, (G.degree x : ℝ) := by
  unfold eb; refine sum_congr rfl fun x _ => ?_
  rw [← G.card_neighborFinset_eq_degree]; trans ((univ.filter (G.Adj x)).card : ℝ)
  · rw [← sum_boole]; exact sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]
  · congr 2; ext y; simp

include p in
private lemma remainder (W : Finset V) (hw : W ⊆ rst P) :
    ∃ s : ℝ, eb G W W ≤ (W.card : ℝ) ^ 2 / 2 - s ^ 2 / 2 ∧
      ∀ B ∈ P, G.IsClique (B : Set V) → eb G W B ≤ B.card * ((W.card : ℝ) / 2 + s / 4) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases ha : ∃ x ∈ W, ∃ y ∈ W, G.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := ha
      let E : Finset V := {x, y}; let U := W \ E
      have hE : E ⊆ W := by simp [E, insert_subset_iff, hx, hy]
      have hUc : U.card + 2 = W.card := by simpa [U, E, card_pair hxy.ne] using card_sdiff_add_card_eq_card hE
      have hs : U ⊂ W := ssubset_of_subset_of_ne sdiff_subset fun e => (mem_sdiff.1 (show x ∈ U by rwa [e])).2 (by simp [E])
      obtain ⟨s, hr, hb⟩ := ih U hs (sdiff_subset.trans hw)
      have he : E ∪ U = W := union_sdiff_of_subset hE; have hd : Disjoint E U := sdiff_disjoint.symm
      have hc : (U.card : ℝ) + 2 = W.card := by exact_mod_cast hUc
      have hpair (D : Finset V) (hD : D ⊆ W) : eb G E D ≤ D.card := eb_pair hxy.ne D fun z hz hxz hyz => by
        have ht := is3Clique_iff.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
        have h0 : ({x, y, z} : Finset V).card ≤ 0 := by
          simpa using p.swap (Q := {{x, y, z}}) (empty_subset P) (by simp [Pack, Block.clique ht.card_eq.ge ht.isClique])
            (by simp [insert_subset_iff, hw hx, hw hy, hw (hD hz)])
        have := ht.card_eq; omega
      refine ⟨s, ?_, fun B hB hcl => ?_⟩
      · have h₁ : eb G W W = eb G E W + eb G U W := by rw [← he]; exact sum_union hd
        have h₂ : eb G U W = eb G E U + eb G U U := by rw [eb_comm G U W, ← he]; exact sum_union hd
        nlinarith only [h₁, h₂, hpair W Subset.rfl, hpair U sdiff_subset, hr, hc, congrArg (· ^ 2) hc]
      · have hp := eb_pair hxy.ne B fun z hz hxz hyz => p.no_common hB hcl (hw hx) (hw hy) hz hxy hxz hyz
        have hs : eb G W B = eb G E B + eb G U B := by rw [← he]; exact sum_union hd
        nlinarith only [hs, hp, hb B hB hcl, congrArg ((B.card : ℝ) * ·) hc]
    · push Not at ha
      refine ⟨W.card, by rw [sub_self]; exact le_of_eq (sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [ha x hx y hy]), fun B hB hcl => ?_⟩
      have h : eb G W B ≤ W.card * (3 * (B.card : ℝ) / 4) := (sum_le_sum (g := fun _ => 3 * (B.card : ℝ) / 4) fun x hx => by
        change ∑ y ∈ B, (if G.Adj x y then (1 : ℝ) else 0) ≤ _
        rw [sum_boole, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
        exact_mod_cast p.pt_bound hB hcl (hw hx)).trans (by simp)
      convert h using 1; ring

include p in
private lemma bow_outer {z x : V} (hB : T ∪ R ∈ P) (hT : G.IsNClique 3 T) (hR : G.IsNClique 3 R) (hi : T ∩ R = {z}) (hx : x ∈ rst P) :
    eb G (T.erase z) {x} ≤ 1 := by
  have hz : z ∈ T := (mem_inter.1 (by simp [hi] : z ∈ T ∩ R)).1
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (by rw [card_erase_of_mem hz, hT.card_eq] : (T.erase z).card = 2)
  rw [he]; refine (eb_pair hab {x} fun y hy ha hb => ?_).trans_eq (by simp)
  rw [mem_singleton.1 hy] at ha hb
  have ht : G.IsNClique 3 (insert x (T.erase z)) := by
    rw [he]; exact is3Clique_iff.2 ⟨x, a, b, ha.symm, hb.symm, hT.isClique (mem_of_mem_erase (by rw [he]; simp)) (mem_of_mem_erase (by rw [he]; simp)) hab, rfl⟩
  have hd : Disjoint (insert x (T.erase z)) R := Finset.disjoint_left.2 fun v hv hr =>
    (mem_insert.1 hv).elim (fun e => (mem_sdiff.1 hx).2 (subset_biUnion_of_mem id hB (e ▸ mem_union_right _ hr)))
      fun hv => (mem_erase.1 hv).1 (mem_singleton.1 (hi ▸ mem_inter.2 ⟨mem_of_mem_erase hv, hr⟩))
  have h1 := p.two hB (.clique ht.card_eq.ge ht.isClique) (.clique hR.card_eq.ge hR.isClique) hd
    (union_subset (insert_subset (mem_union_right _ hx) ((erase_subset _ _).trans (subset_union_left.trans subset_union_left)))
      (subset_union_right.trans subset_union_left))
  have h2 := ht.card_eq; have h3 := hR.card_eq; have h4 := bow_sz hT hR hi; omega

private lemma pack_bound (G : SimpleGraph V) [DecidableRel G.Adj] {δ τ : ℝ}
    (he : (Fintype.card V : ℝ) ^ 2 < 4 * G.edgeFinset.card) (hδ : (G.edgeFinset.card : ℝ) < Fintype.card V * δ)
    (hmin : ∀ x, δ ≤ G.degree x) (hτ : 4 * (Fintype.card V : ℝ) * τ ≤ 21 * G.edgeFinset.card)
    (hb : ∀ B, G.IsNClique 3 B → eb G B univ ≤ τ) : False := by
  obtain ⟨P, hP, hm⟩ := exists_max_image (univ.filter (Pack G)) (fun Q => (cv Q).card) ⟨∅, by simp [Pack]⟩
  simp only [mem_filter, mem_univ, true_and] at hP hm
  let p : Opt G P := ⟨hP, hm⟩; let U := rst P
  obtain ⟨s, hU, hC⟩ := remainder p U Subset.rfl
  let M := max (τ / 3 + s / 4) ((4 * τ - δ) / 10); let k := (U.card : ℝ) / 2 + M
  have hB : ∀ B ∈ P, eb G B U + eb G B univ ≤ B.card * k := fun B hBP => by
    cases p.pack.2 B hBP with
    | clique h3 hc =>
      rw [eb_comm G B U]
      have havg : eb G B univ ≤ B.card * (τ / 3) := tri_avg B h3 fun T hs hc' => hb T ⟨hc.subset hs, hc'⟩
      have hM := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((U.card : ℝ) / 2)) (le_max_left (τ / 3 + s / 4) ((4 * τ - δ) / 10))) (Nat.cast_nonneg B.card)
      dsimp only [k, M]; nlinarith only [hC B hBP hc, havg, hM]
    | @bow T R z hT hR hi =>
      have hz := mem_inter.1 (by simp [hi] : z ∈ T ∩ R)
      have hr {A} (h : ∀ x ∈ U, eb G A {x} ≤ 1) : eb G A U ≤ U.card := by
        rw [eb_comm G A U]
        exact (sum_le_sum (g := fun _ => (1 : ℝ)) fun x hx => by have := h x hx; rw [eb_comm] at this; simpa [eb] using this).trans (by simp)
      have h₁ := hr fun x hx => bow_outer p hBP hT hR hi hx
      have h₂ := hr fun x hx => bow_outer p (by rwa [union_comm]) hR hT (by rwa [inter_comm]) hx
      have spl (A : Finset V) (hzA : z ∈ A) : eb G A U = eb G {z} U + eb G (A.erase z) U := by
        unfold eb; rw [sum_singleton]; exact (add_sum_erase A _ hzA).symm
      have uc (W : Finset V) : eb G (T ∪ R) W + eb G {z} W = eb G T W + eb G R W := by rw [← hi]; exact sum_union_inter
      have hc1 : eb G {z} U ≤ U.card := by simp only [eb, sum_singleton]; exact (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans (by simp)
      have hc2 : eb G {z} U ≤ eb G {z} univ := by simp only [eb, sum_singleton]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by split_ifs <;> norm_num
      have hdz : δ ≤ eb G {z} univ := by simpa [deg_sum] using hmin z
      have hM := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((U.card : ℝ) / 2)) (le_max_right (τ / 3 + s / 4) ((4 * τ - δ) / 10))) (Nat.cast_nonneg (T ∪ R).card)
      rw [bow_sz hT hR hi, Nat.cast_ofNat] at hM ⊢
      dsimp only [k, M]; linarith only [h₁, h₂, spl T hz.1, spl R hz.2, uc U, uc univ, hc1, hc2, hdz, hb T hT, hb R hR, hM]
  have hdis : Disjoint (cv P) U := sdiff_disjoint.symm
  have hspl : cv P ∪ U = univ := union_sdiff_of_subset (subset_univ _)
  have hcard : ((cv P).card : ℝ) + U.card = Fintype.card V := by exact_mod_cast (by rw [← card_union_of_disjoint hdis, hspl, card_univ] : (cv P).card + U.card = Fintype.card V)
  have hsum := sum_le_sum hB
  have hcards : ∑ B ∈ P, B.card = (cv P).card := (card_biUnion p.pack.1).symm
  rw [← sum_mul, ← Nat.cast_sum, hcards, sum_add_distrib] at hsum
  have hcov (W : Finset V) : eb G (cv P) W = ∑ B ∈ P, eb G B W := sum_biUnion p.pack.1
  rw [← hcov, ← hcov] at hsum
  have htot : eb G univ univ = 2 * (G.edgeFinset.card : ℝ) := by rw [deg_sum]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h₁ : 2 * (G.edgeFinset.card : ℝ) = eb G (cv P) univ + eb G U univ := by rw [← htot, ← hspl]; exact sum_union hdis
  have h₂ : eb G U univ = eb G (cv P) U + eb G U U := by rw [eb_comm G U univ, ← hspl]; exact sum_union hdis
  have hineq : 2 * (G.edgeFinset.card : ℝ) ≤ (U.card : ℝ) ^ 2 / 2 - s ^ 2 / 2 + (cv P).card * k := by linarith only [h₁, h₂, hsum, hU]
  let K := max ((Fintype.card V : ℝ) / 2) M
  have hK : (Fintype.card V : ℝ) * K < 2 * G.edgeFinset.card + s ^ 2 / 2 := by
    simp only [K, M, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), max_lt_iff]
    exact ⟨by nlinarith only [he, sq_nonneg s], by nlinarith only [he, hτ, sq_nonneg (Fintype.card V : ℝ), sq_nonneg (s - (Fintype.card V : ℝ) / 4)],
      by nlinarith only [hτ, hδ, sq_nonneg s]⟩
  have hK1 := mul_le_mul_of_nonneg_left (le_max_left ((Fintype.card V : ℝ) / 2) M) (Nat.cast_nonneg U.card)
  have hK2 := mul_le_mul_of_nonneg_left (le_max_right ((Fintype.card V : ℝ) / 2) M) (Nat.cast_nonneg (cv P).card)
  have hUeq : (U.card : ℝ) ^ 2 / 2 + (cv P).card * (U.card / 2) = U.card * (Fintype.card V / 2) := by rw [← hcard]; ring
  have hKeq : (Fintype.card V : ℝ) * K = U.card * K + (cv P).card * K := by rw [← hcard]; ring
  dsimp only [K, k] at hK hineq hKeq; linarith only [hK, hK1, hK2, hineq, hUeq, hKeq]

private lemma dense_tri (n : ℕ) : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → n ^ 2 < 4 * G.edgeFinset.card →
    ∃ T, G.IsNClique 3 T ∧ 21 * G.edgeFinset.card ≤ 4 * n * ∑ x ∈ T, G.degree x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ hn he
    have he' : Fintype.card V ^ 2 < 4 * G.edgeFinset.card := hn ▸ he
    have hn₂ : 2 ≤ n := by
      have hc := G.card_edgeFinset_le_card_choose_two; by_contra! ht
      rw [Nat.choose_eq_zero_of_lt (hn.symm ▸ ht)] at hc; omega
    by_cases h : ∀ x, G.edgeFinset.card < Fintype.card V * G.degree x
    · haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      let τ : ℝ := 21 * (G.edgeFinset.card : ℝ) / (4 * Fintype.card V)
      have : 0 < Fintype.card V := by omega
      have hpos : 0 < 4 * (Fintype.card V : ℝ) := by positivity
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      by_contra! hbad
      refine pack_bound G (δ := G.minDegree) (τ := τ) (by exact_mod_cast he') (by rw [hv]; exact_mod_cast h v)
        (fun w => by exact_mod_cast G.minDegree_le_degree w) (by dsimp [τ]; rw [mul_comm, div_mul_cancel₀ _ hpos.ne']) fun T hT => ?_
      rw [le_div_iff₀ hpos, mul_comm, deg_sum]; exact_mod_cast (hn ▸ (hbad T hT).le)
    push Not at h; obtain ⟨x, hx⟩ := h
    let S : Set V := {x}ᶜ; let H := G.induce S; let k := Fintype.card S
    have hk : k + 1 = n := by
      have h1 : Fintype.card ({x} : Set V) = 1 := Fintype.card_unique
      dsimp [k, S]; rw [Fintype.card_compl_set, h1, hn]; omega
    have hk₁ : 0 < k := by omega
    have hd : H.edgeFinset.card + G.degree x = G.edgeFinset.card := by
      have hl := card_le_card (G.incidenceFinset_subset x); rw [G.card_incidenceFinset_eq_degree] at hl
      dsimp [H, S]; rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]; omega
    rw [hn] at hx
    have hrat : k * G.edgeFinset.card ≤ n * H.edgeFinset.card := by
      nlinarith only [hx, congrArg (n * ·) hd, congrArg (· * G.edgeFinset.card) hk]
    have hH : k ^ 2 < 4 * H.edgeFinset.card := by
      by_contra! hbad; nlinarith only [Nat.mul_le_mul_left n hbad, Nat.mul_le_mul_left 4 hrat,
        Nat.mul_lt_mul_of_pos_left he hk₁, Nat.mul_le_mul_left (k * n) (by omega : k ≤ n)]
    obtain ⟨T, hT, ht⟩ := ih k (by omega) H rfl hH
    let i : S ↪ V := Function.Embedding.subtype _
    refine ⟨T.map i, (isNClique_induce_iff (G := G) S T 3).1 hT, Nat.le_of_mul_le_mul_left ?_ hk₁⟩
    have hm : (∑ v ∈ T, H.degree v) ≤ ∑ v ∈ T.map i, G.degree v := by
      rw [sum_map]; refine sum_le_sum fun v _ => ?_
      have := congrArg Finset.card (G.map_neighborFinset_induce (s := S) v)
      rw [card_map, card_neighborFinset_eq_degree] at this; rw [this, ← card_neighborFinset_eq_degree]
      exact card_le_card inter_subset_left
    nlinarith only [Nat.mul_le_mul_left 21 hrat, Nat.mul_le_mul_left n ht, Nat.mul_le_mul_left (4 * k * n) hm]

end
end OMA.E1033

theorem OMA.solution : type_of% @Erdos1033.erdos_1033.variants.fan := fun n G _ hG => by
  obtain ⟨T, hT, h⟩ := OMA.E1033.dense_tri n G (Fintype.card_fin n) hG
  refine ⟨T, hT, ?_⟩; by_contra! hh
  nlinarith only [h, Nat.mul_lt_mul_of_pos_left hG (by decide : 0 < 21), Nat.mul_le_mul_left n hh.le]

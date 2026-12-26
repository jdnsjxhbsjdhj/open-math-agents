import OMAReductions.R_Erdos39_erdos_39_R2

/-!
# From counts of distinct differences at square indices to dyadic Sidon blocks

Only the scales with exponent n² are sampled. Count a positive difference once,
and only if it was absent from the preceding scales with 2i² > n².
The deficit from the number of pairs can be as large as the size of the sample
times a subexponential factor. No individual sample has to be Sidon.

A transversal of the new values leaves a sparse graph of unwanted pairs.
We also discard representatives of short differences, so that the ignored
scales cannot interfere. An independent set then gives exact uniqueness.
We divide it among the 2n+1 exponents from n² to (n+1)²-1, sharing a single
point to avoid rounding losses. Translation puts the pieces in their windows.
-/

namespace OMA.R_Erdos39_erdos_39_R2_H1_R2

open Finset

/-- A finite graph estimate. Orient each edge from the larger endpoint to the smaller.
Discard vertices with outdegree above twice the mean bound, then greedily select
the largest remaining vertex and remove its out-neighbours. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (E : Finset (ℕ × ℕ)) (d : ℕ),
    (∀ p ∈ E, p.2 < p.1) → E.card ≤ S.card * d →
    ∃ T ⊆ S, S.card ≤ 2 * (2 * d + 1) * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, (a, b) ∉ E

/-- A lower bound for the number of distinct new differences at square indices.
Only earlier indices strictly above the half-exponent cutoff enter the count. -/
def H2 : Prop :=
  ∃ L : ℕ → ℕ, (∀ n, 1 ≤ L n) ∧
    (∀ r ≥ 1, ∃ M, ∀ n ≥ M, L n ^ r ≤ 2 ^ (n ^ 2)) ∧
    ∀ N : ℕ, ∃ X : ℕ → Finset ℕ, ∀ n ≤ N,
      X n ⊆ range (2 ^ (n ^ 2)) ∧
      2 ^ (n ^ 2) ≤ ((X n).card * L n) ^ 2 ∧
      let P := ((X n).product (X n)).filter fun p => p.2 < p.1
      let old := ((range n).filter fun i => n ^ 2 < 2 * i ^ 2).biUnion fun i =>
        ((X i).product (X i)).image fun p => p.1 - p.2
      P.card ≤ ((P.image fun p => p.1 - p.2) \ old).card + (X n).card * L n

lemma greedy (E : Finset (ℕ × ℕ)) (d : ℕ) (hE : ∀ p ∈ E, p.2 < p.1)
    (S : Finset ℕ) (hd : ∀ a ∈ S, (E.filter fun p => p.1 = a).card ≤ d) :
    ∃ T ⊆ S, S.card ≤ (d + 1) * T.card ∧ ∀ a ∈ T, ∀ b ∈ T, (a, b) ∉ E := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let x := S.max' hs
      have hx : x ∈ S := S.max'_mem hs
      let D := insert x ((E.filter fun p => p.1 = x).image Prod.snd)
      have hD : D.card ≤ d + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (hd x hx)) _)
      have hxD : x ∈ D := mem_insert_self _ _
      have hlt : S \ D ⊂ S :=
        (ssubset_iff_of_subset sdiff_subset).mpr ⟨x, hx, fun h => (mem_sdiff.mp h).2 hxD⟩
      obtain ⟨T, ht, hc, hi⟩ := ih _ hlt fun a ha => hd a (mem_sdiff.mp ha).1
      have hts : T ⊆ S := ht.trans sdiff_subset
      have hxt : x ∉ T := fun h => (mem_sdiff.mp (ht h)).2 hxD
      refine ⟨insert x T, insert_subset hx hts, ?_, ?_⟩
      · rw [card_insert_of_notMem hxt, Nat.mul_add, Nat.mul_one]
        have := card_sdiff_add_card_inter S D
        have := (card_le_card (inter_subset_right (s₁ := S) (s₂ := D))).trans hD
        omega
      · intro a ha b hb hab
        have hba : b < a := hE _ hab
        rcases mem_insert.mp ha with rfl | ha
        · rcases mem_insert.mp hb with rfl | hb
          · exact lt_irrefl _ hba
          · exact (mem_sdiff.mp (ht hb)).2 (mem_insert_of_mem
              (mem_image.mpr ⟨(_, b), mem_filter.mpr ⟨hab, rfl⟩, rfl⟩))
        · rcases mem_insert.mp hb with rfl | hb
          · exact (not_lt_of_ge (S.le_max' a (hts ha))) hba
          · exact hi a ha b hb hab
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅, by simp⟩

/-- The graph subgoal is elementary and can be discharged independently. -/
lemma graph_bound : H1 := by
  intro S E d hE hsize
  let B := S.filter fun a => 2 * d < (E.filter fun p => p.1 = a).card
  have hB : B.card * (2 * d + 1) ≤ S.card * d := by
    calc
      _ = ∑ _a ∈ B, (2 * d + 1) := by simp
      _ ≤ ∑ a ∈ B, (E.filter fun p => p.1 = a).card :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2
      _ = (E.filter fun p => p.1 ∈ B).card := sum_card_fiberwise_eq_card_filter E B Prod.fst
      _ ≤ E.card := card_filter_le _ _
      _ ≤ _ := hsize
  have hb : 2 * B.card ≤ S.card := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right d h.le]
  have hhalf : S.card ≤ 2 * (S \ B).card := by
    have := card_sdiff_add_card_eq_card (show B ⊆ S from filter_subset _ _)
    omega
  obtain ⟨T, ht, hc, hi⟩ := greedy E (2 * d) hE (S \ B) (by
    intro a ha
    exact le_of_not_gt fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩))
  refine ⟨T, ht.trans sdiff_subset, ?_, hi⟩
  rw [Nat.mul_assoc]
  exact hhalf.trans (Nat.mul_le_mul_left 2 hc)

/-- Select one pair per new long difference. All other pairs form the edge set
to which the graph estimate applies. -/
lemma extract (hgraph : H1) (S old : Finset ℕ) (l : ℕ) (hl : 1 ≤ l)
    (hdef :
      let P := (S.product S).filter fun p => p.2 < p.1
      P.card ≤ ((P.image fun p => p.1 - p.2) \ old).card + S.card * l) :
    ∃ T ⊆ S, S.card ≤ 10 * l * T.card ∧
      (∀ a ∈ T, ∀ b ∈ T, b < a → S.card * l ≤ a - b ∧ a - b ∉ old) ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ u ∈ T, ∀ v ∈ T,
        b < a → v < u → a - b = u - v → a = u ∧ b = v := by
  let P := (S.product S).filter fun p => p.2 < p.1
  let f : ℕ × ℕ → ℕ := fun p => p.1 - p.2
  let R := P.image f \ old
  let D := R \ range (S.card * l)
  change P.card ≤ R.card + S.card * l at hdef
  have hsur : Set.SurjOn f (↑P) (↑D) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    exact ⟨p, hp, rfl⟩
  obtain ⟨A, ha, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsur
  have hsub : A ⊆ P := fun _ h => ha h
  have he : (P \ A).card ≤ S.card * (2 * l) := by
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 := card_sdiff_add_card_inter R (range (S.card * l))
    have h3 : (R ∩ range (S.card * l)).card ≤ S.card * l :=
      (card_le_card inter_subset_right).trans (card_range _).le
    have h4 : D.card = A.card := himg ▸ card_image_of_injOn hinj
    change D.card + _ = _ at h2
    rw [show S.card * (2 * l) = 2 * (S.card * l) by ring]
    omega
  obtain ⟨T, ht, hc, hi⟩ := hgraph S (P \ A) (2 * l)
    (fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2) he
  have good (a : ℕ) (h₁ : a ∈ T) (b : ℕ) (h₂ : b ∈ T) (h : b < a) : (a,b) ∈ A := by
    by_contra hn
    exact hi a h₁ b h₂ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ht h₁, ht h₂⟩, h⟩, hn⟩)
  refine ⟨T, ht, hc.trans (Nat.mul_le_mul_right _ (by omega)), ?_, ?_⟩
  · intro a ha' b hb h
    have hm : a - b ∈ D := himg ▸ mem_image_of_mem f (good a ha' b hb h)
    obtain ⟨hr, hn⟩ := mem_sdiff.mp hm
    exact ⟨le_of_not_gt (fun hlt => hn (mem_range.mpr hlt)), (mem_sdiff.mp hr).2⟩
  · intro a ha' b hb u hu v hv hba hvu h
    exact Prod.mk.inj (hinj (good a ha' b hb hba) (good u hu v hv hvu) h)

/-- Equal-sized pieces may share a pivot. Every ordered pair of distinct
points still determines the piece it belongs to. -/
lemma pieces (T : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    ∃ U : Fin k → Finset ℕ, (∀ i, U i ⊆ T) ∧ (∀ i, T.card ≤ k * (U i).card) ∧
      ∀ i j, ∀ a ∈ U i, ∀ b ∈ U i, a ∈ U j → b ∈ U j → b < a → i = j := by
  by_cases h : T.Nonempty
  · obtain ⟨x, hx⟩ := h
    let V := T.erase x
    let m := V.card / k
    have hle : Fintype.card (Fin k × Fin m) ≤ Fintype.card ↥V := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      exact Nat.mul_div_le _ _
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    let f (i : Fin k) (r : Fin m) : ℕ := (e (i, r)).val
    let U (i : Fin k) := insert x (univ.image (f i))
    have hf (i : Fin k) (r : Fin m) : f i r ≠ x ∧ f i r ∈ T :=
      mem_erase.mp (e (i, r)).property
    have uniq (i j : Fin k) (a : ℕ) (hi : a ∈ U i) (hj : a ∈ U j)
        (hne : a ≠ x) : i = j := by
      obtain ⟨r, _, hr⟩ := mem_image.mp ((mem_insert.mp hi).resolve_left hne)
      obtain ⟨s, _, hs⟩ := mem_image.mp ((mem_insert.mp hj).resolve_left hne)
      have he : e (i, r) = e (j, s) := Subtype.ext (hr.trans hs.symm)
      exact (Prod.mk.inj (e.injective he)).1
    refine ⟨U, ?_, ?_, ?_⟩
    · intro i
      apply insert_subset hx
      intro a ha
      obtain ⟨r, _, rfl⟩ := mem_image.mp ha
      exact (hf i r).2
    · intro i
      have hinj : Function.Injective (f i) := by
        intro r s hrs
        have he : e (i, r) = e (i, s) := Subtype.ext hrs
        exact (Prod.mk.inj (e.injective he)).2
      have hnot : x ∉ univ.image (f i) := by
        intro hmem
        obtain ⟨r, _, hr⟩ := mem_image.mp hmem
        exact (hf i r).1 hr
      dsimp only [U]
      rw [card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ,
        Fintype.card_fin]
      have hlt : V.card < k * (m + 1) := Nat.lt_mul_div_succ _ hk
      have hv : V.card = T.card - 1 := card_erase_of_mem hx
      omega
    · intro i j a ha b hb ha' hb' hba
      by_cases he : a = x
      · exact uniq i j b hb hb' (by omega)
      · exact uniq i j a ha ha' he
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨fun _ => ∅, by simp⟩

lemma sidon_of_unique (T : Finset ℕ)
    (hu : ∀ a ∈ T, ∀ b ∈ T, ∀ u ∈ T, ∀ v ∈ T,
      b < a → v < u → a - b = u - v → a = u ∧ b = v) :
    IsSidon (T : Set ℕ) := by
  intro a ha u hu' b hb v hv he
  rcases lt_trichotomy a u with h | h | h
  · have := hu u hu' a ha b hb v hv h (by omega) (by omega)
    omega
  · omega
  · have := hu a ha u hu' v hv b hb h (by omega) (by omega)
    omega

/-- All differences between different sampled sets are separated, even below
the half-exponent cutoff omitted from the counting condition. -/
lemma sampled (hgraph : H1) (hcount : H2) :
    ∃ L : ℕ → ℕ, (∀ n, 1 ≤ L n) ∧
      (∀ r ≥ 1, ∃ M, ∀ n ≥ M, L n ^ r ≤ 2 ^ (n ^ 2)) ∧
      ∀ N : ℕ, ∃ T : ℕ → Finset ℕ,
        (∀ n, T n ⊆ range (2 ^ (n ^ 2))) ∧
        (∀ n, IsSidon (T n : Set ℕ)) ∧
        (∀ n ≤ N, 2 ^ (n ^ 2) ≤ ((T n).card * (10 * L n ^ 2)) ^ 2) ∧
        ∀ i j, i < j → ∀ a ∈ T i, ∀ b ∈ T i, ∀ u ∈ T j, ∀ v ∈ T j,
          b < a → v < u → a - b ≠ u - v := by
  obtain ⟨L, hl, hsub, hw⟩ := hcount
  refine ⟨L, hl, hsub, fun N => ?_⟩
  obtain ⟨X, hx⟩ := hw N
  let old (n : ℕ) := ((range n).filter fun i => n ^ 2 < 2 * i ^ 2).biUnion fun i =>
    ((X i).product (X i)).image fun p => p.1 - p.2
  have aux (n : ℕ) : ∃ T ⊆ X n, T ⊆ range (2 ^ (n ^ 2)) ∧ IsSidon (T : Set ℕ) ∧
      (n ≤ N → 2 ^ (n ^ 2) ≤ (T.card * (10 * L n ^ 2)) ^ 2) ∧
      ∀ a ∈ T, ∀ b ∈ T, b < a → 2 ^ (n ^ 2) ≤ (a - b) ^ 2 ∧ a - b ∉ old n := by
    by_cases hn : n ≤ N
    · obtain ⟨hs, hc, hd⟩ := hx n hn
      obtain ⟨T, ht, hsize, hgood, hu⟩ := extract hgraph (X n) (old n) (L n) (hl n) hd
      refine ⟨T, ht, ht.trans hs, sidon_of_unique T hu, fun _ => ?_, ?_⟩
      · apply hc.trans
        apply Nat.pow_le_pow_left
        calc
          _ ≤ 10 * L n * T.card * L n := Nat.mul_le_mul_right _ hsize
          _ = _ := by ring
      · intro a ha b hb h
        obtain ⟨hm, ho⟩ := hgood a ha b hb h
        exact ⟨hc.trans (Nat.pow_le_pow_left hm 2), ho⟩
    · refine ⟨∅, empty_subset _, empty_subset _, sidon_of_unique _ (by simp), ?_, by simp⟩
      exact fun h => (hn h).elim
  choose T ht hs hu hc hg using aux
  refine ⟨T, hs, hu, hc, ?_⟩
  intro i j hij a ha b hb u hu' v hv _ hvu he
  obtain ⟨hlo, hnot⟩ := hg j u hu' v hv hvu
  rw [← he] at hlo hnot
  have hlt : a - b < 2 ^ (i ^ 2) :=
    (Nat.sub_le a b).trans_lt (mem_range.mp (hs i ha))
  have hwin : j ^ 2 < 2 * i ^ 2 := by
    have hh := hlo.trans_lt (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0))
    rw [← pow_mul, Nat.mul_comm (i ^ 2)] at hh
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  apply hnot
  exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hij, hwin⟩,
    mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ht i ha, ht i hb⟩, rfl⟩⟩

lemma loss_bound (L : ℕ → ℕ)
    (hl : ∀ r ≥ 1, ∃ M, ∀ n ≥ M, L n ^ r ≤ 2 ^ (n ^ 2)) :
    ∀ r ≥ 1, ∃ J, ∀ j ≥ J,
      (2 ^ (2 * Nat.sqrt j + 5) * L (Nat.sqrt j) ^ 2) ^ r ≤ 2 ^ j := by
  intro r hr
  obtain ⟨M, hm⟩ := hl (4 * r) (by omega)
  refine ⟨(max M (14 * r)) ^ 2, fun j hj => ?_⟩
  let n := Nat.sqrt j
  have hlow : max M (14 * r) ≤ n := Nat.le_sqrt'.mpr hj
  have hn := (le_max_right M (14 * r)).trans hlow
  have hsmall := hm n ((le_max_left M _).trans hlow)
  have hexp : (2 * n + 5) * (r * 2) ≤ n ^ 2 := by
    calc
      _ ≤ 7 * n * (r * 2) := Nat.mul_le_mul_right _ (by omega)
      _ = n * (14 * r) := by ring
      _ ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left n hn
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  change ((2 ^ (2 * n + 5) * L n ^ 2) ^ r) ^ 2 ≤ (2 ^ j) ^ 2
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
    show 2 * (r * 2) = 4 * r by ring, sq (2 ^ j)]
  have hnj : n ^ 2 ≤ j := Nat.sqrt_le' j
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hexp.trans hnj))
    (hsmall.trans (Nat.pow_le_pow_right (by decide) hnj))

lemma piece_bound (n j l t s : ℕ) (hj : j ≤ n ^ 2 + 2 * n)
    (hc : 2 ^ (n ^ 2) ≤ (t * (10 * l ^ 2)) ^ 2) (hs : t ≤ (2 * n + 1) * s) :
    2 ^ j ≤ s ^ 2 * (2 ^ (2 * n + 5) * l ^ 2) ^ 2 := by
  have hk : 2 * n + 1 ≤ 2 * 2 ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  calc
    2 ^ j ≤ 2 ^ (n ^ 2 + 2 * n) := Nat.pow_le_pow_right (by decide) hj
    _ = 2 ^ (n ^ 2) * (2 ^ n) ^ 2 := by rw [pow_add, Nat.mul_comm 2 n, pow_mul 2 n]
    _ ≤ (t * (10 * l ^ 2)) ^ 2 * (2 ^ n) ^ 2 := Nat.mul_le_mul_right _ hc
    _ = (t * (10 * l ^ 2) * 2 ^ n) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ (s * (2 ^ (2 * n + 5) * l ^ 2)) ^ 2 := by
      apply Nat.pow_le_pow_left
      have ht := hs.trans (Nat.mul_le_mul_right s hk)
      calc
        _ ≤ (2 * 2 ^ n * s) * (16 * l ^ 2) * 2 ^ n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul ht (Nat.mul_le_mul_right _ (by decide)))
        _ = _ := by rw [pow_add, Nat.mul_comm 2 n, pow_mul 2 n]; ring
    _ = _ := mul_pow _ _ _

lemma translate (S : Finset ℕ) (h : IsSidon (S : Set ℕ)) (d : ℕ) :
    IsSidon (S.image (fun a => d + a) : Set ℕ) := by
  intro a ha u hu b hb v hv he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
  rcases h x hx y hy z hz w hw (by omega) with h' | h' <;> omega

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R2.H1 := by
  intro hgraph hcount
  obtain ⟨L, hl, hsub, ht⟩ := sampled hgraph hcount
  let g (j : ℕ) := 2 ^ (2 * Nat.sqrt j + 5) * L (Nat.sqrt j) ^ 2
  have hpos (j : ℕ) : 1 ≤ g j := by
    have : 0 < L (Nat.sqrt j) := hl _
    dsimp only [g]
    exact Nat.succ_le_of_lt (by positivity)
  refine ⟨g, 0, hpos, loss_bound L hsub, fun N => ?_⟩
  obtain ⟨T, ht', hsid, hcard, hsep⟩ := ht N
  choose U hu hsize hpair using fun n => pieces (T n) (2 * n + 1) (by omega)
  have gap (j : ℕ) : j ≤ Nat.sqrt j ^ 2 + 2 * Nat.sqrt j := by
    simpa only [sq, two_mul, Nat.add_assoc] using Nat.sqrt_le_add j
  let idx (j : ℕ) : Fin (2 * Nat.sqrt j + 1) :=
    ⟨j - Nat.sqrt j ^ 2, by have := gap j; omega⟩
  let C (j : ℕ) := U (Nat.sqrt j) (idx j)
  have hct (j : ℕ) : C j ⊆ T (Nat.sqrt j) := hu _ _
  let B (j : ℕ) := (C j).image fun a => 2 ^ j + a
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro j a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have hx' : x < 2 ^ j := (mem_range.mp (ht' _ (hct j hx))).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le' j))
    rw [mem_Ico, pow_succ]
    omega
  · intro j
    refine translate (C j) ?_ (2 ^ j)
    intro a ha u hu' b hb v hv
    exact hsid _ a (hct j ha) u (hct j hu') b (hct j hb) v (hct j hv)
  · intro j _ hj
    have hb : (B j).card = (C j).card :=
      card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    rw [hb]
    exact piece_bound _ _ _ _ _ (gap j) (hcard _ ((Nat.sqrt_le_self j).trans hj))
      (hsize _ (idx j))
  · intro i j hij _ a ha b hb u hu' v hv hba hvu he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    have hxy : y < x := by omega
    have hzw : w < z := by omega
    have heq : x - y = z - w := by omega
    rcases (Nat.sqrt_le_sqrt hij.le).eq_or_lt with hn | hn
    · have same (m n : ℕ) (p : Fin (2 * m + 1)) (q : Fin (2 * n + 1)) (hmn : m = n)
          (hx' : x ∈ U m p) (hy' : y ∈ U m p) (hz' : z ∈ U n q) (hw' : w ∈ U n q) :
          p.val = q.val := by
        subst m
        obtain ⟨rfl, rfl⟩ :=
          OMA.R_Erdos39_erdos_39_R2.sidon_positive_difference_unique (T n) (hsid n)
            (hu n p hx') (hu n p hy') (hu n q hz') (hu n q hw') hxy hzw heq
        exact congrArg Fin.val (hpair n p q _ hx' _ hy' hz' hw' hxy)
      have hidx : i - Nat.sqrt i ^ 2 = j - Nat.sqrt j ^ 2 :=
        same _ _ (idx i) (idx j) hn hx hy hz hw
      have hi := Nat.sqrt_le' i
      rw [hn] at hidx hi
      omega
    · exact hsep _ _ hn _ (hct i hx) _ (hct i hy) _ (hct j hz) _ (hct j hw) hxy hzw heq

end OMA.R_Erdos39_erdos_39_R2_H1_R2

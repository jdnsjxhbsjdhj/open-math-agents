import OMAStatements.S_mo_513849

/-!
# Simultaneous transport on trees of color deletions

Credit: @jangsa
Source: https://mathoverflow.net/questions/513849

Use an alphabet of size j ≥ 4. A signature for a block I of colors is any
labeling with j^|I| labels such that equal labels exclude edges colored in I.
A move follows an edge in I and must also implement a specified derangement
of the signatures. Each edge of a rooted tree can request its own move.

If the density stays positive, maximizing density plus a small linear term
on [N,4N] makes the relative loss of *every* s-color deletion at most
η s/k for s ≤ k/2. The factor s/k lets us compose moves with a common set
of successful roots even for trees of growing size and overlapping blocks.
One example is a tree with k edges each requesting a single color.

H1 is proved below. H2 asks for a finite obstruction to simultaneous
transport. The old ternary reductions are not assumed.
-/

namespace OMA.R_mo_513849_R3
open Finset Filter OMA.S_mo_513849
open scoped Topology

/-- Edge a joins parent p a to node a+1. Each relation has a Hall
deficit bounded by d a. The loss on the entire tree is at most their sum. -/
def H1 : Prop :=
  ∀ (n t : ℕ) (p d : ℕ → ℕ) (R : ℕ → Fin n → Fin n → Prop),
    (∀ a < t, p a ≤ a) →
    (∀ a < t, ∀ A B : Finset (Fin n), (∀ x ∈ A, ∀ y ∈ B, ¬ R a x y) →
      A.card + B.card ≤ n + d a) →
    ∃ g : ℕ → Equiv.Perm (Fin n), g 0 = 1 ∧ ∃ S : Finset (Fin n),
      n ≤ S.card + ∑ a ∈ range t, d a ∧
      ∀ x ∈ S, ∀ a < t, R a (g (p a) x) (g (a+1) x)

/-- Find a tree whose prescribed moves cannot all be carried out on
a common large set of roots by permutations of the vertices. The sum
of the block sizes counts repeated colors with multiplicity. -/
def H2 : Prop :=
  ∃ j : ℕ, 4 ≤ j ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ,
    ∀ k n : ℕ, K ≤ k → δ ≤ (n : ℝ) / (j : ℝ)^k →
    ∀ c : Fin n → Fin n → Fin k,
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin j, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    ∃ (t : ℕ) (p : ℕ → ℕ) (I : ℕ → Finset (Fin k))
      (f : ∀ a : ℕ, Fin n → Fin (j ^ (I a).card))
      (σ : ∀ a : ℕ, Equiv.Perm (Fin (j ^ (I a).card))),
      (∑ a ∈ range t, (I a).card) ≤ k ∧
      (∀ a < t, p a ≤ a ∧ 2 * (I a).card ≤ k ∧
        (∀ x y, x ≠ y → f a x = f a y → c x y ∉ I a) ∧ ∀ z, σ a z ≠ z) ∧
      ∀ g : ℕ → Equiv.Perm (Fin n), g 0 = 1 → ∀ S : Finset (Fin n),
        (∀ x ∈ S, ∀ a < t, f a (g (a+1) x) = σ a (f a (g (p a) x)) ∧
          c (g (p a) x) (g (a+1) x) ∈ I a) →
        (S.card : ℝ) + η * n < n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-513849.R2.H2.R1.H3.lean
-- Defect Hall argument by @pankajarm.
theorem matching (n d : ℕ) (R : Fin n → Fin n → Prop)
    (h : ∀ A B : Finset (Fin n), (∀ x ∈ A, ∀ y ∈ B, ¬ R x y) →
      A.card + B.card ≤ n + d) :
    ∃ S : Finset (Fin n), n ≤ S.card + d ∧ ∃ g : ↥S ↪ Fin n, ∀ x : ↥S, R x (g x) := by
  classical
  -- Adjoin d new right vertices, each adjacent to every left vertex.
  let T (x : Fin n) : Finset (Fin n ⊕ Fin d) :=
    univ.filter (Sum.elim (R x) (fun _ => True))
  have hall : ∀ A : Finset (Fin n), A.card ≤ (A.biUnion T).card := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let B := univ.filter (fun y : Fin n => Sum.inl y ∉ A.biUnion T)
    have emptyRect : ∀ x ∈ A, ∀ y ∈ B, ¬ R x y := by
      intro x hx y hy hxy
      exact (mem_filter.mp hy).2 (mem_biUnion.mpr
        ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩)
    -- Every missing neighbor is an original vertex in B.
    have hsub : (A.biUnion T)ᶜ ⊆ B.image (Sum.inl : Fin n → Fin n ⊕ Fin d) := by
      intro y hy
      cases y with
      | inl y => exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, mem_compl.mp hy⟩, rfl⟩
      | inr y => exact False.elim ((mem_compl.mp hy) (mem_biUnion.mpr
          ⟨a, ha, mem_filter.mpr ⟨mem_univ _, trivial⟩⟩))
    have hmissing := (card_le_card hsub).trans card_image_le
    have htotal := card_add_card_compl (A.biUnion T)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at htotal
    have hbound := h A B emptyRect
    omega
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  -- Discard only the left vertices whose match is new.
  let S := univ.filter (fun x => ∃ y, f x = Sum.inl y)
  refine ⟨S, ?_, ?_⟩
  · have hsub : Sᶜ.image f ⊆ univ.image (Sum.inr : Fin d → Fin n ⊕ Fin d) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      cases he : f x with
      | inl y => exact False.elim ((mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, y, he⟩))
      | inr y => exact mem_image.mpr ⟨y, mem_univ _, rfl⟩
    have hmissing := (card_le_card hsub).trans card_image_le
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at hmissing
    have htotal := card_add_card_compl S
    rw [Fintype.card_fin] at htotal
    omega
  · have hs : ∀ x : ↥S, ∃ y, f x = Sum.inl y := fun x => (mem_filter.mp x.property).2
    choose g hg using hs
    have inj : Function.Injective g := by
      intro x y he
      exact Subtype.ext (hf ((hg x).trans ((congrArg Sum.inl he).trans (hg y).symm)))
    refine ⟨⟨g, inj⟩, ?_⟩
    intro x
    have hrel := (mem_filter.mp (hmem x)).2
    rw [hg x] at hrel
    exact hrel

/-- Extend each new matching to a permutation, then pull its successful
domain back through its parent. Only the new edge's deficit is charged. -/
theorem tree_transport : H1 := by
  classical
  intro n t p d R
  induction t with
  | zero =>
    intro _ _
    exact ⟨fun _ => 1, rfl, univ, by simp, by simp⟩
  | succ t ih =>
    intro hp hr
    obtain ⟨g, hg, S, hs, good⟩ := ih
      (fun a ha => hp a (by omega)) (fun a ha => hr a (by omega))
    obtain ⟨T, ht, u, hu⟩ := matching n (d t) (R t) (hr t (by omega))
    obtain ⟨v, hv⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥T => x.val)
      (fun x => u x) Subtype.val_injective u.injective
    let U := T.image (g (p t)).symm
    let G := Function.update g (t+1) ((g (p t)).trans v)
    have old (a : ℕ) (ha : a ≤ t) : G a = g a :=
      Function.update_of_ne (by omega : a ≠ t+1) _ _
    refine ⟨G, (old 0 (by omega)).trans hg, S ∩ U, ?_, ?_⟩
    · have size : U.card = T.card := card_image_of_injective _ (g (p t)).symm.injective
      have total := card_union_add_card_inter S U
      have bound := card_le_univ (S ∪ U)
      rw [Fintype.card_fin] at bound
      rw [sum_range_succ]
      omega
    · intro x hx a ha
      obtain ⟨xs, xu⟩ := mem_inter.mp hx
      rw [old (p a) ((hp a ha).trans (by omega))]
      by_cases e : a = t
      · subst a
        have xt : g (p t) x ∈ T := by
          obtain ⟨y, hy, rfl⟩ := mem_image.mp xu
          simpa using hy
        simp only [G, Function.update_self, Equiv.trans_apply]
        rw [show v (g (p t) x) = u ⟨_, xt⟩ from hv ⟨_, xt⟩]
        exact hu ⟨_, xt⟩
      · rw [old (a+1) (by omega)]
        exact good x xs a (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-513849.R2.H2.R1.H2.lean
-- Empty rectangle argument by @pankajarm.
private theorem rectangle {k n t m : ℕ} (c : Fin n → Fin n → Fin k) (I : Finset (Fin k))
    (hsym : ∀ x y, c x y = c y x)
    (hbound : ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) → S.card ≤ m)
    (f : Fin n → Fin t) (hf : ∀ x y, x ≠ y → f x = f y → c x y ∉ I)
    (σ : Equiv.Perm (Fin t)) (hσ : ∀ j, σ j ≠ j)
    (A B : Finset (Fin n))
    (hrect : ∀ x ∈ A, ∀ y ∈ B, ¬ (f y = σ (f x) ∧ c x y ∈ I)) :
    A.card + B.card ≤ t * m := by
  let U (j : Fin t) := A.filter (fun x => f x = j)
  let V (j : Fin t) := B.filter (fun x => f x = j)
  have hpair (j : Fin t) : (U j).card + (V (σ j)).card ≤ m := by
    have hdis : Disjoint (U j) (V (σ j)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact hσ j ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
    rw [← card_union_of_disjoint hdis]
    apply hbound
    intro x hx y hy hxy
    simp only [U, V, mem_union, mem_filter] at hx hy
    rcases hx with ⟨hxA, hx⟩ | ⟨hxB, hx⟩ <;> rcases hy with ⟨hyA, hy⟩ | ⟨hyB, hy⟩
    · exact hf x y hxy (hx.trans hy.symm)
    · exact fun h => hrect x hxA y hyB ⟨by rw [hx, hy], h⟩
    · rw [hsym x y]
      exact fun h => hrect y hyA x hxB ⟨by rw [hx, hy], h⟩
    · exact hf x y hxy (hx.trans hy.symm)
  have ha : A.card = ∑ j, (U j).card :=
    card_eq_sum_card_fiberwise (f := f) (t := univ) (fun x _ => mem_univ (f x))
  have hb : B.card = ∑ j, (V j).card :=
    card_eq_sum_card_fiberwise (f := f) (t := univ) (fun x _ => mem_univ (f x))
  calc
    A.card + B.card = ∑ j, ((U j).card + (V (σ j)).card) := by
      rw [ha, hb, sum_add_distrib, Equiv.sum_comp σ (fun j => (V j).card)]
    _ ≤ ∑ _j : Fin t, m := sum_le_sum (fun j _ => hpair j)
    _ = t * m := by simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-513849.R1.lean
-- Attainment and restriction by @gearashi, with a variable alphabet.
private theorem bound {j k n : ℕ} (h : Good j k n) : n ≤ j ^ k := by
  obtain ⟨c, _, _, proper⟩ := h
  choose f hf using proper
  have injective : Function.Injective (fun (v : Fin n) (i : Fin k) => f i v) := by
    intro x y eq
    by_contra ne
    exact hf (c x y) x y ne rfl (congrFun eq (c x y))
  simpa using Fintype.card_le_of_injective _ injective

private theorem bounded (j k : ℕ) : BddAbove {n | Good j k n} :=
  ⟨j^k, fun _ h => bound h⟩

private theorem attained (j k : ℕ) : Good j k (F j k) := by
  have zero : Good j k 0 :=
    ⟨(fun x => Fin.elim0 x), (fun x => Fin.elim0 x), (fun _ x => Fin.elim0 x),
      fun _ => ⟨Fin.elim0, fun x => Fin.elim0 x⟩⟩
  exact Nat.sSup_mem ⟨0, zero⟩ (bounded j k)

private theorem restrict_colors {j k n : ℕ} (c : Fin n → Fin n → Fin k)
    (symm : ∀ x y, c x y = c y x)
    (tri : ∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i))
    (proper : ∀ i, ∃ f : Fin n → Fin j, ∀ x y, x ≠ y → c x y = i → f x ≠ f y)
    (I : Finset (Fin k)) (S : Finset (Fin n)) (room : I.card < k)
    (avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) : Good j (k - I.card) S.card := by
  classical
  let vertices : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let colors : ↥(Iᶜ) ≃ Fin (k-I.card) := Fintype.equivFinOfCardEq (by simp)
  let recolor (i : Fin k) : Fin (k-I.card) :=
    if hi : i ∈ I then ⟨0, by omega⟩ else colors ⟨i, mem_compl.mpr hi⟩
  have distinct {x y : Fin S.card} (hne : x ≠ y) :
      (vertices x : Fin n) ≠ vertices y := fun he => hne (vertices.injective (Subtype.ext he))
  have original {x y : Fin S.card} (hne : x ≠ y) {i : Fin (k-I.card)}
      (h : recolor (c (vertices x) (vertices y)) = i) :
      c (vertices x) (vertices y) = (colors.symm i).1 := by
    subst i
    simp [recolor, avoid _ (vertices x).2 _ (vertices y).2 (distinct hne)]
  refine ⟨fun x y => recolor (c (vertices x) (vertices y)), ?_, ?_, ?_⟩
  · exact fun x y => congrArg recolor (symm _ _)
  · rintro i x y z xy yz xz ⟨hxy, hyz, hxz⟩
    exact tri _ _ _ _ (distinct xy) (distinct yz) (distinct xz)
      ⟨original xy hxy, original yz hyz, original xz hxz⟩
  · intro i
    obtain ⟨f, hf⟩ := proper (colors.symm i).1
    exact ⟨fun x => f (vertices x), fun x y ne h => hf _ _ (distinct ne) (original ne h)⟩


private theorem step (j : ℕ) (k : ℕ) : F j (k+2) ≤ j * F j (k+1) := by
  classical
  obtain ⟨c, hs, ht, hp⟩ := attained j (k+2)
  let i : Fin (k+2) := 0
  obtain ⟨f, hf⟩ := hp i
  have each (z : Fin j) : (univ.filter (fun x => f x = z)).card ≤ F j (k+1) := by
    let S := univ.filter (fun x => f x = z)
    have avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ ({i} : Finset _) := by
      intro x hx y hy ne h
      exact hf _ _ ne (by simpa using h) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    apply le_csSup (bounded j (k+1))
    simpa [S] using restrict_colors c hs ht hp {i} S (by simp) avoid
  calc
    F j (k+2) = ∑ z : Fin j, (univ.filter (fun x => f x = z)).card := by
      simpa using card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp [Set.MapsTo])
    _ ≤ ∑ _z : Fin j, F j (k+1) := sum_le_sum fun z _ => each z
    _ = j * F j (k+1) := by simp

private theorem density_antitone (j : ℕ) (hj : 0 < j) :
    Antitone (fun k : ℕ => (F j (k+1) : ℝ) / (j : ℝ)^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : (F j (k+2) : ℝ) ≤ (j : ℝ) * (F j (k+1) : ℝ) := by exact_mod_cast step j k
  change (F j (k+2) : ℝ) / (j : ℝ)^(k+1+1) ≤ (F j (k+1) : ℝ) / (j : ℝ)^(k+1)
  rw [pow_succ (j : ℝ) (k+1), mul_comm ((j : ℝ)^(k+1)) _, ← div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0 < (j : ℝ))).2 (by linarith)) (by positivity)

/-- Maximizing the tilted density at a sufficiently late scale. The same
k works for every s up to k/2, including s = 1. -/
private theorem select_scale (D : ℕ → ℝ) {L η : ℝ} (hl : 0 < L) (he : 0 < η)
    (lim : Tendsto D atTop (𝓝 L)) (low : ∀ i : ℕ, 1 ≤ i → L ≤ D i) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ 0 < k ∧ L ≤ D k ∧
      ∀ s : ℕ, 2 * s ≤ k → (k : ℝ) * (D (k-s) - D k) ≤ s * (η * D k) := by
  have pos : 0 < η * L := mul_pos he hl
  obtain ⟨M, hM⟩ := eventually_atTop.1 (lim.eventually
    (gt_mem_nhds (show L < L + η * L / 2 by linarith)))
  let N := M + K + 1
  have hn : 0 < N := by unfold N; omega
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  let score (i : ℕ) := (4 * (N : ℝ)) * D i + i * (η * L)
  have right : 4 * N ∈ Icc N (4 * N) := mem_Icc.mpr (by omega)
  obtain ⟨k, hk, best⟩ := exists_max_image _ score ⟨_, right⟩
  obtain ⟨nk, kn⟩ := mem_Icc.mp hk
  have late : 2 * N ≤ k := by
    have near : D k < L + η * L / 2 := hM k (by unfold N at nk; omega)
    have far := low (4 * N) (by omega)
    have h := best _ right
    dsimp only [score] at h
    push_cast at h
    by_contra! early
    have hk' : (k : ℝ) < 2 * N := by exact_mod_cast early
    nlinarith only [h, mul_lt_mul_of_pos_left near hn',
      mul_le_mul_of_nonneg_left far hn'.le, mul_lt_mul_of_pos_right hk' pos]
  have hlow := low k (by omega)
  refine ⟨k, by unfold N at nk; omega, by omega, hlow, ?_⟩
  intro s hs
  have h := best (k-s) (mem_Icc.mpr (by omega))
  dsimp only [score] at h
  rw [Nat.cast_sub (by omega : s ≤ k)] at h
  have kn' : (k : ℝ) ≤ 4 * N := by exact_mod_cast kn
  by_cases hdiff : D (k-s) ≤ D k
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdiff)).trans
      (mul_nonneg (by positivity) (mul_nonneg he.le (hl.le.trans hlow)))
  calc
    _ ≤ (4 * (N : ℝ)) * (D (k-s) - D k) :=
      mul_le_mul_of_nonneg_right kn' (by linarith)
    _ ≤ s * (η * L) := by linarith
    _ ≤ s * (η * D k) := by gcongr

/-- Convert the control on density into a bound on the integral matching
deficit. The old and new densities are compared over the same denominator. -/
private theorem deficit_bound {j k s : ℕ} (hj : 0 < j) (hs : s ≤ k)
    {η : ℝ} (he : 0 < η)
    (gap : (k : ℝ) * ((F j (k-s) : ℝ) / (j : ℝ)^(k-s) -
      (F j k : ℝ) / (j : ℝ)^k) ≤ s * (η * ((F j k : ℝ) / (j : ℝ)^k))) :
    (k : ℝ) * ((↑(j^s * F j (k-s) - F j k : ℕ)) : ℝ) ≤ s * (η * (F j k : ℝ)) := by
  by_cases le : F j k ≤ j^s * F j (k-s)
  · rw [Nat.cast_sub le, Nat.cast_mul, Nat.cast_pow]
    have align : (F j (k-s) : ℝ) / (j : ℝ)^(k-s) =
        (j : ℝ)^s * (F j (k-s) : ℝ) / (j : ℝ)^k := by
      have pow : (j : ℝ)^k = (j : ℝ)^s * (j : ℝ)^(k-s) := by
        rw [← pow_add, Nat.add_sub_of_le hs]
      rw [pow]
      field_simp
    rw [align, ← sub_div, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc] at gap
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < (j : ℝ)^k)).mp gap
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le), Nat.cast_zero, mul_zero]
    positivity

private theorem total_deficit {t k n : ℕ} (hk : 0 < k) {η : ℝ} (he : 0 < η)
    (d s : ℕ → ℕ) (cost : (∑ a ∈ range t, s a) ≤ k)
    (each : ∀ a < t, (k : ℝ) * d a ≤ s a * (η * n)) :
    ((∑ a ∈ range t, d a : ℕ) : ℝ) ≤ η * n := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by positivity)
  push_cast
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ range t, (s a : ℝ) * (η * n) :=
      sum_le_sum fun a ha => each a (mem_range.mp ha)
    _ = (∑ a ∈ range t, (s a : ℝ)) * (η * n) := by rw [sum_mul]
    _ ≤ k * (η * n) := mul_le_mul_of_nonneg_right (by exact_mod_cast cost) (by positivity)

theorem main : H1 → H2 → type_of% @OMA.S_mo_513849.main := by
  intro transport obstruction
  obtain ⟨j, hj4, bad⟩ := obstruction
  have hj : 0 < j := by omega
  refine ⟨j, hj, ?_⟩
  let D (k : ℕ) := (F j k : ℝ) / (j : ℝ)^k
  let L := ⨅ i : ℕ, D (i+1)
  have nn (i : ℕ) : 0 ≤ D (i+1) := by unfold D; positivity
  have bdd : BddBelow (Set.range fun i : ℕ => D (i+1)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact nn i⟩
  have lim : Tendsto D atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf (density_antitone j hj) bdd)
  have low (i : ℕ) (hi : 1 ≤ i) : L ≤ D i := by
    simpa only [Nat.sub_add_cancel hi] using
      (ciInf_le bdd (i-1) : L ≤ D (i-1+1))
  suffices hz : L = 0 by rw [hz] at lim; exact lim
  by_contra hn
  have hl : 0 < L := lt_of_le_of_ne (le_ciInf nn) (Ne.symm hn)
  obtain ⟨η, he, K, test⟩ := bad L hl
  obtain ⟨k, large, hk, dense, gap⟩ := select_scale D hl he lim low K
  let n := F j k
  obtain ⟨c, hs, ht, hp⟩ := attained j k
  obtain ⟨t, p, I, f, σ, cost, valid, fails⟩ := test k n large dense c hs ht hp
  let s (a : ℕ) := (I a).card
  let d (a : ℕ) := j ^ s a * F j (k - s a) - n
  let R (a : ℕ) (x y : Fin n) := f a y = σ a (f a x) ∧ c x y ∈ I a
  have rect (a : ℕ) (ha : a < t) (A B : Finset (Fin n))
      (h : ∀ x ∈ A, ∀ y ∈ B, ¬ R a x y) : A.card + B.card ≤ n + d a := by
    obtain ⟨_, half, hf, hσ⟩ := valid a ha
    have small (U : Finset (Fin n))
        (avoid : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → c x y ∉ I a) :
        U.card ≤ F j (k - (I a).card) :=
      le_csSup (bounded j _) (restrict_colors c hs ht hp (I a) U (by omega) avoid)
    have hrect := rectangle c (I a) hs small (f a) hf (σ a) hσ A B h
    exact hrect.trans (by unfold d s; omega)
  obtain ⟨g, hg, S, size, success⟩ :=
    transport n t p d R (fun a ha => (valid a ha).1) rect
  have loss : ((∑ a ∈ range t, d a : ℕ) : ℝ) ≤ η * n := by
    apply total_deficit hk he d s cost
    intro a ha
    have half : 2 * s a ≤ k := (valid a ha).2.1
    exact deficit_bound hj (by omega : s a ≤ k) he (gap (s a) half)
  have size' : (n : ℝ) ≤ S.card + ((∑ a ∈ range t, d a : ℕ) : ℝ) := by
    exact_mod_cast size
  exact (fails g hg S success).not_ge (size'.trans (by gcongr))

/-- Only the finite tree obstruction is needed. -/
theorem of_obstruction : H2 → type_of% @OMA.S_mo_513849.main :=
  main tree_transport

end OMA.R_mo_513849_R3

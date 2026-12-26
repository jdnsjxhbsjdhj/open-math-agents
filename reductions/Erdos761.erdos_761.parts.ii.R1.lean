import FormalConjectures.ErdosProblems.«761»

-- Reduction Erdos761.erdos_761.parts.ii.R1 of Erdős Problem 761 — ii
-- Credit: @Ethant35

/-!
# An edge-load criterion for the cochromatic version of Erdős–Neumann-Lara
Author: Ethan

H1 is entirely undirected. Represent each edge by one ordered pair, and
select a family of edge sets such that every vertex colouring leaves all
edges of some member monochromatic. Different components of that member
may use different colours. The constraint is a separate weighted budget
at each edge. There is no bound on the total number of members, on degrees
of vertices, or on the number of times a vertex is used.

H2 is an orientation-counting problem with no chromatic hypothesis.
Its binomial expression is the Sauer–Shelah bound: a shattered edge set
for acyclic orientations must be a forest, since a cycle can be directed
cyclically. The maximum with one handles the empty edge set.

Below, a direct counting proof of a local lemma finds one orientation
simultaneously cyclic on every member. The factor 2/3 in H1 arises by
retaining at least 3/4 of the complete bit assignments per exposed edge.

Related work: Cinna Davis uses an asymmetric local lemma for dense induced
subgraphs and a maximum-degree hypothesis, in
https://itsdavis.com/solved-conjectures/docs/erdos-neumann-lara-research/.
Here dependencies are charged only to common edges.
-/

universe u

namespace OMA.R_Erdos761_erdos_761_parts_ii_R1


open Finset Erdos761

def H1 : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let V := Fin n
    (m : ℕ∞) ≤ G.cochromaticNumber →
    ∃ (E : Finset (V × V)) (F : Finset (Finset (V × V))),
      (∀ a b, G.Adj a b ↔ (a,b) ∈ E ∨ (b,a) ∈ E) ∧
      (∀ a b, (a,b) ∈ E → (b,a) ∉ E) ∧
      (∀ B ∈ F, B.Nonempty ∧ B ⊆ E) ∧
      (∀ c : V → Fin k, ∃ B ∈ F, ∀ e ∈ B, c e.1 = c e.2) ∧
      (∀ e : V × V,
        (∑ B ∈ F, if e ∈ B then
          (↑(∑ j ∈ range (max 1 ((B.image Prod.fst ∪ B.image Prod.snd).card)),
            Nat.choose B.card j) : ℝ) * (2/3 : ℝ)^B.card else 0) ≤ 1/3)

def H2 : Prop :=
  ∀ (n : ℕ) (B : Finset (Fin n × Fin n)),
    let V := Fin n
    ∃ bad : Finset (B → Bool),
      bad.card ≤ (∑ j ∈ range (max 1 ((B.image Prod.fst ∪ B.image Prod.snd).card)),
        Nat.choose B.card j) ∧
      ∀ y : B → Bool, y ∉ bad → ∃ v : V,
        Relation.TransGen (fun a b : V => ∃ e : B,
          (y e = true ∧ e.val = (a,b)) ∨ (y e = false ∧ e.val = (b,a))) v v

section Counting

variable {X : Type u} [DecidableEq X]
  {F : Finset (Finset X)} {bad : ∀ B : Finset X, Finset (B → Bool)}
  {good : Finset X → Finset (X → Bool)}
  (hg : ∀ S f, f ∈ good S ↔ ∀ B ∈ F, B ⊆ S → (fun x : B => f x.val) ∉ bad B)

include hg

/-- Erase the bits of a forbidden pattern, and record the pattern separately.
All assignments on its support can then be inserted freely. -/
lemma erase_bits {S B : Finset X} {e : X} (he : e ∈ B) :
    ((good (S.erase e)).filter (fun f => (fun x : B => f x.val) ∈ bad B)).card * 2^B.card ≤
      (good (S \ B)).card * (bad B).card := by
  let replace := fun p : (X → Bool) × (B → Bool) =>
    ((fun x : X => if hx : x ∈ B then p.2 ⟨x, hx⟩ else p.1 x),
      (fun x : B => p.1 x.val))
  let T := (good (S.erase e)).filter (fun f => (fun x : B => f x.val) ∈ bad B)
  have hinj : Function.Injective replace := by
    rintro ⟨f,b⟩ ⟨g,c⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Prod.ext
    · funext x
      by_cases hx : x ∈ B
      · exact congrFun h2 ⟨x,hx⟩
      · simpa [replace,hx] using congrFun h1 x
    · funext x
      simpa [replace,x.property] using congrFun h1 x.val
  have hle : (T ×ˢ (univ : Finset (B → Bool))).card ≤
      (good (S \ B) ×ˢ bad B).card := by
    apply card_le_card_of_injOn replace _ hinj.injOn
    rintro ⟨f,b⟩ hx
    obtain ⟨hf, hf'⟩ := mem_filter.mp (mem_product.mp hx).1
    refine mem_product.mpr ⟨(hg _ _).mpr ?_, hf'⟩
    intro C hC hcs
    have hsub : C ⊆ S.erase e := by
      intro x hx
      obtain ⟨hxs, hxb⟩ := mem_sdiff.mp (hcs hx)
      exact mem_erase.mpr ⟨by rintro rfl; exact hxb he, hxs⟩
    have heq : (fun x : C => (replace (f,b)).1 x.val) = (fun x : C => f x.val) := by
      funext x
      have hn := (mem_sdiff.mp (hcs x.property)).2
      simp only [replace, dif_neg hn]
    rw [heq]
    exact (hg _ _).mp hf C hC hsub
  simpa only [T, card_product, card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_bool] using hle


lemma forbidden_bound {S B : Finset X} {e : X} (he : e ∈ B) (hB : B ⊆ S)
    (ih : ∀ U : Finset X, U ⊆ S.erase e →
      (3/4 : ℝ)^U.card * (good (S.erase e \ U)).card ≤ (good (S.erase e)).card) :
    (↑((good (S.erase e)).filter (fun f => (fun x : B => f x.val) ∈ bad B)).card : ℝ) ≤
      ((bad B).card * (2/3 : ℝ)^B.card) * (3/4 * (good (S.erase e)).card) := by
  let T := (good (S.erase e)).filter (fun f => (fun x : B => f x.val) ∈ bad B)
  have herase : S.erase e \ B.erase e = S \ B := by
    ext x
    simp only [mem_sdiff, mem_erase]
    by_cases h : x = e
    · subst x
      simp [he]
    · simp [h]
  have hprev := ih _ (erase_subset_erase e hB)
  rw [herase] at hprev
  have hprob : (3/4 : ℝ)^B.card * (good (S \ B)).card ≤ 3/4 * (good (S.erase e)).card := by
    rw [← card_erase_add_one he, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hprev (by norm_num)
  have hbits : (T.card : ℝ) * 2^B.card ≤ (good (S \ B)).card * ((bad B).card : ℝ) := by
    exact_mod_cast erase_bits hg (S := S) he
  have hid : (2:ℝ)^B.card * (3/4 : ℝ)^B.card * (2/3 : ℝ)^B.card = 1 := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  calc
    (T.card : ℝ) = T.card * 2^B.card * (3/4 : ℝ)^B.card * (2/3 : ℝ)^B.card := by
      rw [mul_assoc, mul_assoc, ← mul_assoc ((2 : ℝ)^B.card), hid, mul_one]
    _ ≤ ((good (S \ B)).card * ((bad B).card : ℝ)) * (3/4 : ℝ)^B.card * (2/3 : ℝ)^B.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbits (by positivity)) (by positivity)
    _ = ((bad B).card * (2/3 : ℝ)^B.card) * ((3/4 : ℝ)^B.card * (good (S \ B)).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprob (by positivity)

variable (hload : ∀ e : X, (∑ B ∈ F,
    if e ∈ B then (↑(bad B).card : ℝ) * (2/3 : ℝ)^B.card else 0) ≤ 1/3)

include hload

lemma expose_one {S : Finset X} (e : X)
    (ih : ∀ U : Finset X, U ⊆ S.erase e →
      (3/4 : ℝ)^U.card * (good (S.erase e \ U)).card ≤ (good (S.erase e)).card) :
    (3/4 : ℝ) * (good (S.erase e)).card ≤ (good S).card := by
  classical
  let A := good (S.erase e)
  let loss := fun B : Finset X =>
    if e ∈ B ∧ B ⊆ S then A.filter (fun f => (fun x : B => f x.val) ∈ bad B) else ∅
  let w := fun B : Finset X =>
    if e ∈ B then (↑(bad B).card : ℝ) * (2/3 : ℝ)^B.card else 0
  have hs : A ⊆ good S ∪ F.biUnion loss := by
    intro f hf
    by_cases hgood : f ∈ good S
    · exact mem_union_left _ hgood
    rw [hg] at hgood
    push Not at hgood
    obtain ⟨B, hBF, hB, hbad⟩ := hgood
    have heB : e ∈ B := by
      by_contra h
      exact (hg _ _).mp hf B hBF
        (fun x hx => mem_erase.mpr ⟨by rintro rfl; contradiction, hB hx⟩) hbad
    refine mem_union_right _ (mem_biUnion.mpr ⟨B, hBF, ?_⟩)
    rw [show loss B = A.filter (fun f => (fun x : B => f x.val) ∈ bad B)
      from if_pos ⟨heB, hB⟩]
    exact mem_filter.mpr ⟨hf, hbad⟩
  have htot : (A.card : ℝ) ≤ (good S).card + ∑ B ∈ F, ((loss B).card : ℝ) := by
    have hnat := (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le (s := F) (t := loss)) _))
    exact_mod_cast hnat
  have hloss : (∑ B ∈ F, ((loss B).card : ℝ)) ≤ (1/3) * (3/4 * (A.card : ℝ)) := by
    calc
      _ ≤ ∑ B ∈ F, w B * (3/4 * (A.card : ℝ)) := by
        apply sum_le_sum
        intro B _
        by_cases hb : e ∈ B ∧ B ⊆ S
        · simp only [loss, w, if_pos hb, if_pos hb.1]
          exact forbidden_bound hg hb.1 hb.2 ih
        · simp only [loss, if_neg hb, card_empty, Nat.cast_zero]
          unfold w
          split <;> positivity
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hload e) (by positivity)
  change (3/4 : ℝ) * A.card ≤ _
  linarith


lemma retention (S : Finset X) : ∀ U : Finset X, U ⊆ S →
    (3/4 : ℝ)^U.card * (good (S \ U)).card ≤ (good S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro U hU
    rcases U.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    have hsub := ih _ (erase_ssubset (hU he))
    have hprev := hsub _ (erase_subset_erase e hU)
    have heq : S.erase e \ U.erase e = S \ U := by
      ext x
      simp only [mem_sdiff, mem_erase]
      by_cases h : x = e
      · subst x
        simp [he]
      · simp [h]
    rw [heq] at hprev
    rw [← card_erase_add_one he, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num : (0 : ℝ) ≤ 3/4)).trans
      (expose_one hg hload e hsub)

omit hg in
/-- A local avoidance lemma for patterns in a finite binary cube. -/
lemma avoid_patterns [Fintype X] (hne : ∀ B ∈ F, B.Nonempty) :
    ∃ f : X → Bool, ∀ B ∈ F, (fun x : B => f x.val) ∉ bad B := by
  classical
  let T := fun S : Finset X => (univ : Finset (X → Bool)).filter
    (fun f => ∀ B ∈ F, B ⊆ S → (fun x : B => f x.val) ∉ bad B)
  have ht : ∀ S f, f ∈ T S ↔ ∀ B ∈ F, B ⊆ S → (fun x : B => f x.val) ∉ bad B := by
    intro S f
    simp only [T, mem_filter, mem_univ, true_and]
  have hz : (T ∅).Nonempty := by
    refine ⟨fun _ => false, (ht _ _).mpr ?_⟩
    intro B hB hb
    obtain ⟨x, hx⟩ := hne B hB
    exact (notMem_empty x (hb hx)).elim
  have hpos : 0 < ((T ∅).card : ℝ) := by exact_mod_cast card_pos.mpr hz
  have hall := retention ht hload univ univ (Subset.refl _)
  rw [sdiff_self] at hall
  have hp : (0 : ℝ) < (T univ).card := lt_of_lt_of_le (by positivity) hall
  obtain ⟨f, hf⟩ := card_pos.mp (show 0 < (T univ).card by exact_mod_cast hp)
  exact ⟨f, fun B hB => (ht _ _).mp hf B hB (subset_univ _)⟩

end Counting


lemma monochromatic_path {V : Type u} {k : ℕ} {D : Digraph V} {c : V → Fin k}
    {P : V → V → Prop} (h : ∀ a b, P a b → c a = c b ∧ D.Adj a b)
    {a b : V} (hp : Relation.TransGen P a b) :
    c a = c b ∧ Relation.TransGen
      (fun x y => c x = c a ∧ c y = c a ∧ D.Adj x y) a b := by
  induction hp with
  | single hxy =>
    obtain ⟨he, hD⟩ := h _ _ hxy
    exact ⟨he, .single ⟨rfl, he.symm, hD⟩⟩
  | tail _ hxy ih =>
    obtain ⟨he, hD⟩ := h _ _ hxy
    exact ⟨ih.1.trans he, ih.2.tail ⟨ih.1.symm, (ih.1.trans he).symm, hD⟩⟩

lemma full_subgraph {V : Type u} {k : ℕ} {G : SimpleGraph V} (D : Digraph V)
    (hD : D.IsOrientation G)
    (h : ∀ c : V → Fin k, ∃ v : V, Relation.TransGen
      (fun x y => c x = c v ∧ c y = c v ∧ D.Adj x y) v v) :
    ∃ H : G.Subgraph, (k : ℕ∞) ≤ dichromaticNumber H.coe := by
  let H : G.Subgraph := ⊤
  let f : V → H.verts := fun v => ⟨v, trivial⟩
  let D' : Digraph H.verts := ⟨fun a b => D.Adj a.val b.val⟩
  have hd : D'.IsOrientation H.coe := by
    constructor
    · intro a b hab
      exact SimpleGraph.Subgraph.top_adj.mpr (hD.1 _ _ hab)
    · intro a b hab
      exact hD.2 _ _ (SimpleGraph.Subgraph.top_adj.mp hab)
  refine ⟨H, le_iInf₂ ?_⟩
  intro t ht
  rw [ENat.natCast_le_natCast]
  by_contra! htk
  obtain ⟨col, hcol⟩ := ht D' hd
  let c : V → Fin k := fun v => Fin.castLE htk.le (col (f v))
  obtain ⟨v, hv⟩ := h c
  apply hcol (col (f v)) (f v)
  refine Relation.TransGen.lift (p := fun a b => col a = col (f v) ∧
    col b = col (f v) ∧ D'.Adj a b) f ?_ v v hv
  intro x y hxy
  exact ⟨Fin.castLE_injective htk.le hxy.1, Fin.castLE_injective htk.le hxy.2.1, hxy.2.2⟩

lemma realize_bits {V : Type u} {G : SimpleGraph V} {E : Finset (V × V)}
    (hE : ∀ a b, G.Adj a b ↔ (a,b) ∈ E ∨ (b,a) ∈ E)
    (huniq : ∀ a b, (a,b) ∈ E → (b,a) ∉ E)
    (f : V × V → Bool) :
    ∃ D : Digraph V, D.IsOrientation G ∧ ∀ a b,
      ((a,b) ∈ E ∧ f (a,b) = true) ∨ ((b,a) ∈ E ∧ f (b,a) = false) → D.Adj a b := by
  let D : Digraph V := ⟨fun a b =>
    ((a,b) ∈ E ∧ f (a,b) = true) ∨ ((b,a) ∈ E ∧ f (b,a) = false)⟩
  refine ⟨D, ⟨?_, ?_⟩, fun _ _ h => h⟩
  · intro a b hab
    exact (hE _ _).mpr (hab.imp And.left And.left)
  · intro a b hab
    rcases (hE _ _).mp hab with h | h
    · have h' := huniq a b h
      cases he : f (a,b) <;> simp [D, h, h', he]
    · have h' := huniq b a h
      cases he : f (b,a) <;> simp [D, h, h', he]


lemma orient_small : H1 → H2 → ∀ k : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (m : ℕ∞) ≤ G.cochromaticNumber → ∃ D : Digraph (Fin n), D.IsOrientation G ∧
      ∀ c : Fin n → Fin k, ∃ v : Fin n, Relation.TransGen
        (fun x y => c x = c v ∧ c y = c v ∧ D.Adj x y) v v := by
  classical
  intro h1 h2 k
  obtain ⟨m, hm⟩ := h1 k
  refine ⟨m, ?_⟩
  intro n G hG
  obtain ⟨E, F, hE, huniq, hF, hcover, hcap⟩ := hm n G hG
  choose bad hsize hcycle using h2 n
  have hload : ∀ e : Fin n × Fin n, (∑ B ∈ F,
      if e ∈ B then (↑(bad B).card : ℝ) * (2/3 : ℝ)^B.card else 0) ≤ 1/3 := by
    intro e
    refine le_trans ?_ (hcap e)
    apply sum_le_sum
    intro B _
    by_cases he : e ∈ B
    · rw [if_pos he, if_pos he]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize B) (by positivity)
    · simp only [if_neg he, le_refl]
  obtain ⟨f, hf⟩ := avoid_patterns hload (fun B hB => (hF B hB).1)
  obtain ⟨D, hD, hd⟩ := realize_bits hE huniq f
  refine ⟨D, hD, ?_⟩
  intro c
  obtain ⟨B, hB, hc⟩ := hcover c
  obtain ⟨v, hv⟩ := hcycle B _ (hf B hB)
  refine ⟨v, (monochromatic_path (c := c) (D := D) ?_ hv).2⟩
  rintro a b ⟨e, h⟩
  have he := (hF B hB).2 e.property
  have hcol := hc _ e.property
  rcases h with ⟨hbit, heq⟩ | ⟨hbit, heq⟩
  · change f e.val = true at hbit
    rw [heq] at he hbit hcol
    exact ⟨hcol, hd a b (Or.inl ⟨he, hbit⟩)⟩
  · change f e.val = false at hbit
    rw [heq] at he hbit hcol
    exact ⟨hcol.symm, hd a b (Or.inr ⟨he, hbit⟩)⟩


lemma cochromatic_relabel {V : Type u} {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n) :
    G.cochromaticNumber ≤ (G.comap e.symm).cochromaticNumber := by
  let G' := G.comap e.symm
  unfold SimpleGraph.cochromaticNumber
  apply le_iInf₂
  intro k hk
  obtain ⟨c, hc⟩ := hk
  apply iInf₂_le k
  refine ⟨fun v => c (e v), ?_⟩
  intro i
  let f : {v : V | c (e v) = i} → {w : Fin n | c w = i} := fun v => ⟨e v.val, v.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (e.injective (congrArg Subtype.val hxy))
  have ha (x y : {v : V | c (e v) = i}) :
      (G.induce {v | c (e v) = i}).Adj x y ↔
        (G'.induce {w | c w = i}).Adj (f x) (f y) := by
    simp [G', f]
  rcases hc i with hem | hcomp
  · left
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [ha]
    change G'.induce {w | c w = i} = ⊥ at hem
    rw [hem, SimpleGraph.bot_adj, SimpleGraph.bot_adj]
  · right
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [ha]
    change G'.induce {w | c w = i} = ⊤ at hcomp
    rw [hcomp, SimpleGraph.top_adj, SimpleGraph.top_adj, hf.ne_iff]

theorem main : H1 → H2 → type_of% @Erdos761.erdos_761.parts.ii := by
  intro h1 h2 k
  obtain ⟨m, hm⟩ := orient_small h1 h2 k
  refine ⟨m, ?_⟩
  intro V _ G hG
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  obtain ⟨D, hd, hcycle⟩ := hm _ (G.comap e.symm) (hG.trans (cochromatic_relabel G e))
  let R : Digraph V := ⟨fun x y => D.Adj (e x) (e y)⟩
  have hR : R.IsOrientation G := by
    constructor
    · intro a b hab
      simpa using hd.1 (e a) (e b) hab
    · intro a b hab
      exact hd.2 (e a) (e b) (by simpa using hab)
  apply full_subgraph R hR
  intro c
  obtain ⟨v, hv⟩ := hcycle (fun x => c (e.symm x))
  refine ⟨e.symm v, Relation.TransGen.lift (p := fun a b => c a = c (e.symm v) ∧
    c b = c (e.symm v) ∧ R.Adj a b) e.symm ?_ v v hv⟩
  intro a b hab
  exact ⟨hab.1, hab.2.1, by simpa [R] using hab.2.2⟩

end OMA.R_Erdos761_erdos_761_parts_ii_R1

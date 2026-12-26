import OMAStatements.S_arxiv_2101_03537

-- Reduction arxiv-2101.03537.R3 of Pure pairs. VII. Homogeneous submatrices in 0/1-matrices with a forbidden submatrix
-- Credit: @SirMacke
-- Proved here, both in ordered blocks with components interleaved in any order:
-- * the linear bound whenever `H` or its bicomplement is an ordered star forest;
-- * the sparse embedding for every forest `H` in a rectangle without `t` disjoint small vertex sets
--   that contain cycles (four-cycles are enough when `H` has no five-vertex path).
-- Left open, in the sparse form and given such a family of `t` disjoint cycles: forests of stars and
-- double stars (H1), and forests with a five-vertex path (H2).

-- The star-forest argument and the disjoint-cycle criterion follow two notes on this problem:
-- uses note #2428725
-- uses note #2428916

namespace OMA.R_arxiv_2101_03537_R3
open Finset OMA.S_arxiv_2101_03537

/-- Sparse embedding for forests whose components are stars and double stars, at least one of
them a double star, inside a rectangle with `t` vertex-disjoint four-cycles. Without such a family
the conclusion is proved below (`sparse_small`), and star forests are settled completely. -/
def H1 : Prop := ∀ (a b : ℕ) (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    (∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = true ∧ H i j' = true ∧ H i' j = true) →
    (∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = false ∧ H i j' = false ∧ H i' j = false) →
    ¬ ((∃ i₁ i₂ i₃ j₁ j₂, i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ j₁ ≠ j₂ ∧
          H i₁ j₁ = true ∧ H i₂ j₁ = true ∧ H i₂ j₂ = true ∧ H i₃ j₂ = true) ∨
       (∃ j₁ j₂ j₃ i₁ i₂, j₁ ≠ j₂ ∧ j₂ ≠ j₃ ∧ j₁ ≠ j₃ ∧ i₁ ≠ i₂ ∧
          H i₁ j₁ = true ∧ H i₁ j₂ = true ∧ H i₂ j₂ = true ∧ H i₂ j₃ = true)) →
    ∃ K L : ℕ, 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        ¬ Contains G (bicomplement H) →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        (∃ (p : Fin t × Bool → Fin m) (q : Fin t × Bool → Fin n), p.Injective ∧ q.Injective ∧
          (∀ x, p x ∈ S) ∧ (∀ x, q x ∈ T) ∧ ∀ i u v, G (p (i, u)) (q (i, v)) = true) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false

/-- Sparse embedding for forests containing a path on five vertices (centred on either side),
inside a rectangle with `t` disjoint vertex sets of size at most `a + b`, each containing a cycle.
Without such a family the conclusion is proved below (`sparse_forest`). -/
def H2 : Prop := ∀ (a b : ℕ) (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    (∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = false ∧ H i j' = false ∧ H i' j = false) →
    ((∃ i₁ i₂ i₃ j₁ j₂, i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ j₁ ≠ j₂ ∧
          H i₁ j₁ = true ∧ H i₂ j₁ = true ∧ H i₂ j₂ = true ∧ H i₃ j₂ = true) ∨
       (∃ j₁ j₂ j₃ i₁ i₂, j₁ ≠ j₂ ∧ j₂ ≠ j₃ ∧ j₁ ≠ j₃ ∧ i₁ ≠ i₂ ∧
          H i₁ j₁ = true ∧ H i₁ j₂ = true ∧ H i₂ j₂ = true ∧ H i₂ j₃ = true)) →
    ∃ K L : ℕ, 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        ¬ Contains G (bicomplement H) →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        (∃ Z : Fin t → Finset (Fin m ⊕ Fin n), (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
          ∀ i, (Z i).card ≤ a + b ∧ Z i ⊆ S.disjSum T ∧
            ¬ ((underlyingGraph G).induce (Z i : Set (Fin m ⊕ Fin n))).IsAcyclic) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2101.03537.R2.lean (@bravehon8690)
lemma blocks (a m w : ℕ) (h : a*w ≤ m) :
    ∃ R : Fin a → Finset (Fin m), (∀ i, (R i).card = w) ∧
      ∀ i j, i < j → ∀ x ∈ R i, ∀ y ∈ R j, x < y := by
  let f (i : Fin a) (k : Fin w) : Fin m :=
    ⟨i.val*w+k.val, by
      have := Nat.mul_le_mul_right w i.isLt
      rw [Nat.succ_mul] at this
      omega⟩
  refine ⟨fun i => univ.image (f i), fun i => ?_, ?_⟩
  · have hf : Function.Injective (f i) := by
      intro k l he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  · intro i j hij x hx y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    have hh := Nat.mul_le_mul_right w (show i.val+1 ≤ j.val from hij)
    rw [Nat.succ_mul] at hh
    change i.val*w+k.val < j.val*w+l.val
    omega

lemma dense_rows {b m n K t : ℕ} (G : Bigraph m n) (ht : 0 < t) (hk : 1 ≤ K)
    (dense : ∀ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
      t ≤ S.card → t ≤ T.card →
      ∃ i ∈ S, T.card ≤ K * (T.filter fun j => G i j = c).card)
    (a : ℕ) (H : Bigraph a b) (R : Fin a → Finset (Fin m))
    (C : Fin b → Finset (Fin n))
    (hr : ∀ i, b*t < (R i).card) (hc : ∀ j, K^a*t ≤ (C j).card) :
    ∃ (f : Fin a → Fin m) (g : Fin b → Fin n),
      (∀ i, f i ∈ R i) ∧ (∀ j, g j ∈ C j) ∧ ∀ i j, G (f i) (g j) = H i j := by
  classical
  induction a generalizing C with
  | zero =>
    have hh : ∀ j, (C j).Nonempty := by
      intro j
      apply card_pos.mp
      simpa using lt_of_lt_of_le (by simpa using ht : 0 < K^0*t) (hc j)
    choose g hg using hh
    exact ⟨Fin.elim0,g,fun i => Fin.elim0 i,hg,fun i => Fin.elim0 i⟩
  | succ a ih =>
    let B (j : Fin b) := (R 0).filter fun i =>
      K * ((C j).filter fun l => G i l = H 0 j).card < (C j).card
    have hct (j : Fin b) : t ≤ (C j).card :=
      le_trans (Nat.le_mul_of_pos_left t (by positivity)) (hc j)
    have hb (j : Fin b) : (B j).card ≤ t := by
      by_contra! he
      obtain ⟨i,hi,hi'⟩ := dense (B j) (C j) (H 0 j) he.le (hct j)
      exact (not_lt_of_ge hi') (mem_filter.mp hi).2
    have hu : (univ.biUnion B).card ≤ b*t := by
      calc
        _ ≤ ∑ j : Fin b, (B j).card := card_biUnion_le
        _ ≤ ∑ _j : Fin b, t := sum_le_sum fun j _ => hb j
        _ = _ := by simp
    obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_lt (hr 0))
    let D (j : Fin b) := (C j).filter fun l => G x l = H 0 j
    have hd (j : Fin b) : K^a*t ≤ (D j).card := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
      rw [← mul_assoc, ← pow_succ']
      apply (hc j).trans
      by_contra! hh
      exact hout (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hh⟩⟩)
    obtain ⟨f,g,hf,hg,he⟩ := ih (fun i => H i.succ) (fun i => R i.succ) D
      (fun i => hr i.succ) hd
    refine ⟨Fin.cons x f,g,?_,fun j => (mem_filter.mp (hg j)).1,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ k => simpa using hf k
    · intro i j
      cases i using Fin.cases with
      | zero => simpa using (mem_filter.mp (hg j)).2
      | succ k => simpa using he k j
lemma extract {a b m n : ℕ} (G : Bigraph m n) (H : Bigraph a b)
    (avoid : ¬ Contains G H) (K t : ℕ) (ht : 0 < t) (hk : 1 ≤ K)
    (hm : a*((b+1)*t) ≤ m) (hn : b*(K^a*t) ≤ n) :
    ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
      t ≤ S.card ∧ t ≤ T.card ∧ ∀ i ∈ S,
        K * (T.filter fun j => G i j = c).card < T.card := by
  classical
  by_contra! bad
  obtain ⟨R,hR,hR'⟩ := blocks _ _ _ hm
  obtain ⟨C,hC,hC'⟩ := blocks _ _ _ hn
  obtain ⟨f,g,hf,hg,he⟩ := dense_rows G ht hk bad a H R C
    (fun i => by rw [hR, add_mul, one_mul]; omega) (fun j => (hC j).ge)
  exact avoid ⟨f,g,fun i j h => hR' i j h _ (hf i) _ (hf j),
    fun i j h => hC' i j h _ (hg i) _ (hg j),he⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2101.03537.R2.H1.lean (proof of the step R2.H1)
/-- One-sided degree cleanup. -/
lemma clean (m n K : ℕ) (G : Bigraph m n)
    (S : Finset (Fin m)) (T : Finset (Fin n)) (_hK : 2 ≤ K)
    (rows : ∀ i ∈ S, (2*K) * (T.filter fun j => G i j = true).card < T.card) :
    ∃ V : Finset (Fin n), V ⊆ T ∧ T.card ≤ 2*V.card ∧
      (∀ i ∈ S, K * (V.filter fun j => G i j = true).card ≤ V.card) ∧
      (∀ j ∈ V, K * (S.filter fun i => G i j = true).card ≤ S.card) := by
  let r := fun i => (T.filter fun j => G i j = true).card
  let c := fun j => (S.filter fun i => G i j = true).card
  let V := T.filter fun j => K * c j ≤ S.card
  let D := T.filter fun j => ¬ K * c j ≤ S.card
  have sub : V ⊆ T := filter_subset _ _
  have eq : (∑ j ∈ T, c j) = ∑ i ∈ S, r i := by
    simp only [c,r,card_filter]
    rw [sum_comm]
  have half : T.card ≤ 2 * V.card := by
    have part : V.card + D.card = T.card :=
      card_filter_add_card_filter_not (fun j => K * c j ≤ S.card)
    by_contra! h
    have pos : D.Nonempty := card_pos.mp (by omega)
    have impossible : D.card * (2*S.card) < S.card * T.card := calc
      _ = ∑ _j ∈ D, 2*S.card := by simp
      _ < ∑ j ∈ D, 2*K * c j := by
        refine sum_lt_sum_of_nonempty pos fun j hj => ?_
        have hj' : ¬ K*c j ≤ S.card := (mem_filter.mp hj).2
        rw [mul_assoc]
        omega
      _ ≤ ∑ j ∈ T, 2*K * c j := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ i ∈ S, 2*K * r i := by rw [← mul_sum,eq,mul_sum]
      _ ≤ ∑ _i ∈ S, T.card := sum_le_sum fun i hi => (rows i hi).le
      _ = _ := by simp
    have le := Nat.mul_le_mul_left S.card (show T.card ≤ 2*D.card by omega)
    nlinarith only [le,impossible]
  refine ⟨V,sub,half,?_,fun j hj => (mem_filter.mp hj).2⟩
  intro i hi
  have h := card_le_card (filter_subset_filter (fun j => G i j = true) sub)
  have u := (Nat.mul_le_mul_left (2*K) h).trans (rows i hi).le
  rw [mul_assoc] at u
  omega

/-- Transversal embedding of a forest all of whose components are stars or double stars.
Components are placed one at a time and their neighbours are deleted from the unused blocks. -/
lemma dstar_embed {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) (w0 : W) (c : V → Bool) (t : ℕ)
    (D : V → ℕ) (B0 : V → Finset W)
    (hc : ∀ u v, H.Adj u v → c u ≠ c v)
    (hsame : ∀ u v, c u = c v → ∀ x ∈ B0 u, ∀ y ∈ B0 v, ¬ G.Adj x y)
    (hdeg : ∀ u v, ∀ x ∈ B0 u, ∃ N : Finset W, N.card ≤ D v ∧ ∀ y ∈ B0 v, G.Adj x y → y ∈ N)
    (hpair : ∀ u v, H.Adj u v → ∀ X ⊆ B0 u, ∀ Y ⊆ B0 v, t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (h5 : ∀ u v w x y, H.Adj u v → H.Adj v w → H.Adj w x → H.Adj x y →
      u ≠ w → v ≠ x → w ≠ y → False)
    (h4 : ∀ z z' l l', H.Adj z z' → H.Adj z l → H.Adj z' l' → z ≠ l' → z' ≠ l →
      ∀ x ∈ B0 z, ∀ y ∈ B0 z', ∀ p ∈ B0 l, ∀ q ∈ B0 l',
        G.Adj x y → G.Adj y q → G.Adj x p → G.Adj p q → False) :
    ∀ (k : ℕ) (P : Finset V) (B : V → Finset W), P.card = k →
      (∀ u ∈ P, ∀ v, H.Adj u v → v ∈ P) → (∀ v, B v ⊆ B0 v) →
      (∀ v ∈ P, Fintype.card V * t + P.card * D v < (B v).card) →
      ∃ f : V → W, (∀ v ∈ P, f v ∈ B v) ∧
        ∀ u ∈ P, ∀ v ∈ P, (G.Adj (f u) (f v) ↔ H.Adj u v) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P B hk hcl hB hsize
  rcases P.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · exact ⟨fun _ => w0, by simp, by simp⟩
  -- one component `Q`, embedded by `g`
  obtain ⟨Q, g, hQP, hQne, hsep, hgB, hQQ⟩ : ∃ (Q : Finset V) (g : V → W), Q ⊆ P ∧ Q.Nonempty ∧
      (∀ u ∈ P \ Q, ∀ v ∈ Q, ¬ H.Adj u v) ∧ (∀ v ∈ Q, g v ∈ B v) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, (G.Adj (g u) (g v) ↔ H.Adj u v) := by
    by_cases hiso : ∀ w, ¬ H.Adj v0 w
    · obtain ⟨x, hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hsize v0 hv0))
      refine ⟨{v0}, fun _ => x, by simpa using hv0, ⟨v0, by simp⟩, ?_, by simpa using hx, ?_⟩
      · intro u _ v hv h
        rw [mem_singleton.mp hv] at h
        exact hiso u h.symm
      · intro u hu v hv
        rw [mem_singleton.mp hu, mem_singleton.mp hv]
        simp
    push Not at hiso
    obtain ⟨w, hw⟩ := hiso
    -- the central edge
    obtain ⟨z, z', hz, hzz, hl, hl'⟩ : ∃ z z', z ∈ P ∧ H.Adj z z' ∧
        (∀ l, H.Adj z l → l ≠ z' → ∀ y, H.Adj l y → y = z) ∧
        (∀ l, H.Adj z' l → l ≠ z → ∀ y, H.Adj l y → y = z') := by
      by_cases hp : ∃ u z z' u', z ∈ P ∧ H.Adj u z ∧ H.Adj z z' ∧ H.Adj z' u' ∧ u ≠ z' ∧ u' ≠ z
      · obtain ⟨u, z, z', u', hz, h1, h2, h3, h6, h7⟩ := hp
        refine ⟨z, z', hz, h2, fun l hl hne y hy => ?_, fun l hl hne y hy => ?_⟩
        · by_contra hyz
          exact h5 y l z z' u' hy.symm hl.symm h2 h3 hyz hne (Ne.symm h7)
        · by_contra hyz
          exact h5 y l z' z u hy.symm hl.symm h2.symm h1.symm hyz hne (Ne.symm h6)
      · refine ⟨v0, w, hv0, hw, fun l hl hne y hy => ?_, fun l hl hne y hy => ?_⟩
        · by_contra hyz
          exact hp ⟨y, l, v0, w, hcl _ hv0 _ hl, hy.symm, hl.symm, hw, hyz, Ne.symm hne⟩
        · by_contra hyz
          exact hp ⟨y, l, w, v0, hcl _ (hcl _ hv0 _ hw) _ hl, hy.symm, hl.symm, hw.symm,
            hyz, Ne.symm hne⟩
    have hz' : z' ∈ P := hcl _ hz _ hzz
    have hVt : ∀ J : Finset V, ∀ a, a ∉ J → J.card * t + t ≤ Fintype.card V * t := by
      intro J a ha
      rw [← Nat.succ_mul]
      apply Nat.mul_le_mul_right
      have h := card_le_univ (insert a J)
      rwa [card_insert_of_notMem ha] at h
    -- most vertices of a centre block see all the leaf blocks
    have good : ∀ s ∈ P, ∀ s', ∃ X ⊆ B s, t ≤ X.card ∧
        ∀ x ∈ X, ∀ l, H.Adj s l → l ≠ s' → ∃ y ∈ B l, G.Adj x y := by
      intro s hs s'
      let J : Finset V := univ.filter fun l => H.Adj s l ∧ l ≠ s'
      have hsJ : s ∉ J := by simp [J]
      let bad (l : V) : Finset W := (B s).filter fun x => ∀ y ∈ B l, ¬ G.Adj x y
      have hbad : ∀ l ∈ J, (bad l).card ≤ t := by
        intro l hl
        have hl := (mem_filter.mp hl).2.1
        by_contra! hh
        obtain ⟨x, hx, y, hy, hxy⟩ := hpair s l hl (bad l)
          ((filter_subset _ _).trans (hB s)) (B l) (hB l) hh.le
          (by have h1 := hsize l (hcl _ hs _ hl); have h2 := hVt J s hsJ; omega)
        exact (mem_filter.mp hx).2 y hy hxy
      have h1 : (J.biUnion bad).card ≤ J.card * t := card_biUnion_le_card_mul _ _ _ hbad
      refine ⟨B s \ J.biUnion bad, sdiff_subset, ?_, ?_⟩
      · have h2 := le_card_sdiff (J.biUnion bad) (B s)
        have h3 := hsize s hs
        have h4 := hVt J s hsJ
        omega
      · intro x hx l hl hne
        obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
        by_contra! hno
        exact hx' (mem_biUnion.mpr ⟨l, by simp [J, hl, hne], mem_filter.mpr ⟨hx, hno⟩⟩)
    obtain ⟨X, hX, hXt, hXl⟩ := good z hz z'
    obtain ⟨Y, hY, hYt, hYl⟩ := good z' hz' z
    obtain ⟨x, hx, y, hy, hxy⟩ := hpair z z' hzz X (hX.trans (hB z)) Y (hY.trans (hB z')) hXt hYt
    have hp : ∀ l, ∃ p, H.Adj z l → l ≠ z' → p ∈ B l ∧ G.Adj x p := by
      intro l
      by_cases h : H.Adj z l ∧ l ≠ z'
      · obtain ⟨p, hp, h'⟩ := hXl x hx l h.1 h.2
        exact ⟨p, fun _ _ => ⟨hp, h'⟩⟩
      · exact ⟨w0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have hq : ∀ l, ∃ q, H.Adj z' l → l ≠ z → q ∈ B l ∧ G.Adj y q := by
      intro l
      by_cases h : H.Adj z' l ∧ l ≠ z
      · obtain ⟨p, hp, h'⟩ := hYl y hy l h.1 h.2
        exact ⟨p, fun _ _ => ⟨hp, h'⟩⟩
      · exact ⟨w0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose p hp using hp
    choose q hq using hq
    let g (v : V) : W := if v = z then x else if v = z' then y else if H.Adj z v then p v else q v
    have gz : g z = x := by simp [g]
    have gz' : g z' = y := by simp [g, hzz.ne']
    have gl (l : V) (h : H.Adj z l) (h' : l ≠ z') : g l = p l := by simp [g, h, h', h.ne']
    have gl' (l : V) (h : H.Adj z' l) (h' : l ≠ z) : g l = q l := by
      have h1 : ¬ H.Adj z l := fun e => hzz.ne' (hl l e h.ne' z' h.symm)
      simp [g, h', h1, h.ne']
    let Q : Finset V := univ.filter fun v => H.Adj z v ∨ H.Adj z' v
    have hQ (v : V) : v ∈ Q ↔ H.Adj z v ∨ H.Adj z' v := by simp [Q]
    -- the four kinds of vertices of the component
    have kinds : ∀ v ∈ Q, v = z ∨ v = z' ∨ (H.Adj z v ∧ v ≠ z') ∨ (H.Adj z' v ∧ v ≠ z) := by
      intro v hv
      rcases (hQ v).1 hv with h | h
      · by_cases e : v = z'
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl ⟨h, e⟩))
      · by_cases e : v = z
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inr ⟨h, e⟩))
    have hgB : ∀ v ∈ Q, g v ∈ B v := by
      intro v hv
      rcases kinds v hv with rfl | rfl | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [gz]; exact hX hx
      · rw [gz']; exact hY hy
      · rw [gl v h h']; exact (hp v h h').1
      · rw [gl' v h h']; exact (hq v h h').1
    refine ⟨Q, g, ?_, ⟨z, (hQ z).2 (Or.inr hzz.symm)⟩, ?_, hgB, ?_⟩
    · intro v hv
      rcases (hQ v).1 hv with h | h
      · exact hcl _ hz _ h
      · exact hcl _ hz' _ h
    · intro u hu v hv huv
      apply (mem_sdiff.mp hu).2
      rw [hQ]
      rcases kinds v hv with rfl | rfl | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl huv.symm
      · exact Or.inr huv.symm
      · rw [hl v h h' u huv.symm]; exact Or.inr hzz.symm
      · rw [hl' v h h' u huv.symm]; exact Or.inl hzz
    · -- adjacency is exact on the component
      have cross : ∀ l l', H.Adj z l → l ≠ z' → H.Adj z' l' → l' ≠ z →
          ¬ G.Adj (p l) (q l') ∧ ¬ H.Adj l l' := by
        intro l l' h1 h2 h3 h4'
        refine ⟨fun e => ?_, fun e => h4' (hl l h1 h2 l' e)⟩
        exact h4 z z' l l' hzz h1 h3 (Ne.symm h4') (Ne.symm h2) x (hB _ (hX hx)) y (hB _ (hY hy))
          _ (hB _ (hp l h1 h2).1) _ (hB _ (hq l' h3 h4').1) hxy (hq l' h3 h4').2
          (hp l h1 h2).2 e
      have bcol : ∀ {r s s' : V}, H.Adj r s → H.Adj r s' → c s = c s' := by
        intro r s s' h1 h2
        have h1 := hc _ _ h1
        have h2 := hc _ _ h2
        revert h1 h2
        cases c r <;> cases c s <;> cases c s' <;> simp
      have same : ∀ u ∈ Q, ∀ v ∈ Q, c u = c v → (G.Adj (g u) (g v) ↔ H.Adj u v) :=
        fun u hu v hv hs => iff_of_false
          (hsame u v hs _ (hB u (hgB u hu)) _ (hB v (hgB v hv))) fun h => hc u v h hs
      intro u hu v hv
      rcases kinds u hu with rfl | rfl | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        rcases kinds v hv with rfl | rfl | ⟨k, k'⟩ | ⟨k, k'⟩
      · exact same _ hu _ hv rfl
      · rw [gz, gz']; exact iff_of_true hxy hzz
      · rw [gz, gl v k k']; exact iff_of_true (hp v k k').2 k
      · exact same _ hu _ hv (bcol hzz.symm k)
      · rw [gz, gz']; exact iff_of_true hxy.symm hzz.symm
      · exact same _ hu _ hv rfl
      · exact same _ hu _ hv (bcol hzz k)
      · rw [gz', gl' v k k']; exact iff_of_true (hq v k k').2 k
      · rw [gz, gl u h h']; exact iff_of_true (hp u h h').2.symm h.symm
      · exact same _ hu _ hv (bcol h hzz)
      · exact same _ hu _ hv (bcol h k)
      · rw [gl u h h', gl' v k k']; exact iff_of_false (cross u v h h' k k').1 (cross u v h h' k k').2
      · exact same _ hu _ hv (bcol h hzz.symm)
      · rw [gz', gl' u h h']; exact iff_of_true (hq u h h').2.symm h.symm
      · rw [gl' u h h', gl v k k']
        exact iff_of_false (fun e => (cross v u k k' h h').1 e.symm)
          fun e => (cross v u k k' h h').2 e.symm
      · exact same _ hu _ hv (bcol h k)
  -- delete the neighbours of the component and continue
  have hN : ∀ u v, ∃ N : Finset W, u ∈ Q → N.card ≤ D v ∧ ∀ w ∈ B0 v, G.Adj (g u) w → w ∈ N := by
    intro u v
    by_cases hu : u ∈ Q
    · obtain ⟨N, h⟩ := hdeg u v (g u) (hB u (hgB u hu))
      exact ⟨N, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hu⟩
  choose N hN using hN
  let B' (v : V) : Finset W := B v \ Q.biUnion fun u => N u v
  have hcard : (P \ Q).card + Q.card = P.card := card_sdiff_add_card_eq_card hQP
  have hQpos : 0 < Q.card := card_pos.mpr hQne
  obtain ⟨f, hf, hfG⟩ := ih (P \ Q).card (by omega) (P \ Q) B' rfl
    (fun u hu v huv => mem_sdiff.mpr ⟨hcl u (mem_sdiff.mp hu).1 v huv,
      fun hv => hsep u hu v hv huv⟩)
    (fun v => sdiff_subset.trans (hB v))
    (by
      intro v hv
      have h1 : (Q.biUnion fun u => N u v).card ≤ Q.card * D v :=
        card_biUnion_le_card_mul _ _ _ fun u hu => (hN u v hu).1
      have h2 := le_card_sdiff (Q.biUnion fun u => N u v) (B v)
      have h3 := hsize v (mem_sdiff.mp hv).1
      rw [← hcard, add_mul] at h3
      change _ < (B v \ Q.biUnion fun u => N u v).card
      omega)
  have hcross : ∀ u ∈ Q, ∀ v ∈ P \ Q, ¬ G.Adj (g u) (f v) := by
    intro u hu v hv h
    have h1 := mem_sdiff.mp (hf v hv)
    exact h1.2 (mem_biUnion.mpr ⟨u, hu, (hN u v hu).2 _ (hB v h1.1) h⟩)
  refine ⟨fun v => if v ∈ Q then g v else f v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ Q
    · simpa [h] using hgB v h
    · simpa [h] using (mem_sdiff.mp (hf v (mem_sdiff.mpr ⟨hv, h⟩))).1
  · intro u hu v hv
    by_cases h : u ∈ Q <;> by_cases h' : v ∈ Q
    · simpa [h, h'] using hQQ u h v h'
    · have hv' := mem_sdiff.mpr ⟨hv, h'⟩
      simpa [h, h'] using iff_of_false (hcross u h v hv') fun e => hsep v hv' u h e.symm
    · have hu' := mem_sdiff.mpr ⟨hu, h⟩
      simpa [h, h'] using iff_of_false (fun e => hcross v h' u hu' e.symm) (hsep u hu' v h')
    · simpa [h, h'] using hfG u (mem_sdiff.mpr ⟨hu, h⟩) v (mem_sdiff.mpr ⟨hv, h'⟩)

lemma adj_lr {a b : ℕ} (H : Bigraph a b) (i : Fin a) (j : Fin b) :
    (underlyingGraph H).Adj (.inl i) (.inr j) ↔ H i j = true := by
  simp [underlyingGraph, SimpleGraph.fromRel]

lemma adj_rl {a b : ℕ} (H : Bigraph a b) (i : Fin a) (j : Fin b) :
    (underlyingGraph H).Adj (.inr j) (.inl i) ↔ H i j = true := by
  simp [underlyingGraph, SimpleGraph.fromRel]

lemma adj_ll {a b : ℕ} (H : Bigraph a b) (i i' : Fin a) :
    ¬ (underlyingGraph H).Adj (.inl i) (.inl i') := by
  simp [underlyingGraph, SimpleGraph.fromRel]

lemma adj_rr {a b : ℕ} (H : Bigraph a b) (j j' : Fin b) :
    ¬ (underlyingGraph H).Adj (.inr j) (.inr j') := by
  simp [underlyingGraph, SimpleGraph.fromRel]

/-- Consecutive blocks of width `w` inside a given finite set of positions. -/
lemma blocks_in {m : ℕ} (S : Finset (Fin m)) (a w : ℕ) (h : a * w ≤ S.card) :
    ∃ R : Fin a → Finset (Fin m), (∀ i, R i ⊆ S) ∧ (∀ i, (R i).card = w) ∧
      ∀ i j, i < j → ∀ x ∈ R i, ∀ y ∈ R j, x < y := by
  obtain ⟨R, hR, hR'⟩ := blocks a S.card w h
  let e := S.orderEmbOfFin rfl
  refine ⟨fun i => (R i).map e.toEmbedding, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact S.orderEmbOfFin_mem rfl y
  · intro i
    rw [card_map, hR]
  · intro i j hij x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    exact e.strictMono (hR' i j hij x' hx' y' hy')

lemma no_c4 {V : Type*} (H : SimpleGraph V) (hacy : H.IsAcyclic) {u v w x : V}
    (h1 : H.Adj u v) (h2 : H.Adj v w) (h3 : H.Adj w x) (h4 : H.Adj x u)
    (huw : u ≠ w) (hvx : v ≠ x) : False := by
  refine hacy (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) ?_
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  simp [h1.ne, h1.ne', h2.ne, h3.ne, h4.ne, h4.ne', huw, huw.symm, hvx]

/-- If deleting few rows and columns never destroys all four-cycles, there are `k`
vertex-disjoint four-cycles. -/
lemma c4_family {m n : ℕ} (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)) (t : ℕ)
    (h : ∀ S' ⊆ S, ∀ T' ⊆ T, S.card ≤ S'.card + 2*t → T.card ≤ T'.card + 2*t →
      ∃ i ∈ S', ∃ i' ∈ S', ∃ j ∈ T', ∃ j' ∈ T', i ≠ i' ∧ j ≠ j' ∧
        G i j = true ∧ G i j' = true ∧ G i' j = true ∧ G i' j' = true) :
    ∀ k ≤ t, ∃ (p : Fin k × Bool → Fin m) (q : Fin k × Bool → Fin n),
      p.Injective ∧ q.Injective ∧ (∀ x, p x ∈ S) ∧ (∀ x, q x ∈ T) ∧
        ∀ i u v, G (p (i, u)) (q (i, v)) = true := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0,
      fun x => x.1.elim0, fun x => x.1.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, q, hp, hq, hpS, hqT, hG⟩ := ih (by omega)
    have small : ∀ {N : ℕ} (r : Fin k × Bool → Fin N) (X : Finset (Fin N)),
        X.card ≤ (X \ univ.image r).card + 2*t := by
      intro N r X
      have h1 : (univ.image r).card ≤ k * 2 := card_image_le.trans (by simp)
      have h2 := le_card_sdiff (univ.image r) X
      omega
    obtain ⟨i, hi, i', hi', j, hj, j', hj', hii, hjj, g1, g2, g3, g4⟩ :=
      h _ sdiff_subset _ sdiff_subset (small p S) (small q T)
    have ext : ∀ {N : ℕ} (r : Fin k × Bool → Fin N) (X : Finset (Fin N)) (x x' : Fin N),
        r.Injective → x ∈ X \ univ.image r → x' ∈ X \ univ.image r → x ≠ x' →
        (fun y : Fin (k+1) × Bool =>
          (Fin.cons (bif y.2 then x else x') (fun l => r (l, y.2)) : Fin (k+1) → Fin N) y.1).Injective := by
      intro N r X x x' hr hx hx' hne
      have h1 : ∀ y, r y ≠ x := fun y e =>
        (mem_sdiff.mp hx).2 (mem_image.mpr ⟨y, mem_univ _, e⟩)
      have h2 : ∀ y, r y ≠ x' := fun y e =>
        (mem_sdiff.mp hx').2 (mem_image.mpr ⟨y, mem_univ _, e⟩)
      rintro ⟨u, b⟩ ⟨v, b'⟩ e
      cases u using Fin.cases with
      | zero =>
        cases v using Fin.cases with
        | zero => cases b <;> cases b' <;> simp_all
        | succ v =>
          exfalso
          cases b
          · exact h2 (v, b') (by simpa using e.symm)
          · exact h1 (v, b') (by simpa using e.symm)
      | succ u =>
        cases v using Fin.cases with
        | zero =>
          exfalso
          cases b'
          · exact h2 (u, b) (by simpa using e)
          · exact h1 (u, b) (by simpa using e)
        | succ v =>
          have := hr (show r (u, b) = r (v, b') by simpa using e)
          simp_all
    refine ⟨_, _, ext p S i i' hp hi hi' hii, ext q T j j' hq hj hj' hjj, ?_, ?_, ?_⟩
    · rintro ⟨u, b⟩
      cases u using Fin.cases with
      | zero => cases b <;> simp [(mem_sdiff.mp hi).1, (mem_sdiff.mp hi').1]
      | succ u => simpa using hpS (u, b)
    · rintro ⟨u, b⟩
      cases u using Fin.cases with
      | zero => cases b <;> simp [(mem_sdiff.mp hj).1, (mem_sdiff.mp hj').1]
      | succ u => simpa using hqT (u, b)
    · intro u b b'
      cases u using Fin.cases with
      | zero => cases b <;> cases b' <;> simp [g1, g2, g3, g4]
      | succ u => simpa using hG u b b'

/-- Sparse embedding for forests without a five-vertex path. If some component is a double star,
the rectangle is also assumed to have no `t` vertex-disjoint four-cycles. -/
lemma sparse_small {a b : ℕ} (H : Bigraph a b)
    (hC : ¬ ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = true ∧ H i j' = true ∧ H i' j = true ∧ H i' j' = true)
    (h5 : ¬ ((∃ i₁ i₂ i₃ j₁ j₂, i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ j₁ ≠ j₂ ∧
          H i₁ j₁ = true ∧ H i₂ j₁ = true ∧ H i₂ j₂ = true ∧ H i₃ j₂ = true) ∨
       (∃ j₁ j₂ j₃ i₁ i₂, j₁ ≠ j₂ ∧ j₂ ≠ j₃ ∧ j₁ ≠ j₃ ∧ i₁ ≠ i₂ ∧
          H i₁ j₁ = true ∧ H i₁ j₂ = true ∧ H i₂ j₂ = true ∧ H i₂ j₃ = true))) :
    ∃ K L : ℕ, 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        ((∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = true ∧ H i j' = true ∧ H i' j = true) →
          ¬ (∃ (p : Fin t × Bool → Fin m) (q : Fin t × Bool → Fin n), p.Injective ∧ q.Injective ∧
          (∀ x, p x ∈ S) ∧ (∀ x, q x ∈ T) ∧ ∀ i u v, G (p (i, u)) (q (i, v)) = true)) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, d = a + b + 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by omega
  refine ⟨4*(d*d), 4*(d*d), by nlinarith, by positivity, ?_⟩
  intro m n t G S T ht hS hT hav hrow hcol hfam
  by_contra! hno
  -- remove a maximal family of disjoint four-cycles
  obtain ⟨S', hS', T', hT', hSS, hTT, hC4⟩ : ∃ S' ⊆ S, ∃ T' ⊆ T,
      S.card ≤ S'.card + 2*t ∧ T.card ≤ T'.card + 2*t ∧
      ((∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = true ∧ H i j' = true ∧ H i' j = true) →
        ∀ i ∈ S', ∀ i' ∈ S', ∀ j ∈ T', ∀ j' ∈ T', i ≠ i' → j ≠ j' →
          G i j = true → G i j' = true → G i' j = true → G i' j' = true → False) := by
    by_cases h4 : ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = true ∧ H i j' = true ∧ H i' j = true
    · by_contra hcon
      refine hfam h4 (c4_family G S T t (fun S' hS' T' hT' h1 h2 => ?_) t le_rfl)
      by_contra h3
      exact hcon ⟨S', hS', T', hT', h1, h2, fun _ i hi i' hi' j hj j' hj' e1 e2 g1 g2 g3 g4 =>
        h3 ⟨i, hi, i', hi', j, hj, j', hj', e1, e2, g1, g2, g3, g4⟩⟩
    · exact ⟨S, Subset.refl _, T, Subset.refl _, by omega, by omega, fun h => absurd h h4⟩
  -- widths of the blocks
  have hwidth : ∀ s s' e : ℕ, e ≤ d → 4*(d*d)*t ≤ s → s ≤ s' + 2*t →
      e * (d*t + d*(s/(4*(d*d)))) ≤ s' := by
    intro s s' e he hs hs'
    have h1 : 4*(d*d)*(s/(4*(d*d))) ≤ s := Nat.mul_div_le _ _
    calc e * (d*t + d*(s/(4*(d*d)))) ≤ d * (d*t + d*(s/(4*(d*d)))) := Nat.mul_le_mul_right _ he
      _ ≤ s' := by
        have h2 : t ≤ d*d*t := Nat.le_mul_of_pos_left t (by positivity)
        have h3 : 4*(d*d)*t = 4*(d*d*t) := by ring
        have h4 : 4*(d*d)*(s/(4*(d*d))) = 4*(d*d*(s/(4*(d*d)))) := by ring
        have h5 : d * (d*t + d*(s/(4*(d*d)))) = d*d*t + d*d*(s/(4*(d*d))) := by ring
        rw [h3] at hs
        rw [h4] at h1
        rw [h5]
        omega
  obtain ⟨R, hRS, hRc, hRo⟩ := blocks_in S' a _ (hwidth S.card S'.card a (by omega) hS hSS)
  obtain ⟨C, hCT, hCc, hCo⟩ := blocks_in T' b _ (hwidth T.card T'.card b (by omega) hT hTT)
  let B : Fin a ⊕ Fin b → Finset (Fin m ⊕ Fin n) :=
    Sum.elim (fun i => (R i).map Function.Embedding.inl) (fun j => (C j).map Function.Embedding.inr)
  let D : Fin a ⊕ Fin b → ℕ :=
    Sum.elim (fun _ => S.card/(4*(d*d))) (fun _ => T.card/(4*(d*d)))
  have hSpos : 0 < S.card := lt_of_lt_of_le (by positivity) hS
  obtain ⟨s0, _⟩ := card_pos.mp hSpos
  have hcardV : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  obtain ⟨f, hf, hfG⟩ := dstar_embed (underlyingGraph H) (underlyingGraph G) (Sum.inl s0)
    (Sum.elim (fun _ => true) (fun _ => false)) t D B
    (by
      rintro (i|j) (i'|j') h
      · exact absurd h (adj_ll H i i')
      · simp
      · simp
      · exact absurd h (adj_rr H j j'))
    (by
      rintro (i|j) (i'|j') h x hx y hy
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        obtain ⟨y, _, rfl⟩ := mem_map.mp hy
        exact adj_ll G x y
      · simp at h
      · simp at h
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        obtain ⟨y, _, rfl⟩ := mem_map.mp hy
        exact adj_rr G x y)
    (by
      rintro (i|j) (i'|j') x hx
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        refine ⟨∅, by simp, fun y hy h => ?_⟩
        obtain ⟨y, _, rfl⟩ := mem_map.mp hy
        exact absurd h (adj_ll G x y)
      · obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
        refine ⟨(T.filter fun j => G x j = true).map Function.Embedding.inr, ?_, ?_⟩
        · rw [card_map]
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr
            (by rw [mul_comm]; exact hrow x (hS' (hRS i hx')))
        · intro y hy h
          obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
          exact mem_map_of_mem _ (mem_filter.mpr ⟨hT' (hCT _ hy'), (adj_lr G x y).1 h⟩)
      · obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
        refine ⟨(S.filter fun i => G i x = true).map Function.Embedding.inl, ?_, ?_⟩
        · rw [card_map]
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr
            (by rw [mul_comm]; exact hcol x (hT' (hCT j hx')))
        · intro y hy h
          obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
          exact mem_map_of_mem _ (mem_filter.mpr ⟨hS' (hRS _ hy'), (adj_rl G y x).1 h⟩)
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        refine ⟨∅, by simp, fun y hy h => ?_⟩
        obtain ⟨y, _, rfl⟩ := mem_map.mp hy
        exact absurd h (adj_rr G x y))
    (by
      have key : ∀ (X : Finset (Fin m ⊕ Fin n)) (Y : Finset (Fin m ⊕ Fin n)) (i : Fin a) (j : Fin b),
          X ⊆ (R i).map Function.Embedding.inl → Y ⊆ (C j).map Function.Embedding.inr →
          t ≤ X.card → t ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, (underlyingGraph G).Adj x y := by
        intro X Y i j hX hY hXt hYt
        obtain ⟨X', _, rfl⟩ := subset_map_iff.mp hX
        obtain ⟨Y', _, rfl⟩ := subset_map_iff.mp hY
        rw [card_map] at hXt hYt
        obtain ⟨x, hx, y, hy, hxy⟩ := hno X' Y' hXt hYt
        exact ⟨_, mem_map_of_mem _ hx, _, mem_map_of_mem _ hy,
          (adj_lr G x y).2 (by simpa using hxy)⟩
      rintro (i|j) (i'|j') h X hX Y hY hXt hYt
      · exact absurd h (adj_ll H i i')
      · exact key X Y i j' hX hY hXt hYt
      · obtain ⟨x, hx, y, hy, hxy⟩ := key Y X i' j hY hX hYt hXt
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · exact absurd h (adj_rr H j j'))
    (by
      intro u v w x y h1 h2 h3 h4 huw hvx hwy
      by_cases huy : u = y
      · subst huy
        rcases u with u | u <;> rcases v with v | v
        · exact adj_ll H _ _ h1
        · rcases w with w | w
          · rcases x with x | x
            · exact adj_ll H _ _ h3
            · exact hC ⟨u, w, v, x, fun e => huw (by rw [e]), fun e => hvx (by rw [e]),
                (adj_lr H _ _).1 h1, (adj_rl H _ _).1 h4, (adj_rl H _ _).1 h2, (adj_lr H _ _).1 h3⟩
          · exact adj_rr H _ _ h2
        · rcases w with w | w
          · exact adj_ll H _ _ h2
          · rcases x with x | x
            · exact hC ⟨v, x, u, w, fun e => hvx (by rw [e]), fun e => huw (by rw [e]),
                (adj_rl H _ _).1 h1, (adj_lr H _ _).1 h2, (adj_lr H _ _).1 h4, (adj_rl H _ _).1 h3⟩
            · exact adj_rr H _ _ h3
        · exact adj_rr H _ _ h1
      revert u v w x y
      rintro (u|u) (v|v) (w|w) (x|x) (y|y) h1 h2 h3 h4 huw hvx hwy huy
      all_goals first
        | exact absurd h1 (adj_ll H _ _)
        | exact absurd h1 (adj_rr H _ _)
        | exact absurd h2 (adj_ll H _ _)
        | exact absurd h2 (adj_rr H _ _)
        | exact absurd h3 (adj_ll H _ _)
        | exact absurd h3 (adj_rr H _ _)
        | exact absurd h4 (adj_ll H _ _)
        | exact absurd h4 (adj_rr H _ _)
        | skip
      · exact h5 (Or.inl ⟨u, w, y, v, x, fun e => huw (by rw [e]), fun e => hwy (by rw [e]),
          fun e => huy (by rw [e]), fun e => hvx (by rw [e]), (adj_lr H _ _).1 h1,
          (adj_rl H _ _).1 h2, (adj_lr H _ _).1 h3, (adj_rl H _ _).1 h4⟩)
      · exact h5 (Or.inr ⟨u, w, y, v, x, fun e => huw (by rw [e]), fun e => hwy (by rw [e]),
          fun e => huy (by rw [e]), fun e => hvx (by rw [e]), (adj_rl H _ _).1 h1,
          (adj_lr H _ _).1 h2, (adj_rl H _ _).1 h3, (adj_lr H _ _).1 h4⟩))
    (by
      have key : ∀ (z l' : Fin a) (z' l : Fin b), H z z' = true → H z l = true → H l' z' = true →
          z ≠ l' → z' ≠ l → ∀ x ∈ R z, ∀ y ∈ C z', ∀ p ∈ C l, ∀ q ∈ R l',
            G x y = true → G q y = true → G x p = true → G q p = true → False := by
        intro z l' z' l h1 h2 h3 h6 h7 x hx y hy p hp q hq g1 g2 g3 g4
        have hxq : x ≠ q := by
          rintro rfl
          rcases lt_or_gt_of_ne h6 with h | h
          · exact lt_irrefl _ (hRo _ _ h _ hx _ hq)
          · exact lt_irrefl _ (hRo _ _ h _ hq _ hx)
        have hyp : y ≠ p := by
          rintro rfl
          rcases lt_or_gt_of_ne h7 with h | h
          · exact lt_irrefl _ (hCo _ _ h _ hy _ hp)
          · exact lt_irrefl _ (hCo _ _ h _ hp _ hy)
        exact hC4 ⟨z, l', z', l, h6, h7, h1, h2, h3⟩ x (hRS _ hx) q (hRS _ hq) y (hCT _ hy)
          p (hCT _ hp) hxq hyp g1 g3 g2 g4
      rintro (z|z) (z'|z') (l|l) (l'|l') h1 h2 h3 h6 h7 x hx y hy p hp q hq g1 g2 g3 g4
      all_goals first
        | exact absurd h1 (adj_ll H _ _)
        | exact absurd h1 (adj_rr H _ _)
        | exact absurd h2 (adj_ll H _ _)
        | exact absurd h2 (adj_rr H _ _)
        | exact absurd h3 (adj_ll H _ _)
        | exact absurd h3 (adj_rr H _ _)
        | skip
      · obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
        obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
        obtain ⟨p, hp', rfl⟩ := mem_map.mp hp
        obtain ⟨q, hq', rfl⟩ := mem_map.mp hq
        exact key z l' z' l ((adj_lr H _ _).1 h1) ((adj_lr H _ _).1 h2) ((adj_rl H _ _).1 h3)
          (fun e => h6 (by rw [e])) (fun e => h7 (by rw [e])) x hx' y hy' p hp' q hq'
          ((adj_lr G _ _).1 g1) ((adj_rl G _ _).1 g2) ((adj_lr G _ _).1 g3) ((adj_rl G _ _).1 g4)
      · obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
        obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
        obtain ⟨p, hp', rfl⟩ := mem_map.mp hp
        obtain ⟨q, hq', rfl⟩ := mem_map.mp hq
        exact key z' l z l' ((adj_rl H _ _).1 h1) ((adj_lr H _ _).1 h3) ((adj_rl H _ _).1 h2)
          (fun e => h7 (by rw [e])) (fun e => h6 (by rw [e])) y hy' x hx' q hq' p hp'
          ((adj_rl G _ _).1 g1) ((adj_rl G _ _).1 g3) ((adj_lr G _ _).1 g2) ((adj_lr G _ _).1 g4))
    (a+b) univ B (by simp) (fun _ _ _ _ => mem_univ _) (fun _ => Subset.refl _)
    (by
      have hw : ∀ e : ℕ, (a+b)*t + (a+b)*e < d*t + d*e := by
        intro e
        rw [hd]
        nlinarith
      rintro (i|j) _
      · rw [hcardV, card_univ, hcardV]
        simpa [B, D, hRc] using hw (S.card/(4*(d*d)))
      · rw [hcardV, card_univ, hcardV]
        simpa [B, D, hCc] using hw (T.card/(4*(d*d))))
  have hl : ∀ i, ∃ x ∈ R i, f (.inl i) = .inl x := by
    intro i
    obtain ⟨x, hx, h⟩ := mem_map.mp (hf (.inl i) (mem_univ _))
    exact ⟨x, hx, h.symm⟩
  have hr : ∀ j, ∃ y ∈ C j, f (.inr j) = .inr y := by
    intro j
    obtain ⟨x, hx, h⟩ := mem_map.mp (hf (.inr j) (mem_univ _))
    exact ⟨x, hx, h.symm⟩
  choose p hp hp' using hl
  choose q hq hq' using hr
  refine hav ⟨p, q, fun i j h => hRo i j h _ (hp i) _ (hp j),
    fun i j h => hCo i j h _ (hq i) _ (hq j), fun i j => ?_⟩
  have h := hfG (.inl i) (mem_univ _) (.inr j) (mem_univ _)
  rw [hp', hq', adj_lr, adj_lr] at h
  exact Bool.eq_iff_iff.mpr h

/-- A nonempty finite set of vertices of a forest has a vertex with at most one neighbour in it. -/
lemma exists_leaf {V : Type*} [Fintype V] (H : SimpleGraph V) (hacy : H.IsAcyclic)
    (Q : Finset V) (hQ : Q.Nonempty) :
    ∃ l ∈ Q, ∀ u ∈ Q, ∀ v ∈ Q, H.Adj l u → H.Adj l v → u = v := by
  classical
  obtain ⟨q, hq⟩ := hQ
  let G0 := H.induce (Q : Set V)
  have hG0 : G0.IsAcyclic := hacy.induce _
  let C := G0.connectedComponentMk ⟨q, hq⟩
  have hT : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, hG0.induce C.supp⟩
  -- neighbours inside `Q` of a vertex of `C` belong to `C`
  have mem : ∀ (l : C) (u : V) (hu : u ∈ Q), H.Adj l.1.1 u → (⟨u, hu⟩ : (Q : Set V)) ∈ C.supp := by
    intro l u hu h
    have h1 : G0.Adj l.1 ⟨u, hu⟩ := h
    have h2 : G0.connectedComponentMk l.1 = C := l.2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← h2]
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h1).symm
  rcases subsingleton_or_nontrivial C with hs | hn
  · refine ⟨q, hq, fun u hu v hv h1 _ => ?_⟩
    have := hs.elim ⟨⟨q, hq⟩, rfl⟩ ⟨⟨u, hu⟩, mem ⟨⟨q, hq⟩, rfl⟩ u hu h1⟩
    exact absurd (congrArg (fun x : C => x.1.1) this) h1.ne
  · obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨w, _, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
    refine ⟨l.1.1, l.1.2, fun u hu v hv h1 h2 => ?_⟩
    have e1 := hw ⟨⟨u, hu⟩, mem l u hu h1⟩ h1
    have e2 := hw ⟨⟨v, hv⟩, mem l v hv h2⟩ h2
    exact congrArg (fun x : C => x.1.1) (e1.trans e2.symm)

/-- A transversal copy, not necessarily induced, of a forest in large blocks. -/
lemma hom_embed {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) (hacy : H.IsAcyclic) (w0 : W) (t : ℕ) (ht : 0 < t)
    (B0 : V → Finset W)
    (hpair : ∀ u v, H.Adj u v → ∀ X ⊆ B0 u, ∀ Y ⊆ B0 v, t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    ∀ (k : ℕ) (Q : Finset V) (B : V → Finset W), Q.card = k → (∀ v, B v ⊆ B0 v) →
      (∀ v ∈ Q, k * t ≤ (B v).card) →
      ∃ g : V → W, (∀ v ∈ Q, g v ∈ B v) ∧ ∀ u ∈ Q, ∀ v ∈ Q, H.Adj u v → G.Adj (g u) (g v) := by
  classical
  intro k
  induction k with
  | zero =>
    intro Q B hk _ _
    rw [card_eq_zero.mp hk]
    exact ⟨fun _ => w0, by simp, by simp⟩
  | succ k ih =>
    intro Q B hk hB hsize
    obtain ⟨l, hl, hleaf⟩ := exists_leaf H hacy Q (card_pos.mp (by omega))
    have hsize' : ∀ v ∈ Q, k * t + t ≤ (B v).card := fun v hv => by
      rw [← Nat.succ_mul]; exact hsize v hv
    have hk' : (Q.erase l).card = k := by rw [card_erase_of_mem hl, hk]; rfl
    by_cases hp : ∃ p ∈ Q, H.Adj l p
    · obtain ⟨p, hp, hlp⟩ := hp
      let A := (B p).filter fun x => ∃ y ∈ B l, G.Adj x y
      let Z := (B p).filter fun x => ¬ ∃ y ∈ B l, G.Adj x y
      have hZ : Z.card < t := by
        by_contra! hh
        obtain ⟨x, hx, y, hy, hxy⟩ := hpair p l hlp.symm Z ((filter_subset _ _).trans (hB p))
          (B l) (hB l) hh (by have := hsize' l hl; omega)
        exact (mem_filter.mp hx).2 ⟨y, hy, hxy⟩
      have hAZ : A.card + Z.card = (B p).card := card_filter_add_card_filter_not _
      obtain ⟨g, hg, hgG⟩ := ih (Q.erase l) (Function.update B p A) hk'
        (by
          intro v
          by_cases hv : v = p
          · subst hv
            simpa using (filter_subset _ _).trans (hB v)
          · simpa [hv] using hB v)
        (by
          intro v hv
          have h1 := hsize' v (mem_of_mem_erase hv)
          by_cases hv : v = p
          · subst hv
            simp only [Function.update_self]
            omega
          · simp only [Function.update_of_ne hv]
            omega)
      have hgp : g p ∈ A := by simpa using hg p (mem_erase.mpr ⟨hlp.ne', hp⟩)
      obtain ⟨y, hy, hxy⟩ := (mem_filter.mp hgp).2
      refine ⟨Function.update g l y, ?_, ?_⟩
      · intro v hv
        by_cases hvl : v = l
        · subst hvl
          simpa using hy
        · have h1 := hg v (mem_erase.mpr ⟨hvl, hv⟩)
          by_cases hvp : v = p
          · subst hvp
            simpa [hvl] using (mem_filter.mp hgp).1
          · simpa [hvl, hvp] using h1
      · intro u hu v hv huv
        by_cases hul : u = l
        · subst hul
          have : v = p := hleaf v hv p hp huv hlp
          subst this
          simpa [huv.ne'] using hxy.symm
        · by_cases hvl : v = l
          · subst hvl
            have : u = p := hleaf u hu p hp huv.symm hlp
            subst this
            simpa [huv.ne] using hxy
          · simpa [hul, hvl] using
              hgG u (mem_erase.mpr ⟨hul, hu⟩) v (mem_erase.mpr ⟨hvl, hv⟩) huv
    · obtain ⟨g, hg, hgG⟩ := ih (Q.erase l) B hk' hB
        fun v hv => by have := hsize' v (mem_of_mem_erase hv); omega
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (B l).card by have := hsize' l hl; omega)
      refine ⟨Function.update g l y, ?_, ?_⟩
      · intro v hv
        by_cases hvl : v = l
        · subst hvl
          simpa using hy
        · simpa [hvl] using hg v (mem_erase.mpr ⟨hvl, hv⟩)
      · intro u hu v hv huv
        have hul : u ≠ l := by
          rintro rfl
          exact hp ⟨v, hv, huv⟩
        have hvl : v ≠ l := by
          rintro rfl
          exact hp ⟨u, hu, huv.symm⟩
        simpa [hul, hvl] using hgG u (mem_erase.mpr ⟨hul, hu⟩) v (mem_erase.mpr ⟨hvl, hv⟩) huv

/-- Transversal induced embedding of an arbitrary forest, when every small set of vertices in the
blocks induces a forest. -/
lemma forest_embed {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) (hacy : H.IsAcyclic) (w0 : W) (t : ℕ) (ht : 0 < t)
    (D : V → ℕ) (B0 : V → Finset W)
    (hdeg : ∀ u v, ∀ x ∈ B0 u, ∃ N : Finset W, N.card ≤ D v ∧ ∀ y ∈ B0 v, G.Adj x y → y ∈ N)
    (hpair : ∀ u v, H.Adj u v → ∀ X ⊆ B0 u, ∀ Y ⊆ B0 v, t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (hdisj : ∀ u v, u ≠ v → ∀ x ∈ B0 u, x ∉ B0 v)
    (hsmall : ∀ Z : Finset W, Z.card ≤ Fintype.card V → (∀ z ∈ Z, ∃ v, z ∈ B0 v) →
      (G.induce (Z : Set W)).IsAcyclic) :
    ∀ (k : ℕ) (P : Finset V) (B : V → Finset W), P.card = k →
      (∀ u ∈ P, ∀ v, H.Adj u v → v ∈ P) → (∀ v, B v ⊆ B0 v) →
      (∀ v ∈ P, Fintype.card V * t + P.card * D v < (B v).card) →
      ∃ f : V → W, (∀ v ∈ P, f v ∈ B v) ∧
        ∀ u ∈ P, ∀ v ∈ P, (G.Adj (f u) (f v) ↔ H.Adj u v) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P B hk hcl hB hsize
  rcases P.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · exact ⟨fun _ => w0, by simp, by simp⟩
  -- one component `Q`, embedded by `g`
  obtain ⟨Q, g, hQP, hQne, hsep, hgB, hQQ⟩ : ∃ (Q : Finset V) (g : V → W), Q ⊆ P ∧ Q.Nonempty ∧
      (∀ u ∈ P \ Q, ∀ v ∈ Q, ¬ H.Adj u v) ∧ (∀ v ∈ Q, g v ∈ B v) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, (G.Adj (g u) (g v) ↔ H.Adj u v) := by
    let C := H.connectedComponentMk v0
    let Q : Finset V := univ.filter fun v => v ∈ C.supp
    have hQ (v : V) : v ∈ Q ↔ v ∈ C.supp := by simp [Q]
    have hQP : Q ⊆ P := by
      intro v hv
      have hr : H.Reachable v0 v :=
        (SimpleGraph.ConnectedComponent.exact ((hQ v).1 hv)).symm
      have walk : ∀ {a b : V}, H.Walk a b → a ∈ P → b ∈ P := by
        intro a b p
        induction p with
        | nil => exact fun h => h
        | cons h _ ih' => exact fun h0 => ih' (hcl _ h0 _ h)
      obtain ⟨p⟩ := hr
      exact walk p hv0
    have hle : Q.card ≤ Fintype.card V := card_le_univ Q
    obtain ⟨g, hg, hgG⟩ := hom_embed H G hacy w0 t ht B0 hpair Q.card Q B rfl hB
      fun v hv => by
        have h1 := hsize v (hQP hv)
        have h2 := Nat.mul_le_mul_right t hle
        omega
    refine ⟨Q, g, hQP, ⟨v0, (hQ v0).2 rfl⟩, ?_, hg, ?_⟩
    · intro u hu v hv h
      apply (mem_sdiff.mp hu).2
      rw [hQ] at hv ⊢
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).trans hv
    · intro u hu v hv
      refine ⟨fun h => ?_, hgG u hu v hv⟩
      have hZ := hsmall (Q.image g) (card_image_le.trans hle) (by
        intro z hz
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        exact ⟨v, hB v (hg v hv)⟩)
      have hT : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, hacy.induce C.supp⟩
      let GC : SimpleGraph C := G.comap fun v : C => g v.1
      have hGC : GC.IsAcyclic := by
        refine SimpleGraph.IsAcyclic.comap (G := GC)
          (G' := G.induce ((Q.image g : Finset W) : Set W))
          ⟨fun v => ⟨g v.1, mem_coe.mpr (mem_image_of_mem g ((hQ v.1).2 v.2))⟩, fun h => h⟩ ?_ hZ
        intro x y e
        have e : g x.1 = g y.1 := congrArg Subtype.val e
        by_contra hne
        exact hdisj x.1 y.1 (fun h => hne (Subtype.ext h)) _
          (hB _ (hg _ ((hQ x.1).2 x.2))) (by rw [e]; exact hB _ (hg _ ((hQ y.1).2 y.2)))
      have hsub : C.toSimpleGraph ≤ GC := fun x y h =>
        hgG x.1 ((hQ _).2 x.2) y.1 ((hQ _).2 y.2) h
      have hmax := (SimpleGraph.isTree_iff_maximal_isAcyclic.mp hT).2
      exact hmax.2 hGC hsub (show GC.Adj ⟨u, (hQ u).1 hu⟩ ⟨v, (hQ v).1 hv⟩ from h)
  -- delete the neighbours of the component and continue
  have hN : ∀ u v, ∃ N : Finset W, u ∈ Q → N.card ≤ D v ∧ ∀ w ∈ B0 v, G.Adj (g u) w → w ∈ N := by
    intro u v
    by_cases hu : u ∈ Q
    · obtain ⟨N, h⟩ := hdeg u v (g u) (hB u (hgB u hu))
      exact ⟨N, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hu⟩
  choose N hN using hN
  let B' (v : V) : Finset W := B v \ Q.biUnion fun u => N u v
  have hcard : (P \ Q).card + Q.card = P.card := card_sdiff_add_card_eq_card hQP
  have hQpos : 0 < Q.card := card_pos.mpr hQne
  obtain ⟨f, hf, hfG⟩ := ih (P \ Q).card (by omega) (P \ Q) B' rfl
    (fun u hu v huv => mem_sdiff.mpr ⟨hcl u (mem_sdiff.mp hu).1 v huv,
      fun hv => hsep u hu v hv huv⟩)
    (fun v => sdiff_subset.trans (hB v))
    (by
      intro v hv
      have h1 : (Q.biUnion fun u => N u v).card ≤ Q.card * D v :=
        card_biUnion_le_card_mul _ _ _ fun u hu => (hN u v hu).1
      have h2 := le_card_sdiff (Q.biUnion fun u => N u v) (B v)
      have h3 := hsize v (mem_sdiff.mp hv).1
      rw [← hcard, add_mul] at h3
      change _ < (B v \ Q.biUnion fun u => N u v).card
      omega)
  have hcross : ∀ u ∈ Q, ∀ v ∈ P \ Q, ¬ G.Adj (g u) (f v) := by
    intro u hu v hv h
    have h1 := mem_sdiff.mp (hf v hv)
    exact h1.2 (mem_biUnion.mpr ⟨u, hu, (hN u v hu).2 _ (hB v h1.1) h⟩)
  refine ⟨fun v => if v ∈ Q then g v else f v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ Q
    · simpa [h] using hgB v h
    · simpa [h] using (mem_sdiff.mp (hf v (mem_sdiff.mpr ⟨hv, h⟩))).1
  · intro u hu v hv
    by_cases h : u ∈ Q <;> by_cases h' : v ∈ Q
    · simpa [h, h'] using hQQ u h v h'
    · have hv' := mem_sdiff.mpr ⟨hv, h'⟩
      simpa [h, h'] using iff_of_false (hcross u h v hv') fun e => hsep v hv' u h e.symm
    · have hu' := mem_sdiff.mpr ⟨hu, h⟩
      simpa [h, h'] using iff_of_false (fun e => hcross v h' u hu' e.symm) (hsep u hu' v h')
    · simpa [h, h'] using hfG u (mem_sdiff.mpr ⟨hu, h⟩) v (mem_sdiff.mpr ⟨hv, h'⟩)

/-- Pack small vertex sets inducing cycles. -/
lemma cyc_family {W : Type*} [DecidableEq W] (G : SimpleGraph W) (U : Finset W) (N t : ℕ)
    (h : ∀ X : Finset W, X.card ≤ t * N → ∃ Z : Finset W, Disjoint Z X ∧ Z.card ≤ N ∧ Z ⊆ U ∧
      ¬ (G.induce (Z : Set W)).IsAcyclic) :
    ∀ k ≤ t, ∃ Z : Fin k → Finset W, (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
      ∀ i, (Z i).card ≤ N ∧ Z i ⊆ U ∧ ¬ (G.induce (Z i : Set W)).IsAcyclic := by
  classical
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨Z, hd, hZ⟩ := ih (by omega)
    obtain ⟨Y, h1, h2⟩ := h (univ.biUnion Z) (by
      refine (card_biUnion_le_card_mul _ _ N fun i _ => (hZ i).1).trans ?_
      rw [card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (by omega))
    rw [disjoint_biUnion_right] at h1
    refine ⟨Fin.cons Y Z, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using h1 j (mem_univ _)
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa using (h1 i (mem_univ _)).symm
        | succ j => simpa using hd i j fun e => hij (by rw [e])
    · intro i
      cases i using Fin.cases with
      | zero => exact h2
      | succ i => exact hZ i

/-- Sparse embedding for all forests, when the rectangle has no `t` disjoint vertex sets of size
at most `a + b` that each contain a cycle. -/
lemma sparse_forest {a b : ℕ} (H : Bigraph a b) (hacy : (underlyingGraph H).IsAcyclic) :
    ∃ K L : ℕ, 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        ¬ (∃ Z : Fin t → Finset (Fin m ⊕ Fin n), (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
          ∀ i, (Z i).card ≤ a + b ∧ Z i ⊆ S.disjSum T ∧
            ¬ ((underlyingGraph G).induce (Z i : Set (Fin m ⊕ Fin n))).IsAcyclic) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, d = a + b + 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by omega
  refine ⟨4*(d*d), 4*(d*d), by nlinarith, by positivity, ?_⟩
  intro m n t G S T ht hS hT hav hrow hcol hfam
  by_contra! hno
  -- remove a maximal family of disjoint small sets containing cycles
  obtain ⟨X, hXc, hX⟩ : ∃ X : Finset (Fin m ⊕ Fin n), X.card ≤ t * (a+b) ∧
      ∀ Z : Finset (Fin m ⊕ Fin n), Disjoint Z X → Z.card ≤ a+b → Z ⊆ S.disjSum T →
        ((underlyingGraph G).induce (Z : Set (Fin m ⊕ Fin n))).IsAcyclic := by
    by_contra! hcon
    exact hfam (cyc_family (underlyingGraph G) (S.disjSum T) (a+b) t hcon t le_rfl)
  let S' := S.filter fun i => Sum.inl i ∉ X
  let T' := T.filter fun j => Sum.inr j ∉ X
  have hS' : S' ⊆ S := filter_subset _ _
  have hT' : T' ⊆ T := filter_subset _ _
  have htd : t * (a+b) ≤ d*t := by rw [hd]; nlinarith
  have hSS : S.card ≤ S'.card + d*t := by
    have h1 : S'.card + (S.filter fun i => ¬ Sum.inl i ∉ X).card = S.card :=
      card_filter_add_card_filter_not _
    have h2 : ((S.filter fun i => ¬ Sum.inl i ∉ X).map
        (Function.Embedding.inl : Fin m ↪ Fin m ⊕ Fin n)).card ≤ X.card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact not_not.mp (mem_filter.mp hi).2
    rw [card_map] at h2
    omega
  have hTT : T.card ≤ T'.card + d*t := by
    have h1 : T'.card + (T.filter fun i => ¬ Sum.inr i ∉ X).card = T.card :=
      card_filter_add_card_filter_not _
    have h2 : ((T.filter fun i => ¬ Sum.inr i ∉ X).map
        (Function.Embedding.inr : Fin n ↪ Fin m ⊕ Fin n)).card ≤ X.card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact not_not.mp (mem_filter.mp hi).2
    rw [card_map] at h2
    omega
  -- widths of the blocks
  have hwidth : ∀ s s' e : ℕ, e ≤ d → 4*(d*d)*t ≤ s → s ≤ s' + d*t →
      e * (d*t + d*(s/(4*(d*d)))) ≤ s' := by
    intro s s' e he hs hs'
    have h1 : 4*(d*d)*(s/(4*(d*d))) ≤ s := Nat.mul_div_le _ _
    calc e * (d*t + d*(s/(4*(d*d)))) ≤ d * (d*t + d*(s/(4*(d*d)))) := Nat.mul_le_mul_right _ he
      _ ≤ s' := by
        have h2 : d*t ≤ d*d*t := Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left d hd0)
        have h3 : 4*(d*d)*t = 4*(d*d*t) := by ring
        have h4 : 4*(d*d)*(s/(4*(d*d))) = 4*(d*d*(s/(4*(d*d)))) := by ring
        have h5 : d * (d*t + d*(s/(4*(d*d)))) = d*d*t + d*d*(s/(4*(d*d))) := by ring
        rw [h3] at hs
        rw [h4] at h1
        rw [h5]
        omega
  obtain ⟨R, hRS, hRc, hRo⟩ := blocks_in S' a _ (hwidth S.card S'.card a (by omega) hS hSS)
  obtain ⟨C, hCT, hCc, hCo⟩ := blocks_in T' b _ (hwidth T.card T'.card b (by omega) hT hTT)
  let B : Fin a ⊕ Fin b → Finset (Fin m ⊕ Fin n) :=
    Sum.elim (fun i => (R i).map Function.Embedding.inl) (fun j => (C j).map Function.Embedding.inr)
  let D : Fin a ⊕ Fin b → ℕ :=
    Sum.elim (fun _ => S.card/(4*(d*d))) (fun _ => T.card/(4*(d*d)))
  have hSpos : 0 < S.card := lt_of_lt_of_le (by positivity) hS
  obtain ⟨s0, _⟩ := card_pos.mp hSpos
  have hcardV : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  obtain ⟨f, hf, hfG⟩ := forest_embed (underlyingGraph H) (underlyingGraph G) hacy (Sum.inl s0) t ht D B
    (by
      rintro (i|j) (i'|j') x hx
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        refine ⟨∅, by simp, fun y hy h => ?_⟩
        obtain ⟨y, _, rfl⟩ := mem_map.mp hy
        exact absurd h (adj_ll G x y)
      · obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
        refine ⟨(T.filter fun j => G x j = true).map Function.Embedding.inr, ?_, ?_⟩
        · rw [card_map]
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr
            (by rw [mul_comm]; exact hrow x (hS' (hRS i hx')))
        · intro y hy h
          obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
          exact mem_map_of_mem _ (mem_filter.mpr ⟨hT' (hCT _ hy'), (adj_lr G x y).1 h⟩)
      · obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
        refine ⟨(S.filter fun i => G i x = true).map Function.Embedding.inl, ?_, ?_⟩
        · rw [card_map]
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr
            (by rw [mul_comm]; exact hcol x (hT' (hCT j hx')))
        · intro y hy h
          obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
          exact mem_map_of_mem _ (mem_filter.mpr ⟨hS' (hRS _ hy'), (adj_rl G y x).1 h⟩)
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        refine ⟨∅, by simp, fun y hy h => ?_⟩
        obtain ⟨y, _, rfl⟩ := mem_map.mp hy
        exact absurd h (adj_rr G x y))
    (by
      have key : ∀ (X : Finset (Fin m ⊕ Fin n)) (Y : Finset (Fin m ⊕ Fin n)) (i : Fin a) (j : Fin b),
          X ⊆ (R i).map Function.Embedding.inl → Y ⊆ (C j).map Function.Embedding.inr →
          t ≤ X.card → t ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, (underlyingGraph G).Adj x y := by
        intro X Y i j hX hY hXt hYt
        obtain ⟨X', _, rfl⟩ := subset_map_iff.mp hX
        obtain ⟨Y', _, rfl⟩ := subset_map_iff.mp hY
        rw [card_map] at hXt hYt
        obtain ⟨x, hx, y, hy, hxy⟩ := hno X' Y' hXt hYt
        exact ⟨_, mem_map_of_mem _ hx, _, mem_map_of_mem _ hy,
          (adj_lr G x y).2 (by simpa using hxy)⟩
      rintro (i|j) (i'|j') h X hX Y hY hXt hYt
      · exact absurd h (adj_ll H i i')
      · exact key X Y i j' hX hY hXt hYt
      · obtain ⟨x, hx, y, hy, hxy⟩ := key Y X i' j hY hX hYt hXt
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · exact absurd h (adj_rr H j j'))
    (by
      rintro (i|j) (i'|j') huv x hx hx'
      · obtain ⟨x, h1, rfl⟩ := mem_map.mp hx
        obtain ⟨y, h2, e⟩ := mem_map.mp hx'
        obtain rfl : y = x := Sum.inl.inj e
        rcases lt_or_gt_of_ne (fun e : i = i' => huv (by rw [e])) with h | h
        · exact lt_irrefl _ (hRo _ _ h _ h1 _ h2)
        · exact lt_irrefl _ (hRo _ _ h _ h2 _ h1)
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        obtain ⟨y, _, e⟩ := mem_map.mp hx'
        exact Sum.inr_ne_inl e
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        obtain ⟨y, _, e⟩ := mem_map.mp hx'
        exact Sum.inl_ne_inr e
      · obtain ⟨x, h1, rfl⟩ := mem_map.mp hx
        obtain ⟨y, h2, e⟩ := mem_map.mp hx'
        obtain rfl : y = x := Sum.inr.inj e
        rcases lt_or_gt_of_ne (fun e : j = j' => huv (by rw [e])) with h | h
        · exact lt_irrefl _ (hCo _ _ h _ h1 _ h2)
        · exact lt_irrefl _ (hCo _ _ h _ h2 _ h1))
    (by
      intro Z hZ hZB
      have key : ∀ z ∈ Z, z ∈ S.disjSum T ∧ z ∉ X := by
        intro z hz
        obtain ⟨i|j, h⟩ := hZB z hz
        · obtain ⟨x, hx, rfl⟩ := mem_map.mp h
          have h1 := mem_filter.mp (hRS i hx)
          exact ⟨inl_mem_disjSum.mpr h1.1, h1.2⟩
        · obtain ⟨x, hx, rfl⟩ := mem_map.mp h
          have h1 := mem_filter.mp (hCT j hx)
          exact ⟨inr_mem_disjSum.mpr h1.1, h1.2⟩
      exact hX Z (disjoint_left.mpr fun z hz => (key z hz).2) (hcardV ▸ hZ)
        fun z hz => (key z hz).1)
    (a+b) univ B (by simp) (fun _ _ _ _ => mem_univ _) (fun _ => Subset.refl _)
    (by
      have hw : ∀ e : ℕ, (a+b)*t + (a+b)*e < d*t + d*e := by
        intro e
        rw [hd]
        nlinarith
      rintro (i|j) _
      · rw [hcardV, card_univ, hcardV]
        simpa [B, D, hRc] using hw (S.card/(4*(d*d)))
      · rw [hcardV, card_univ, hcardV]
        simpa [B, D, hCc] using hw (T.card/(4*(d*d))))
  have hl : ∀ i, ∃ x ∈ R i, f (.inl i) = .inl x := by
    intro i
    obtain ⟨x, hx, h⟩ := mem_map.mp (hf (.inl i) (mem_univ _))
    exact ⟨x, hx, h.symm⟩
  have hr : ∀ j, ∃ y ∈ C j, f (.inr j) = .inr y := by
    intro j
    obtain ⟨x, hx, h⟩ := mem_map.mp (hf (.inr j) (mem_univ _))
    exact ⟨x, hx, h.symm⟩
  choose p hp hp' using hl
  choose q hq hq' using hr
  refine hav ⟨p, q, fun i j h => hRo i j h _ (hp i) _ (hp j),
    fun i j h => hCo i j h _ (hq i) _ (hq j), fun i j => ?_⟩
  have h := hfG (.inl i) (mem_univ _) (.inr j) (mem_univ _)
  rw [hp', hq', adj_lr, adj_lr] at h
  exact Bool.eq_iff_iff.mpr h

/-- Ordered star forests, with components interleaved in any order. -/
lemma sparse_star {a b : ℕ} (H : Bigraph a b)
    (hstar : ¬ ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧
      H i j = true ∧ H i j' = true ∧ H i' j = true) :
    ∃ K L : ℕ, 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        ¬ Contains G (bicomplement H) →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false := by
  obtain ⟨K,L,hK,hL,h⟩ := sparse_small H
    (fun ⟨i,i',j,j',h1,h2,g1,g2,g3,_⟩ => hstar ⟨i,i',j,j',h1,h2,g1,g2,g3⟩) (by
    rintro (⟨i₁,i₂,i₃,j₁,j₂,h1,h2,h3,h4,g1,g2,g3,g4⟩|⟨j₁,j₂,j₃,i₁,i₂,h1,h2,h3,h4,g1,g2,g3,g4⟩)
    · exact hstar ⟨i₂,i₁,j₁,j₂,h1.symm,h4,g2,g3,g1⟩
    · exact hstar ⟨i₁,i₂,j₂,j₁,h4,h1.symm,g2,g1,g3⟩)
  exact ⟨K,L,hK,hL,fun m n t G S T ht hS hT ha _ hr hc =>
    h m n t G S T ht hS hT ha hr hc fun h' => absurd h' hstar⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2101.03537.R2.lean (@bravehon8690)
/-- A sparse embedding statement for `H` gives the linear bound for `H`. -/
lemma linear_of_sparse {a b : ℕ} (H : Bigraph a b)
    (h : ∃ K L : ℕ, 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        ¬ Contains G (bicomplement H) →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  obtain ⟨K,L,hK,hL,hsp⟩ := h
  let D := a*(b+1)*(2*L) + b*(2*K)^a*(2*L) + 1
  have hD : 0 < D := Nat.succ_pos _
  refine ⟨1 / (2 * (D:ℝ)), by positivity, ?_⟩
  intro m n N G hm hn ha hb
  have scale : ∀ t : ℕ, N ≤ 2*D*t → 1/(2*(D:ℝ)) * (N:ℝ) ≤ (t:ℝ) := by
    intro t h
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast h
  by_cases h0 : N = 0
  · subst N
    exact ⟨∅,∅,false,by simp,by simp,by simp⟩
  by_cases small : N < D
  · let x : Fin m := ⟨0,by omega⟩
    let y : Fin n := ⟨0,by omega⟩
    exact ⟨{x},{y},G x y,scale _ (by simp; omega),scale _ (by simp; omega),by simp⟩
  let t := N / D
  have ht : 0 < t := Nat.div_pos (by omega) hD
  have hdt : D*t ≤ N := Nat.mul_div_le N D
  have ht' : N ≤ 2*D*t := by
    have h1 := Nat.mod_add_div N D
    have h2 := Nat.mod_lt N hD
    have h3 := Nat.le_mul_of_pos_right D ht
    rw [mul_assoc]
    unfold t at *
    omega
  have hrow : a*((b+1)*(2*L*t)) ≤ m := by
    rw [← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul_right t (by unfold D; omega :
      a*(b+1)*(2*L) ≤ D)).trans (hdt.trans hm)
  have hcol : b*((2*K)^a*(2*L*t)) ≤ n := by
    rw [← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul_right t (by unfold D; omega :
      b*(2*K)^a*(2*L) ≤ D)).trans (hdt.trans hn)
  obtain ⟨S,T,c,hs,htc,hd⟩ := extract G H ha (2*K) (2*L*t)
    (by positivity) (by omega) hrow hcol
  cases c with
  | true =>
    obtain ⟨V,_,hv,hr,hcl⟩ := clean m n K G S T hK hd
    rw [mul_assoc] at hs htc
    obtain ⟨U,V',hu,hv',he⟩ := hsp m n t G S V ht (by omega) (by omega) ha hb hr hcl
    exact ⟨U,V',false,scale _ (ht'.trans (Nat.mul_le_mul_left _ hu)),
      scale _ (ht'.trans (Nat.mul_le_mul_left _ hv')),he⟩
  | false =>
    have flip : ∀ H' : Bigraph a b, Contains (bicomplement G) H' →
        Contains G (bicomplement H') := by
      rintro H' ⟨f,g,hf,hg,he⟩
      exact ⟨f,g,hf,hg,fun i j => by simpa [bicomplement] using congrArg Bool.not (he i j)⟩
    have hbb : bicomplement (bicomplement H) = H := by
      funext i j
      simp [bicomplement]
    obtain ⟨V,_,hv,hr,hcl⟩ := clean m n K (bicomplement G) S T hK
      (by simpa [bicomplement] using hd)
    rw [mul_assoc] at hs htc
    obtain ⟨U,V',hu,hv',he⟩ := hsp m n t (bicomplement G) S V ht (by omega) (by omega)
      (fun h => hb (flip H h)) (fun h => ha (by simpa [hbb] using flip _ h)) hr hcl
    exact ⟨U,V',true,scale _ (ht'.trans (Nat.mul_le_mul_left _ hu)),
      scale _ (ht'.trans (Nat.mul_le_mul_left _ hv')),
      fun i hi j hj => by simpa [bicomplement] using he i hi j hj⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_03537.main := by
  intro h1 h2 a b H hacy
  by_cases hs : ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = true ∧ H i j' = true ∧ H i' j = true
  · by_cases hs' : ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = false ∧ H i j' = false ∧ H i' j = false
    · by_cases h5 : (∃ i₁ i₂ i₃ j₁ j₂, i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ j₁ ≠ j₂ ∧
          H i₁ j₁ = true ∧ H i₂ j₁ = true ∧ H i₂ j₂ = true ∧ H i₃ j₂ = true) ∨
       (∃ j₁ j₂ j₃ i₁ i₂, j₁ ≠ j₂ ∧ j₂ ≠ j₃ ∧ j₁ ≠ j₃ ∧ i₁ ≠ i₂ ∧
          H i₁ j₁ = true ∧ H i₁ j₂ = true ∧ H i₂ j₂ = true ∧ H i₂ j₃ = true)
      · obtain ⟨K₁,L₁,hK₁,hL₁,hs₁⟩ := h2 a b H hacy hs' h5
        obtain ⟨K₂,L₂,hK₂,hL₂,hs₂⟩ := sparse_forest H hacy
        refine linear_of_sparse H ⟨max K₁ K₂, max L₁ L₂, le_max_of_le_left hK₁,
          lt_max_of_lt_left hL₁, fun m n t G S T ht hS hT ha hb hr hc => ?_⟩
        have l₁ := Nat.mul_le_mul_right t (le_max_left L₁ L₂)
        have l₂ := Nat.mul_le_mul_right t (le_max_right L₁ L₂)
        have k₁ (x : ℕ) := Nat.mul_le_mul_right x (le_max_left K₁ K₂)
        have k₂ (x : ℕ) := Nat.mul_le_mul_right x (le_max_right K₁ K₂)
        by_cases hf : (∃ Z : Fin t → Finset (Fin m ⊕ Fin n), (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
          ∀ i, (Z i).card ≤ a + b ∧ Z i ⊆ S.disjSum T ∧
            ¬ ((underlyingGraph G).induce (Z i : Set (Fin m ⊕ Fin n))).IsAcyclic)
        · exact hs₁ m n t G S T ht (l₁.trans hS) (l₁.trans hT) ha hb
            (fun i hi => (k₁ _).trans (hr i hi)) (fun j hj => (k₁ _).trans (hc j hj)) hf
        · exact hs₂ m n t G S T ht (l₂.trans hS) (l₂.trans hT) ha
            (fun i hi => (k₂ _).trans (hr i hi)) (fun j hj => (k₂ _).trans (hc j hj)) hf
      · obtain ⟨K₁,L₁,hK₁,hL₁,hs₁⟩ := h1 a b H hacy hs hs' h5
        obtain ⟨K₂,L₂,hK₂,hL₂,hs₂⟩ := sparse_small H
          (fun ⟨i,i',j,j',e1,e2,g1,g2,g3,g4⟩ => no_c4 (underlyingGraph H) hacy
            ((adj_lr H i j).2 g1) ((adj_rl H i' j).2 g3) ((adj_lr H i' j').2 g4)
            ((adj_rl H i j').2 g2) (by simpa using e1) (by simpa using e2)) h5
        refine linear_of_sparse H ⟨max K₁ K₂, max L₁ L₂, le_max_of_le_left hK₁,
          lt_max_of_lt_left hL₁, fun m n t G S T ht hS hT ha hb hr hc => ?_⟩
        have l₁ := Nat.mul_le_mul_right t (le_max_left L₁ L₂)
        have l₂ := Nat.mul_le_mul_right t (le_max_right L₁ L₂)
        have k₁ (x : ℕ) := Nat.mul_le_mul_right x (le_max_left K₁ K₂)
        have k₂ (x : ℕ) := Nat.mul_le_mul_right x (le_max_right K₁ K₂)
        by_cases hf : (∃ (p : Fin t × Bool → Fin m) (q : Fin t × Bool → Fin n), p.Injective ∧ q.Injective ∧
          (∀ x, p x ∈ S) ∧ (∀ x, q x ∈ T) ∧ ∀ i u v, G (p (i, u)) (q (i, v)) = true)
        · exact hs₁ m n t G S T ht (l₁.trans hS) (l₁.trans hT) ha hb
            (fun i hi => (k₁ _).trans (hr i hi)) (fun j hj => (k₁ _).trans (hc j hj)) hf
        · exact hs₂ m n t G S T ht (l₂.trans hS) (l₂.trans hT) ha
            (fun i hi => (k₂ _).trans (hr i hi)) (fun j hj => (k₂ _).trans (hc j hj)) fun _ => hf
    · -- the bicomplement of `H` is a star forest
      obtain ⟨ε, hε, h⟩ := linear_of_sparse (bicomplement H)
        (sparse_star (bicomplement H) (by simpa [bicomplement] using hs'))
      have hbb : bicomplement (bicomplement H) = H := by
        funext i j
        simp [bicomplement]
      exact ⟨ε, hε, fun m n N G hm hn ha hb => h m n N G hm hn hb (by rwa [hbb])⟩
  · exact linear_of_sparse H (sparse_star H hs)

end OMA.R_arxiv_2101_03537_R3

import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
An embedding of the guest gives a buffer with pairwise bounds. The vertex `y` can take the
place of `x` if the image of `y` is adjacent to the images of all neighbors of `x`. This
digraph `O` has out-degree about n/4. Three copies of the vertex set encode `O` in one
simple graph, and the regularity lemma applies to it. The reduced digraph on the good cells
is dense, so it contains a closed system of bounded size (`closed_small`), and then a
permutation of a few cells (`perm_part`). Small disjoint independent subsets of these cells
(`greedy`) are the buffer.
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

open Finset

private def PairBounds {α : Type} [DecidableEq α]
    (X W Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧ Y ⊆ W ∧ 0 < k ∧
  (∀ x ∈ X, A x ⊆ W ∧ k ≤ (A x ∩ Y).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  ∃ (L : α → ℕ) (B : Finset (α × α)) (a e : ℕ),
    0 < a ∧ (∀ x ∈ X, a ≤ L x ∧ L x ≤ (A x).card) ∧
    (∀ x ∈ X, ∀ z ∈ X, (x, z) ∉ B →
      W.card * (A x ∩ A z).card ≤ L x * L z + e) ∧
    W.card * (k ^ 2 * e + W.card ^ 2 * B.card) ≤ k ^ 3 * a ^ 2

/-- Number of pairs of the digraph `O` from `S` to `S'`. -/
def ee {n : ℕ} (O : Fin n → Finset (Fin n)) (S S' : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, (O x ∩ S').card

/-- One-directional regularity of the digraph `O` with density `l` and tolerance `q`. -/
def Rg {n : ℕ} (O : Fin n → Finset (Fin n)) (Z Z' : Finset (Fin n)) (l q : ℝ) : Prop :=
  ∀ S ⊆ Z, ∀ S' ⊆ Z', q * (Z.card : ℝ) ≤ S.card → q * (Z'.card : ℝ) ≤ S'.card →
    |(ee O S S' : ℝ) - l * (S.card * S'.card)| ≤ q * (S.card * S'.card)

private def remaining {n r : ℕ} (D : Finset (Fin n)) (p : Fin n → Fin r) (i : Fin r) :
    Finset (Fin n) :=
  Finset.univ.filter fun u => u ∉ D ∧ p u = i

private def free {n r : ℕ} (V : Fin r → Finset (Fin n)) (D : Finset (Fin n))
    (f : Fin n → Fin n) (i : Fin r) : Finset (Fin n) :=
  V i \ D.image f

private noncomputable def candidates {n : ℕ} (F H : SimpleGraph (Fin n))
    (D W : Finset (Fin n)) (f : Fin n → Fin n) (u : Fin n) : Finset (Fin n) := by
  classical
  exact W.filter fun y => ∀ v ∈ D, F.Adj u v → H.Adj y (f v)

private def PointwisePrepared {n : ℕ} (F H : SimpleGraph (Fin n)) (m : ℕ) (β κ : ℝ) : Prop :=
  ∃ (r : ℕ) (V : Fin r → Finset (Fin n))
      (D : Finset (Fin n)) (f : Fin n → Fin n) (p : Fin n → Fin r) (k : Fin r → ℕ)
      (W : Fin r → Finset (Fin n)) (A : Fin n → Finset (Fin n)),
    Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    Set.InjOn f (D : Set (Fin n)) ∧
    (∀ u ∈ D, ∀ v ∈ D, F.Adj u v → H.Adj (f u) (f v)) ∧
    (∀ u ∉ D, ∀ v ∉ D, ¬ F.Adj u v) ∧
    β * (n : ℝ) ≤ ((Finset.univ \ D).card : ℝ) ∧
    (∀ i, (free V D f i).Nonempty → κ * (m : ℝ) ≤ (k i : ℝ)) ∧
    (∀ u ∉ D, A u ⊆ candidates F H D (V (p u)) f u) ∧
    ∀ i, PairBounds (remaining D p i) (W i) (free V D f i) (k i) A

theorem pairb {n : ℕ} (O : Fin n → Finset (Fin n)) (X Y : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : Function.Injective f) (t : ℕ) (l q th : ℝ) (hX : X.card = t) (hY : Y.card = t)
    (hreg : Rg O X Y l q) (hq : 0 < q) (hqt : q ≤ th) (hth : th ≤ 1 / (8 * 400 ^ 5))
    (hl : 1 / 200 ≤ l) (ht : 2 ≤ th * t)
    (h1 : ∀ x ∈ X, (l - th) * t ≤ ((O x ∩ Y).card : ℝ))
    (h2 : ∀ y ∈ Y, (l - th) * t ≤ ((X.filter fun x => y ∈ O x).card : ℝ))
    (A : Fin n → Finset (Fin n)) (hA : ∀ x ∈ X, A x = (O x ∩ Y).image f) :
    PairBounds X (Y.image f) (Y.image f) ⌈(t : ℝ) / 400⌉₊ A := by
  classical
  have hth0 : 0 < th := hq.trans_le hqt
  have hth1 : th ≤ 1 / 100000 := hth.trans (by norm_num)
  have ht0 : (200000 : ℝ) ≤ t := by nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have htp : (0 : ℝ) < t := by linarith
  set k := ⌈(t : ℝ) / 400⌉₊ with hk
  have hk1 : (t : ℝ) / 400 ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < t / 400 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk3 : (k : ℝ) ≤ (l - th) * t := by nlinarith
  have hkp : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hkt : (k : ℝ) ≤ t := by linarith
  have hAc : ∀ x ∈ X, (A x).card = (O x ∩ Y).card := fun x hx => by
    rw [hA x hx, card_image_of_injective _ hf]
  have hAs : ∀ x ∈ X, A x ⊆ Y.image f := fun x hx => by
    rw [hA x hx]
    exact image_subset_image inter_subset_right
  have hkA : ∀ x ∈ X, k ≤ (A x).card := fun x hx => by
    rw [hAc x hx]
    exact_mod_cast hk3.trans (h1 x hx)
  have hYc : (Y.image f).card = t := by rw [card_image_of_injective _ hf, hY]
  let bad : Fin n → Finset (Fin n) := fun x => X.filter fun z =>
    (l + q) * ((O x ∩ Y).card : ℝ) < ((O z ∩ (O x ∩ Y)).card : ℝ)
  have hbad : ∀ x ∈ X, ((bad x).card : ℝ) ≤ q * t := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have h3 := h1 x hx
    have h4 : (0 : ℝ) < (O x ∩ Y).card := by nlinarith
    have h5 := hreg (bad x) (filter_subset _ _) (O x ∩ Y) inter_subset_right
      (by rw [hX]; exact hcon.le) (by rw [hY]; nlinarith)
    have hne : (bad x).Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < (bad x).card := lt_of_le_of_lt (by positivity) hcon
      exact_mod_cast this
    have h6 : ((bad x).card : ℝ) * ((l + q) * ((O x ∩ Y).card : ℝ)) <
        (ee O (bad x) (O x ∩ Y) : ℝ) := by
      rw [ee, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum_of_nonempty hne fun z hz => (mem_filter.1 hz).2
    have h7 := (abs_le.1 h5).2
    nlinarith
  let B : Finset (Fin n × Fin n) := X.biUnion fun x => (bad x).image (Prod.mk x)
  have hB : (B.card : ℝ) ≤ q * t ^ 2 := by
    have h3 : (B.card : ℝ) ≤ ∑ x ∈ X, (((bad x).image (Prod.mk x)).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h3.trans ((sum_le_card_nsmul X _ (q * t) fun x hx => ?_).trans ?_)
    · exact le_trans (by exact_mod_cast card_image_le) (hbad x hx)
    · rw [hX, nsmul_eq_mul]
      exact le_of_eq (by ring)
  refine ⟨by rw [hX, hYc], subset_rfl, hkp, fun x hx => ⟨hAs x hx, ?_⟩, ?_,
    fun x => (A x).card, B, k, ⌈2 * th * t ^ 2⌉₊, hkp, fun x hx => ⟨hkA x hx, le_rfl⟩, ?_, ?_⟩
  · rw [inter_eq_left.2 (hAs x hx)]
    exact hkA x hx
  · intro y hy
    obtain ⟨y, hy', rfl⟩ := mem_image.1 hy
    have h3 : (X.filter fun x => f y ∈ A x) = X.filter fun x => y ∈ O x := by
      refine filter_congr fun x hx => ?_
      rw [hA x hx, mem_image]
      constructor
      · rintro ⟨z, hz, hzy⟩
        rw [← hf hzy]
        exact (mem_inter.1 hz).1
      · exact fun h => ⟨y, mem_inter.2 ⟨h, hy'⟩, rfl⟩
    rw [h3]
    exact_mod_cast hk3.trans (h2 y hy')
  · intro x hx z hz hxz
    have h3 : z ∉ bad x := fun h => hxz (mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ h⟩)
    have h4 : ((O z ∩ (O x ∩ Y)).card : ℝ) ≤ (l + q) * ((O x ∩ Y).card : ℝ) := by
      by_contra h
      push Not at h
      exact h3 (mem_filter.2 ⟨hz, h⟩)
    have h5 : (A x ∩ A z).card = (O z ∩ (O x ∩ Y)).card := by
      rw [hA x hx, hA z hz, ← image_inter _ _ hf, card_image_of_injective _ hf]
      congr 1
      ext w
      simp only [mem_inter]
      tauto
    have h6 := h1 z hz
    have h7 : ((O x ∩ Y).card : ℝ) ≤ t := by
      rw [← hY]
      exact_mod_cast card_le_card inter_subset_right
    have h8 : 2 * th * (t : ℝ) ^ 2 ≤ ⌈2 * th * (t : ℝ) ^ 2⌉₊ := Nat.le_ceil _
    have h9 : (0 : ℝ) ≤ (O x ∩ Y).card := Nat.cast_nonneg _
    rw [hYc, h5]
    show _ ≤ (A x).card * (A z).card + _
    rw [hAc x hx, hAc z hz]
    have h10 : (t : ℝ) * ((O z ∩ (O x ∩ Y)).card : ℝ) ≤
        ((O x ∩ Y).card : ℝ) * ((O z ∩ Y).card : ℝ) + ⌈2 * th * (t : ℝ) ^ 2⌉₊ := by
      have a1 := mul_le_mul_of_nonneg_left h4 htp.le
      have a2 := mul_le_mul_of_nonneg_left h6 h9
      have a3 : (q + th) * t * ((O x ∩ Y).card : ℝ) ≤ (2 * th) * t * t :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) htp.le) h7 h9 (by positivity)
      nlinarith
    exact_mod_cast h10
  · rw [hYc]
    have h3 : (⌈2 * th * (t : ℝ) ^ 2⌉₊ : ℝ) ≤ 3 * th * t ^ 2 := by
      have := Nat.ceil_lt_add_one (a := 2 * th * (t : ℝ) ^ 2) (by positivity)
      nlinarith
    have h4 : (k : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hkt 2
    have h5 : ((t : ℝ) / 400) ^ 5 ≤ k ^ 5 := pow_le_pow_left₀ (by positivity) hk1 5
    have h6 : (k : ℝ) ^ 2 * ⌈2 * th * (t : ℝ) ^ 2⌉₊ ≤ t ^ 2 * (3 * th * t ^ 2) :=
      mul_le_mul h4 h3 (Nat.cast_nonneg _) (by positivity)
    have h7 : (t : ℝ) ^ 2 * (B.card : ℝ) ≤ t ^ 2 * (th * t ^ 2) :=
      mul_le_mul_of_nonneg_left (hB.trans (by gcongr)) (by positivity)
    have h8 : (t : ℝ) * (k ^ 2 * ⌈2 * th * (t : ℝ) ^ 2⌉₊ + t ^ 2 * B.card) ≤ k ^ 3 * k ^ 2 := by
      calc _ ≤ (t : ℝ) * (t ^ 2 * (3 * th * t ^ 2) + t ^ 2 * (th * t ^ 2)) := by gcongr
        _ = 4 * th * t ^ 5 := by ring
        _ ≤ 4 * (1 / (8 * 400 ^ 5)) * t ^ 5 := by gcongr
        _ ≤ (t / 400) ^ 5 := by
            rw [div_pow]
            have : (0 : ℝ) ≤ t ^ 5 := by positivity
            linarith
        _ ≤ _ := h5.trans (le_of_eq (by ring))
    exact_mod_cast h8

theorem closed_small (c : ℝ) (hc : 0 < c) : ∃ M : ℕ, 0 < M ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] [Nonempty V] (O : V → Finset V), (∀ v, v ∉ O v) →
    (∀ v, c * (Fintype.card V : ℝ) ≤ (O v).card) →
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ M ∧ ∀ v ∈ S, ∃ w ∈ S, w ∈ O v := by
  classical
  let r : ℝ := 1 - min c (1 / 2)
  have hr0 : 1 / 2 ≤ r := by
    have := min_le_right c (1 / 2)
    show 1 / 2 ≤ 1 - min c (1 / 2)
    linarith
  have hr1 : r < 1 := by
    have : 0 < min c (1 / 2) := lt_min hc (by norm_num)
    show 1 - min c (1 / 2) < 1
    linarith
  have hrc : 1 - c ≤ r := by
    have := min_le_left c (1 / 2)
    show 1 - c ≤ 1 - min c (1 / 2)
    linarith
  have hlim := tendsto_self_mul_const_pow_of_lt_one (r := r) (by linarith) hr1
  obtain ⟨u, hu⟩ := ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨u, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
  have hu1 : ((u + 1 : ℕ) : ℝ) * r ^ u < 1 := by
    have h1 := hu.1
    rw [pow_succ] at h1
    have h2 : (0 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) * r ^ u := by positivity
    nlinarith
  refine ⟨u + 1, by omega, ?_⟩
  intro V _ _ _ O hself hdeg
  obtain ⟨N, hNe⟩ : ∃ N : ℝ, N = Fintype.card V := ⟨_, rfl⟩
  have hN : 0 < N := by
    rw [hNe]
    exact Nat.cast_pos.2 Fintype.card_pos
  let bad : Fin (u + 1) → Finset (Fin (u + 1) → V) := fun i =>
    univ.filter fun x => ∀ j : Fin u, x (i.succAbove j) ∉ O (x i)
  have hbad : ∀ i, ((bad i).card : ℝ) ≤ N * (r * N) ^ u := by
    intro i
    have h1 : (bad i).card ≤ (univ.sigma fun a : V =>
        Fintype.piFinset fun _ : Fin u => (O a)ᶜ).card := by
      refine card_le_card_of_injOn (fun x => ⟨x i, fun j => x (i.succAbove j)⟩) ?_ ?_
      · intro x hx
        have hx := (mem_filter.1 (mem_coe.1 hx)).2
        refine mem_coe.2 (mem_sigma.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩)
        exact mem_compl.2 (hx j)
      · intro x _ y _ hxy
        have h1 : x i = y i := congrArg Sigma.fst hxy
        have h2 : (fun j => x (i.succAbove j)) = fun j => y (i.succAbove j) := by
          simpa only [Sigma.mk.injEq, heq_eq_eq] using (Sigma.mk.inj_iff.1 hxy).2
        funext j
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
        · exact h1
        · exact congrFun h2 k
    refine le_trans (Nat.cast_le.2 h1) ?_
    rw [card_sigma, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ ((r * N) ^ u) fun a _ => ?_).trans ?_
    · rw [Fintype.card_piFinset_const, Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      have h2 : ((O a)ᶜ.card : ℝ) + (O a).card = N := by
        rw [hNe]
        exact_mod_cast card_compl_add_card (O a)
      have h3 : c * N ≤ (O a).card := hNe ▸ hdeg a
      nlinarith
    · rw [nsmul_eq_mul, card_univ, hNe]
  have hex : ∃ x : Fin (u + 1) → V, ∀ i, x ∉ bad i := by
    by_contra hcon
    push Not at hcon
    have h1 : (univ : Finset (Fin (u + 1) → V)) ⊆ univ.biUnion bad := fun x _ =>
      let ⟨i, hi⟩ := hcon x
      mem_biUnion.2 ⟨i, mem_univ _, hi⟩
    have h2 : ((univ : Finset (Fin (u + 1) → V)).card : ℝ) ≤ ∑ i, ((bad i).card : ℝ) := by
      exact_mod_cast (card_le_card h1).trans card_biUnion_le
    have h3 := h2.trans (sum_le_card_nsmul _ _ _ fun i _ => hbad i)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← hNe, mul_pow, pow_succ] at h3
    have h4 : (0 : ℝ) < N ^ u * N := by positivity
    have h5 : N ^ u * N ≤ (((u + 1 : ℕ) : ℝ) * r ^ u) * (N ^ u * N) :=
      h3.trans (le_of_eq (by ring))
    nlinarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨univ.image x, univ_nonempty.image _, card_image_le.trans (by simp), ?_⟩
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  have h1 := hx i
  simp only [bad, mem_filter, mem_univ, true_and, not_forall, not_not] at h1
  obtain ⟨j, hj⟩ := h1
  exact ⟨_, mem_image_of_mem _ (mem_univ _), hj⟩

theorem closed_small' (c : ℝ) (hc : 0 < c) : ∃ M : ℕ, 0 < M ∧ ∀ (V : Type)
    [DecidableEq V] (I : Finset V) (E : V → Finset V), I.Nonempty →
    (∀ v ∈ I, E v ⊆ I ∧ v ∉ E v ∧ c * (I.card : ℝ) ≤ (E v).card) →
    ∃ S ⊆ I, S.Nonempty ∧ S.card ≤ M ∧ ∀ v ∈ S, ∃ w ∈ S, w ∈ E v := by
  classical
  obtain ⟨M, hM, h⟩ := closed_small c hc
  refine ⟨M, hM, ?_⟩
  intro V _ I E hI hE
  have : Nonempty I := hI.to_subtype
  obtain ⟨S, hS, hSM, hS2⟩ := h I (fun v => (E v).subtype (· ∈ I))
    (fun v hv => (hE v v.2).2.1 (mem_subtype.1 hv))
    (fun v => by
      have h1 : ((E v).subtype (· ∈ I)).card = (E v).card := by
        rw [card_subtype, filter_true_of_mem fun x hx => (hE v v.2).1 hx]
      rw [h1, Fintype.card_coe]
      exact (hE v v.2).2.2)
  refine ⟨S.map (Function.Embedding.subtype _), ?_, hS.map, by rwa [card_map], ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    obtain ⟨w, hw, hwy⟩ := hS2 y hy
    exact ⟨w, mem_map_of_mem _ hw, mem_subtype.1 hwy⟩

theorem perm_part {V : Type} [DecidableEq V] (g : V → V) : ∀ (m : ℕ) (S : Finset V), S.card ≤ m →
    S.Nonempty → (∀ v ∈ S, g v ∈ S) →
    ∃ P ⊆ S, P.Nonempty ∧ Set.InjOn g (P : Set V) ∧ P.image g = P := by
  intro m
  induction m with
  | zero =>
    intro S hS hne
    exact absurd (card_pos.2 hne) (by omega)
  | succ m ih =>
    intro S hS hne hg
    have hsub : S.image g ⊆ S := image_subset_iff.2 hg
    by_cases h : S.image g = S
    · exact ⟨S, subset_rfl, hne, card_image_iff.1 (by rw [h]), h⟩
    · have h1 := card_lt_card (hsub.ssubset_of_ne h)
      obtain ⟨P, hP, h2⟩ := ih (S.image g) (by omega) (hne.image _)
        (fun v hv => mem_image_of_mem _ (hsub hv))
      exact ⟨P, hP.trans hsub, h2⟩

theorem pick {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (hF : ∀ u, F.degree u ≤ 3)
    (U Z : Finset (Fin n)) : ∀ t : ℕ, 4 * U.card + 4 * t ≤ Z.card →
    ∃ T ⊆ Z, T.card = t ∧ (∀ a ∈ T, a ∉ U ∧ ∀ b ∈ U, ¬ F.Adj a b) ∧
      ∀ a ∈ T, ∀ b ∈ T, ¬ F.Adj a b := by
  classical
  intro t
  induction t with
  | zero => exact fun _ => ⟨∅, empty_subset _, rfl, by simp, by simp⟩
  | succ t ih =>
    intro h
    obtain ⟨T, hT, hTc, h1, h2⟩ := ih (by omega)
    let Bl := (U ∪ T).biUnion fun u => insert u (F.neighborFinset u)
    have hBl : Bl.card ≤ (U ∪ T).card * 4 := by
      refine card_biUnion_le_card_mul _ _ _ fun u _ => ?_
      have := hF u
      rw [← F.card_neighborFinset_eq_degree] at this
      exact (card_insert_le _ _).trans (by omega)
    have hU : (U ∪ T).card ≤ U.card + t := hTc ▸ card_union_le _ _
    obtain ⟨z, hz, hzB⟩ := exists_mem_notMem_of_card_lt_card (s := Bl) (t := Z) (by omega)
    have hz1 : ∀ u ∈ U ∪ T, z ≠ u ∧ ¬ F.Adj u z := by
      intro u hu
      have h3 : z ∉ insert u (F.neighborFinset u) := fun h3 => hzB (mem_biUnion.2 ⟨u, hu, h3⟩)
      rw [mem_insert, not_or, F.mem_neighborFinset] at h3
      exact h3
    have hzT : z ∉ T := fun h => (hz1 z (mem_union_right _ h)).1 rfl
    refine ⟨insert z T, insert_subset hz hT, by rw [card_insert_of_notMem hzT, hTc], ?_, ?_⟩
    · intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact ⟨fun h => (hz1 a (mem_union_left _ h)).1 rfl,
          fun b hb hab => (hz1 b (mem_union_left _ hb)).2 hab.symm⟩
      · exact h1 a ha
    · intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact F.loopless.irrefl _ hab
      · exact (hz1 b (mem_union_right _ hb')).2 hab.symm
      · exact (hz1 a (mem_union_right _ ha')).2 hab
      · exact h2 a ha' b hb' hab

theorem greedy {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (hF : ∀ u, F.degree u ≤ 3)
    {V : Type} [DecidableEq V] (Z : V → Finset (Fin n)) (t N : ℕ) (P : Finset V) :
    P.card ≤ N → (∀ v ∈ P, 4 * (N * t) ≤ (Z v).card) →
    ∃ T : V → Finset (Fin n), (∀ v ∈ P, T v ⊆ Z v ∧ (T v).card = t) ∧
      (∀ v ∈ P, ∀ w ∈ P, v ≠ w → Disjoint (T v) (T w)) ∧
      ∀ v ∈ P, ∀ w ∈ P, ∀ a ∈ T v, ∀ b ∈ T w, ¬ F.Adj a b := by
  classical
  induction P using Finset.induction_on with
  | empty => exact fun _ _ => ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | insert v P hv ih =>
    intro hN hZ
    rw [card_insert_of_notMem hv] at hN
    obtain ⟨T, h1, h2, h3⟩ := ih (by omega) fun w hw => hZ w (mem_insert_of_mem hw)
    have hU : (P.biUnion T).card ≤ P.card * t :=
      card_biUnion_le_card_mul _ _ _ fun w hw => (h1 w hw).2.le
    have h4 : (P.card + 1) * t ≤ N * t := Nat.mul_le_mul_right _ hN
    have h5 := hZ v (mem_insert_self _ _)
    obtain ⟨T₀, a1, a2, a3, a4⟩ := pick F hF (P.biUnion T) (Z v) t (by nlinarith)
    have hne : ∀ w ∈ P, w ≠ v := fun w hw h => hv (h ▸ hw)
    refine ⟨Function.update T v T₀, ?_, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · rw [Function.update_self]
        exact ⟨a1, a2⟩
      · rw [Function.update_of_ne (hne w hw)]
        exact h1 w hw
    · have h6 : ∀ w ∈ P, Disjoint T₀ (T w) := fun w hw => disjoint_left.2 fun a ha hb =>
        (a3 a ha).1 (mem_biUnion.2 ⟨w, hw, hb⟩)
      intro w hw x hx hwx
      rcases mem_insert.1 hw with rfl | hw' <;> rcases mem_insert.1 hx with rfl | hx'
      · exact absurd rfl hwx
      · rw [Function.update_self, Function.update_of_ne (hne x hx')]
        exact h6 x hx'
      · rw [Function.update_self, Function.update_of_ne (hne w hw')]
        exact (h6 w hw').symm
      · rw [Function.update_of_ne (hne w hw'), Function.update_of_ne (hne x hx')]
        exact h2 w hw' x hx' hwx
    · have h6 : ∀ w ∈ P, ∀ a ∈ T₀, ∀ b ∈ T w, ¬ F.Adj a b := fun w hw a ha b hb =>
        (a3 a ha).2 b (mem_biUnion.2 ⟨w, hw, hb⟩)
      intro w hw x hx a ha b hb hab
      rcases mem_insert.1 hw with rfl | hw' <;> rcases mem_insert.1 hx with rfl | hx'
      · rw [Function.update_self] at ha hb
        exact a4 a ha b hb hab
      · rw [Function.update_self] at ha
        rw [Function.update_of_ne (hne x hx')] at hb
        exact h6 x hx' a ha b hb hab
      · rw [Function.update_self] at hb
        rw [Function.update_of_ne (hne w hw')] at ha
        exact h6 w hw' b hb a ha hab.symm
      · rw [Function.update_of_ne (hne w hw')] at ha
        rw [Function.update_of_ne (hne x hx')] at hb
        exact h3 w hw' x hx' a ha b hb hab

/-- Three copies of the vertex set; `O` goes from each copy to the next one. -/
def Ga {n : ℕ} (O : Fin n → Finset (Fin n)) : SimpleGraph (Fin n × Fin 3) :=
  SimpleGraph.fromRel fun p r => r.2 = p.2 + 1 ∧ r.1 ∈ O p.1

/-- The part of `C` in copy `a`. -/
def cell {n : ℕ} (C : Finset (Fin n × Fin 3)) (a : Fin 3) : Finset (Fin n) :=
  (C.filter fun p => p.2 = a).image Prod.fst

theorem mem_cell {n : ℕ} (C : Finset (Fin n × Fin 3)) (a : Fin 3) (x : Fin n) :
    x ∈ cell C a ↔ (x, a) ∈ C := by
  simp only [cell, mem_image, mem_filter, Prod.exists, exists_and_right, exists_eq_right]

theorem fin3 (a : Fin 3) : a ≠ a + 1 ∧ a ≠ a + 1 + 1 := by
  revert a
  decide

theorem Ga_adj {n : ℕ} (O : Fin n → Finset (Fin n)) (x y : Fin n) (a : Fin 3) :
    (Ga O).Adj (x, a) (y, a + 1) ↔ y ∈ O x := by
  simp only [Ga, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact h
    · exact absurd h (fin3 a).2
  · exact fun h => ⟨fun h1 => (fin3 a).1 (congrArg Prod.snd h1), Or.inl ⟨trivial, h⟩⟩

theorem inter {n : ℕ} (O : Fin n → Finset (Fin n)) [DecidableRel (Ga O).Adj]
    (S S' : Finset (Fin n)) (a : Fin 3) :
    ((Ga O).interedges (S ×ˢ {a}) (S' ×ˢ {a + 1})).card = ee O S S' := by
  classical
  rw [ee, ← card_sigma]
  symm
  refine card_bij (fun p _ => ((p.1, a), (p.2, a + 1))) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_sigma.1 hp
    obtain ⟨h2, h3⟩ := mem_inter.1 h2
    rw [SimpleGraph.mem_interedges_iff]
    exact ⟨by simp [h1], by simp [h3], (Ga_adj O _ _ a).2 h2⟩
  · rintro ⟨x, y⟩ _ ⟨z, w⟩ _ h
    simp only [Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rintro ⟨⟨x, b⟩, ⟨y, c⟩⟩ h
    rw [SimpleGraph.mem_interedges_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [mem_product, mem_singleton] at h1 h2
    obtain ⟨h1, rfl⟩ := h1
    obtain ⟨h2, rfl⟩ := h2
    exact ⟨⟨x, y⟩, mem_sigma.2 ⟨h1, mem_inter.2 ⟨(Ga_adj O _ _ _).1 h3, h2⟩⟩, rfl⟩

theorem dens {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) :
    (G.edgeDensity s t : ℝ) * (s.card * t.card) = ((G.interedges s t).card : ℝ) := by
  have h1 : (G.edgeDensity s t : ℚ) * (s.card * t.card) = ((G.interedges s t).card : ℚ) := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp [SimpleGraph.interedges, Rel.interedges]
    rw [← SimpleGraph.card_interedges_div_card]
    have := hs.card_pos
    have := ht.card_pos
    field_simp
  exact_mod_cast h1

/-- Uniform parts give one-directional regular cells. -/
theorem cell_reg {n : ℕ} (O : Fin n → Finset (Fin n)) [DecidableRel (Ga O).Adj]
    (C C' : Finset (Fin n × Fin 3)) (a : Fin 3) (η q : ℝ) (hη : 0 < η) (hηq : η ≤ q / 100)
    (hq : q ≤ 1 / 10)
    (hC : C.Nonempty) (hC' : C'.Nonempty) (hu : (Ga O).IsUniform η C C')
    (h1 : 1 / 100 * (C.card : ℝ) ≤ (cell C a).card)
    (h2 : 1 / 100 * (C'.card : ℝ) ≤ (cell C' (a + 1)).card)
    (h3 : 1 / 100 * (((cell C a).card : ℝ) * (cell C' (a + 1)).card) <
      ee O (cell C a) (cell C' (a + 1))) :
    1 / 200 ≤ ((Ga O).edgeDensity C C' : ℝ) ∧
      Rg O (cell C a) (cell C' (a + 1)) ((Ga O).edgeDensity C C' : ℝ) q := by
  have c1 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have c2 : (0 : ℝ) < C'.card := by exact_mod_cast hC'.card_pos
  have key : ∀ S ⊆ cell C a, ∀ S' ⊆ cell C' (a + 1), η * C.card ≤ S.card → η * C'.card ≤ S'.card →
      |(ee O S S' : ℝ) - ((Ga O).edgeDensity C C' : ℝ) * (S.card * S'.card)| ≤
        η * (S.card * S'.card) := by
    intro S hS S' hS' h4 h5
    have e1 : (S ×ˢ {a} : Finset (Fin n × Fin 3)).card = S.card := by simp
    have e2 : (S' ×ˢ {a + 1} : Finset (Fin n × Fin 3)).card = S'.card := by simp
    have h6 := hu (s' := S ×ˢ {a}) (t' := S' ×ˢ {a + 1})
      (fun p hp => by
        obtain ⟨p1, p2⟩ := mem_product.1 hp
        have := (mem_cell C a p.1).1 (hS p1)
        rwa [← mem_singleton.1 p2] at this)
      (fun p hp => by
        obtain ⟨p1, p2⟩ := mem_product.1 hp
        have := (mem_cell C' (a + 1) p.1).1 (hS' p1)
        rwa [← mem_singleton.1 p2] at this)
      (by rw [e1]; linarith) (by rw [e2]; linarith)
    have h7 := dens (Ga O) (S ×ˢ {a}) (S' ×ˢ {a + 1})
    rw [inter, e1, e2] at h7
    have h8 : (0 : ℝ) ≤ S.card * S'.card := by positivity
    rw [← h7, ← sub_mul, abs_mul, abs_of_nonneg h8]
    exact mul_le_mul_of_nonneg_right h6.le h8
  have hη1 : η ≤ 1 / 100 := by linarith
  constructor
  · have h4 := key _ subset_rfl _ subset_rfl (by nlinarith) (by nlinarith)
    have h5 := (abs_le.1 h4).2
    have h6 : (0 : ℝ) < (cell C a).card * (cell C' (a + 1)).card := by
      apply mul_pos <;> linarith
    by_contra hcon
    push Not at hcon
    have hh : η ≤ 1 / 200 := by linarith
    have a1 := mul_le_mul_of_nonneg_right hh h6.le
    have a2 := mul_le_mul_of_nonneg_right hcon.le h6.le
    linarith
  · intro S hS S' hS' h4 h5
    refine (key S hS S' hS' ?_ ?_).trans ?_
    · nlinarith
    · nlinarith
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem cells (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1 / 10) : ∃ K : ℕ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ O : Fin n → Finset (Fin n), (∀ x, n ≤ 5 * (O x).card) →
    ∃ (I : Finset (Finset (Fin n × Fin 3) × Fin 3))
      (Z : Finset (Fin n × Fin 3) × Fin 3 → Finset (Fin n))
      (E : Finset (Fin n × Fin 3) × Fin 3 → Finset (Finset (Fin n × Fin 3) × Fin 3))
      (l : Finset (Fin n × Fin 3) × Fin 3 → Finset (Fin n × Fin 3) × Fin 3 → ℝ),
      I.Nonempty ∧ (∀ v ∈ I, E v ⊆ I ∧ v ∉ E v ∧ 1 / 150 * (I.card : ℝ) ≤ (E v).card) ∧
      (∀ v ∈ I, (n : ℝ) ≤ K * (Z v).card) ∧
      (∀ v ∈ I, ∀ w ∈ I, ((Z v).card : ℝ) ≤ 200 * (Z w).card) ∧
      ∀ v ∈ I, ∀ w ∈ E v, 1 / 200 ≤ l v w ∧ Rg O (Z v) (Z w) (l v w) q := by
  classical
  obtain ⟨η, hη, hηq, hη6⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ q / 100 ∧ η ≤ 1 / 1000000 :=
    ⟨min (q / 100) (1 / 1000000), by positivity, min_le_left _ _, min_le_right _ _⟩
  let Bd := SzemerediRegularity.bound η 1000
  refine ⟨200 * (Bd + 1), by positivity, 1000, ?_⟩
  intro n hn O hO
  have hN : Fintype.card (Fin n × Fin 3) = 3 * n := by simp [mul_comm]
  obtain ⟨P, hPe, hPl, hPb, hPu⟩ := szemeredi_regularity (Ga O) hη
    (show 1000 ≤ Fintype.card (Fin n × Fin 3) by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = P.parts.card := ⟨_, rfl⟩
  rw [← hk] at hPl hPb
  have hn0 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (1000 : ℝ) ≤ k := by exact_mod_cast hPl
  have hkB : (k : ℝ) ≤ Bd + 1 := by
    have : (k : ℝ) ≤ Bd := by exact_mod_cast hPb
    linarith
  have huc : (univ : Finset (Fin n × Fin 3)).card = 3 * n := by rw [card_univ, hN]
  have hkn : k ≤ 3 * n := by rw [hk, ← huc]; exact P.card_parts_le_card
  -- sizes of the parts
  have hup : ∀ C ∈ P.parts, (C.card : ℝ) * k ≤ 6 * n := by
    intro C hC
    have h1 := hPe.card_part_le_average_add_one hC
    rw [← hk, huc] at h1
    have h2 : 3 * n / k * k ≤ 3 * n := Nat.div_mul_le_self _ _
    have h3 : C.card * k ≤ 6 * n := by nlinarith
    exact_mod_cast h3
  have hlo : ∀ C ∈ P.parts, (3 : ℝ) * n ≤ 2 * (C.card * k) := by
    intro C hC
    have h1 := hPe.average_le_card_part hC
    rw [← hk, huc] at h1
    have h2 : 3 * n < (3 * n / k + 1) * k := by
      have e1 := Nat.div_add_mod (3 * n) k
      have e2 := Nat.mod_lt (3 * n) (show 0 < k by omega)
      nlinarith
    have h3 : 1 ≤ 3 * n / k := (Nat.one_le_div_iff (by omega)).2 hkn
    have h4 : 3 * n ≤ 2 * (C.card * k) := by nlinarith
    exact_mod_cast h4
  have hcmp : ∀ C ∈ P.parts, ∀ C' ∈ P.parts, (C.card : ℝ) ≤ 2 * C'.card := by
    intro C hC C' hC'
    have h1 := hPe.card_part_le_average_add_one hC
    have h2 := hPe.average_le_card_part hC'
    have h3 := (P.nonempty_of_mem_parts hC').card_pos
    have h4 : C.card ≤ 2 * C'.card := by omega
    exact_mod_cast h4
  have hpos : ∀ C ∈ P.parts, (0 : ℝ) < C.card := fun C hC => by
    exact_mod_cast (P.nonempty_of_mem_parts hC).card_pos
  -- irregular partners
  let irr : Finset (Fin n × Fin 3) → Finset (Finset (Fin n × Fin 3)) := fun C =>
    P.parts.filter fun C' => C ≠ C' ∧ ¬ (Ga O).IsUniform η C C'
  let Big := P.parts.filter fun C => 1 / 1000 * (k : ℝ) < (irr C).card
  have hBig : (Big.card : ℝ) ≤ 1 / 1000 * k := by
    have h1 : (Big.sigma irr).card ≤ (P.nonUniforms (Ga O) η).card := by
      refine card_le_card_of_injOn (fun s => (s.1, s.2)) ?_ ?_
      · intro s hs
        obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hs)
        obtain ⟨h2, h3, h4⟩ := mem_filter.1 h2
        exact mem_coe.2 ((P.mk_mem_nonUniforms _).2 ⟨(mem_filter.1 h1).1, h2, h3, h4⟩)
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    have h2 : ((Big.sigma irr).card : ℝ) ≤ (k : ℝ) * k * η := by
      refine le_trans (Nat.cast_le.2 h1) (le_trans hPu ?_)
      rw [← hk]
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      exact_mod_cast Nat.mul_le_mul_left k (Nat.sub_le k 1)
    rw [card_sigma, Nat.cast_sum] at h2
    have h3 := card_nsmul_le_sum Big (fun C => ((irr C).card : ℝ)) (1 / 1000 * k)
      fun C hC => (mem_filter.1 hC).2.le
    rw [nsmul_eq_mul] at h3
    have h4 : (Big.card : ℝ) * (1 / 1000 * k) ≤ (k : ℝ) * k * (1 / 1000000) :=
      (h3.trans h2).trans (mul_le_mul_of_nonneg_left hη6 (by positivity))
    nlinarith
  let I : Finset (Finset (Fin n × Fin 3) × Fin 3) := (P.parts ×ˢ univ).filter fun v =>
    v.1 ∉ Big ∧ 1 / 100 * (v.1.card : ℝ) ≤ (cell v.1 v.2).card
  have hI : ∀ v, v ∈ I ↔ v.1 ∈ P.parts ∧ v.1 ∉ Big ∧
      1 / 100 * (v.1.card : ℝ) ≤ (cell v.1 v.2).card := fun v => by simp [I]
  let E : Finset (Fin n × Fin 3) × Fin 3 → Finset (Finset (Fin n × Fin 3) × Fin 3) := fun v =>
    I.filter fun w => w.2 = v.2 + 1 ∧ w.1 ≠ v.1 ∧ w.1 ∉ irr v.1 ∧
      1 / 100 * (((cell v.1 v.2).card : ℝ) * (cell w.1 w.2).card) <
        ee O (cell v.1 v.2) (cell w.1 w.2)
  have hIc : (I.card : ℝ) ≤ 3 * k := by
    have h1 : I.card ≤ k * 3 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product, ← hk, card_univ, Fintype.card_fin]
    have h2 : (I.card : ℝ) ≤ k * 3 := by exact_mod_cast h1
    linarith
  refine ⟨I, fun v => cell v.1 v.2, E, fun v w => ((Ga O).edgeDensity v.1 w.1 : ℝ),
    ?_, ?_, ?_, ?_, ?_⟩
  · -- a good part has a large cell
    obtain ⟨C, hC, hCB⟩ : ∃ C ∈ P.parts, C ∉ Big := by
      refine exists_mem_notMem_of_card_lt_card ?_
      rw [← hk]
      have : (Big.card : ℝ) < k := by linarith
      exact_mod_cast this
    have h1 : C.card ≤ ∑ a : Fin 3, (cell C a).card := by
      rw [card_eq_sum_card_fiberwise (s := C) (t := (univ : Finset (Fin 3))) (f := Prod.snd)
        fun _ _ => mem_coe.2 (mem_univ _)]
      refine sum_le_sum fun a _ => ?_
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        obtain ⟨p1, p2⟩ := mem_filter.1 (mem_coe.1 hp)
        refine mem_coe.2 ((mem_cell C a p.1).2 ?_)
        rw [← p2]
        exact p1
      · intro p hp r hr h
        exact Prod.ext h ((mem_filter.1 (mem_coe.1 hp)).2.trans
          (mem_filter.1 (mem_coe.1 hr)).2.symm)
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have h2 : ∀ a : Fin 3, ((cell C a).card : ℝ) < 1 / 100 * C.card := by
      intro a
      by_contra h3
      push Not at h3
      have : (C, a) ∈ I := (hI _).2 ⟨hC, hCB, h3⟩
      rw [hcon] at this
      exact absurd this (notMem_empty _)
    have h3 : (C.card : ℝ) ≤ ∑ a : Fin 3, ((cell C a).card : ℝ) := by exact_mod_cast h1
    rw [Fin.sum_univ_three] at h3
    linarith [h2 0, h2 1, h2 2, hpos C hC]
  · rintro ⟨C, a⟩ hv
    obtain ⟨v1, v2, v3⟩ := (hI _).1 hv
    refine ⟨filter_subset _ _, fun h => (mem_filter.1 h).2.2.1 rfl, ?_⟩
    simp only at v1 v2 v3
    have hZ : (0 : ℝ) < (cell C a).card := by linarith [hpos C v1]
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (cell C a).card := ⟨_, rfl⟩
    let X := ((E (C, a)).image Prod.fst) ∪ irr C ∪ {C} ∪ Big
    have hX : (X.card : ℝ) ≤ (E (C, a)).card + 1 / 1000 * k + 1 + 1 / 1000 * k := by
      have h1 : X.card ≤ (E (C, a)).card + (irr C).card + 1 + Big.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
      have h2 : ((irr C).card : ℝ) ≤ 1 / 1000 * k := by
        by_contra h
        push Not at h
        exact v2 (mem_filter.2 ⟨v1, h⟩)
      have h3 : (X.card : ℝ) ≤ (E (C, a)).card + (irr C).card + 1 + Big.card := by
        exact_mod_cast h1
      linarith
    have hterm : ∀ C' ∈ P.parts, (ee O (cell C a) (cell C' (a + 1)) : ℝ) ≤
        z * ((if C' ∈ X then (6 * n / k : ℝ) else 0) + 1 / 100 * C'.card) := by
      intro C' hC'
      have hcc : ((cell C' (a + 1)).card : ℝ) ≤ C'.card := by
        exact_mod_cast card_image_le.trans (card_filter_le _ _)
      have htriv : (ee O (cell C a) (cell C' (a + 1)) : ℝ) ≤ z * (cell C' (a + 1)).card := by
        have : ee O (cell C a) (cell C' (a + 1)) ≤ (cell C a).card * (cell C' (a + 1)).card :=
          (sum_le_card_nsmul _ _ _ fun x _ => card_le_card inter_subset_right).trans
            (by rw [smul_eq_mul])
        rw [hz]
        exact_mod_cast this
      have hz0 : 0 ≤ z := hz ▸ hZ.le
      by_cases hCX : C' ∈ X
      · rw [if_pos hCX]
        refine htriv.trans (mul_le_mul_of_nonneg_left ?_ hz0)
        have h1 : (C'.card : ℝ) ≤ 6 * n / k := by
          rw [le_div_iff₀ (by linarith)]
          exact hup C' hC'
        have := hpos C' hC'
        linarith
      · rw [if_neg hCX, zero_add]
        simp only [X, mem_union, mem_singleton, not_or] at hCX
        obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := hCX
        by_cases hs : 1 / 100 * (C'.card : ℝ) ≤ (cell C' (a + 1)).card
        · have h1 : (C', a + 1) ∈ I := (hI _).2 ⟨hC', x4, hs⟩
          have h2 : ¬ (1 / 100 * (((cell C a).card : ℝ) * (cell C' (a + 1)).card) <
              ee O (cell C a) (cell C' (a + 1))) := fun h2 =>
            x1 (mem_image.2 ⟨(C', a + 1), mem_filter.2 ⟨h1, rfl, x3, x2, h2⟩, rfl⟩)
          push Not at h2
          rw [← hz] at h2
          have h3 := mul_le_mul_of_nonneg_left hcc hz0
          linarith
        · push Not at hs
          exact htriv.trans (mul_le_mul_of_nonneg_left hs.le hz0)
    have hsum1 : z * (n / 5) ≤ ∑ C' ∈ P.parts, (ee O (cell C a) (cell C' (a + 1)) : ℝ) := by
      have h1 : ∀ x : Fin n, (O x).card ≤ ∑ C' ∈ P.parts, (O x ∩ cell C' (a + 1)).card := by
        intro x
        refine le_trans (card_le_card ?_) card_biUnion_le
        intro y hy
        obtain ⟨C', hC', hyC⟩ := P.exists_mem (mem_univ (y, a + 1))
        exact mem_biUnion.2 ⟨C', hC', mem_inter.2 ⟨hy, (mem_cell _ _ _).2 hyC⟩⟩
      have h2 : ∑ x ∈ cell C a, (O x).card ≤
          ∑ C' ∈ P.parts, ee O (cell C a) (cell C' (a + 1)) := by
        simp only [ee]
        rw [sum_comm]
        exact sum_le_sum fun x _ => h1 x
      have h3 : (cell C a).card • (n / 5 : ℝ) ≤ ∑ x ∈ cell C a, ((O x).card : ℝ) := by
        refine card_nsmul_le_sum _ _ _ fun x _ => ?_
        have : (n : ℝ) ≤ 5 * (O x).card := by exact_mod_cast hO x
        linarith
      rw [nsmul_eq_mul, ← hz] at h3
      exact h3.trans (by exact_mod_cast h2)
    have hsum2 := hsum1.trans (sum_le_sum hterm)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_ite_mem, sum_const, nsmul_eq_mul] at hsum2
    have hsum3 := le_of_mul_le_mul_left hsum2 (hz ▸ hZ)
    have h4 : ∑ C' ∈ P.parts, (C'.card : ℝ) = 3 * n := by
      have := P.sum_card_parts
      rw [huc] at this
      exact_mod_cast this
    have h5 : ((P.parts ∩ X).card : ℝ) ≤ X.card := by exact_mod_cast card_le_card inter_subset_right
    have hk1 : (0 : ℝ) < k := by linarith
    have h6 : ((P.parts ∩ X).card : ℝ) * (6 * n / k) ≤ X.card * (6 * n / k) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    rw [h4] at hsum3
    have h7 : (n : ℝ) / 5 - 3 * n / 100 ≤ X.card * (6 * n / k) := by linarith
    have h8 : (17 / 100 : ℝ) * k ≤ 6 * X.card := by
      have h9 : ((n : ℝ) / 5 - 3 * n / 100) * k ≤ X.card * (6 * n) := by
        have := mul_le_mul_of_nonneg_right h7 hk1.le
        have e : (X.card : ℝ) * (6 * n / k) * k = X.card * (6 * n) := by field_simp
        rwa [e] at this
      have h10 : (n : ℝ) * (17 / 100 * k) ≤ n * (6 * X.card) := by linarith
      exact le_of_mul_le_mul_left h10 (by linarith)
    show 1 / 150 * (I.card : ℝ) ≤ (E (C, a)).card
    linarith
  · rintro ⟨C, a⟩ hv
    obtain ⟨v1, v2, v3⟩ := (hI _).1 hv
    simp only at v1 v2 v3 ⊢
    have h1 := hlo C v1
    push_cast
    have h2 : (C.card : ℝ) * k ≤ C.card * (Bd + 1) :=
      mul_le_mul_of_nonneg_left hkB (Nat.cast_nonneg _)
    have h3 : 1 / 100 * (C.card : ℝ) * (Bd + 1) ≤ (cell C a).card * (Bd + 1) :=
      mul_le_mul_of_nonneg_right v3 (by positivity)
    linarith
  · rintro ⟨C, a⟩ hv ⟨C', b⟩ hw
    obtain ⟨v1, v2, v3⟩ := (hI _).1 hv
    obtain ⟨w1, w2, w3⟩ := (hI _).1 hw
    simp only at v1 v2 v3 w1 w2 w3 ⊢
    have h1 := hcmp C v1 C' w1
    have h2 : ((cell C a).card : ℝ) ≤ C.card := by
      exact_mod_cast card_image_le.trans (card_filter_le _ _)
    linarith
  · rintro ⟨C, a⟩ hv ⟨C', b⟩ hw
    obtain ⟨hw, w4, w5, w6, w7⟩ := mem_filter.1 hw
    obtain ⟨v1, v2, v3⟩ := (hI _).1 hv
    obtain ⟨w1, w2, w3⟩ := (hI _).1 hw
    simp only at v1 v2 v3 w1 w2 w3 w4 w5 w6 w7 ⊢
    subst w4
    refine cell_reg O C C' a η q hη hηq hq1 (P.nonempty_of_mem_parts v1)
      (P.nonempty_of_mem_parts w1) ?_ v3 w3 w7
    by_contra h
    exact w6 (mem_filter.2 ⟨w1, w5.symm, h⟩)

theorem rg_sub {n : ℕ} (O : Fin n → Finset (Fin n)) (Z Z' X X' : Finset (Fin n)) (l q q' G : ℝ)
    (h : Rg O Z Z' l q) (hX : X ⊆ Z) (hX' : X' ⊆ Z') (h1 : (Z.card : ℝ) ≤ G * X.card)
    (h2 : (Z'.card : ℝ) ≤ G * X'.card) (hq : 0 ≤ q) (hqG : q * G ≤ q') (hqq : q ≤ q') :
    Rg O X X' l q' := by
  intro S hS S' hS' h3 h4
  have a1 : q * (Z.card : ℝ) ≤ S.card := by
    have := mul_le_mul_of_nonneg_left h1 hq
    have b := mul_le_mul_of_nonneg_right hqG (Nat.cast_nonneg (α := ℝ) X.card)
    linarith
  have a2 : q * (Z'.card : ℝ) ≤ S'.card := by
    have := mul_le_mul_of_nonneg_left h2 hq
    have b := mul_le_mul_of_nonneg_right hqG (Nat.cast_nonneg (α := ℝ) X'.card)
    linarith
  exact (h S (hS.trans hX) S' (hS'.trans hX') a1 a2).trans
    (mul_le_mul_of_nonneg_right hqq (by positivity))

theorem badout {n : ℕ} (O : Fin n → Finset (Fin n)) (X Y : Finset (Fin n)) (l q : ℝ) (t : ℕ)
    (h : Rg O X Y l q) (hX : X.card = t) (hY : Y.card = t) (hq : 0 < q) (hq1 : q ≤ 1)
    (ht : 0 < t) :
    ((X.filter fun x => ((O x ∩ Y).card : ℝ) < (l - q) * t).card : ℝ) ≤ q * t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hS⟩ : ∃ S, S = X.filter fun x => ((O x ∩ Y).card : ℝ) < (l - q) * t := ⟨_, rfl⟩
  rw [← hS] at hcon
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 := h S (hS ▸ filter_subset _ _) Y subset_rfl (by rw [hX]; exact hcon.le)
    (by rw [hY]; nlinarith)
  have h0 : (0 : ℝ) < S.card := lt_trans (by positivity) hcon
  have hne : S.Nonempty := card_pos.1 (by exact_mod_cast h0)
  have h2 : (ee O S Y : ℝ) < S.card * ((l - q) * t) := by
    rw [ee, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_lt_sum_of_nonempty hne fun x hx => ?_
    rw [hS] at hx
    exact (mem_filter.1 hx).2
  have h3 := (abs_le.1 h1).1
  rw [hY] at h3
  linarith

theorem ee_swap {n : ℕ} (O : Fin n → Finset (Fin n)) (S S' : Finset (Fin n)) :
    ee O S S' = ∑ y ∈ S', (S.filter fun x => y ∈ O x).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := S')
    (fun x y => y ∈ O x)
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [ee, ← h]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  ext y
  simp only [mem_inter, mem_filter]
  tauto

theorem badin {n : ℕ} (O : Fin n → Finset (Fin n)) (X Y : Finset (Fin n)) (l q : ℝ) (t : ℕ)
    (h : Rg O X Y l q) (hX : X.card = t) (hY : Y.card = t) (hq : 0 < q) (hq1 : q ≤ 1)
    (ht : 0 < t) :
    ((Y.filter fun y => ((X.filter fun x => y ∈ O x).card : ℝ) < (l - q) * t).card : ℝ) ≤
      q * t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hS⟩ : ∃ S, S = Y.filter fun y =>
    ((X.filter fun x => y ∈ O x).card : ℝ) < (l - q) * t := ⟨_, rfl⟩
  rw [← hS] at hcon
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 := h X subset_rfl S (hS ▸ filter_subset _ _) (by rw [hX]; nlinarith)
    (by rw [hY]; exact hcon.le)
  have h0 : (0 : ℝ) < S.card := lt_trans (by positivity) hcon
  have hne : S.Nonempty := card_pos.1 (by exact_mod_cast h0)
  have h2 : (ee O X S : ℝ) < S.card * ((l - q) * t) := by
    rw [ee_swap, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_lt_sum_of_nonempty hne fun x hx => ?_
    rw [hS] at hx
    exact (mem_filter.1 hx).2
  have h3 := (abs_le.1 h1).1
  rw [hX] at h3
  linarith

/-- Each vertex can take the place of about a quarter of the vertices. -/
theorem outdeg {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hn : 15 ≤ n) (hF : ∀ u, F.degree u ≤ 3) (hH : ∀ v, 3 * n ≤ 4 * H.degree v + 1)
    (f : Fin n → Fin n) (hf : Function.Injective f) (u : Fin n) :
    n ≤ 5 * (univ.filter fun y => ∀ v, F.Adj u v → H.Adj (f y) (f v)).card := by
  classical
  obtain ⟨Ou, hOu⟩ : ∃ Ou, Ou = univ.filter fun y => ∀ v, F.Adj u v → H.Adj (f y) (f v) :=
    ⟨_, rfl⟩
  rw [← hOu]
  have h1 : Ouᶜ ⊆ (F.neighborFinset u).biUnion fun v =>
      univ.filter fun y => ¬ H.Adj (f y) (f v) := by
    intro y hy
    rw [hOu, mem_compl, mem_filter] at hy
    push Not at hy
    obtain ⟨v, h1, h2⟩ := hy (mem_univ _)
    exact mem_biUnion.2 ⟨v, (F.mem_neighborFinset u v).2 h1, mem_filter.2 ⟨mem_univ _, h2⟩⟩
  have h2 : ∀ v ∈ F.neighborFinset u,
      (univ.filter fun y => ¬ H.Adj (f y) (f v)).card ≤ (n + 1) / 4 := by
    intro v _
    have h3 : (univ.filter fun y => ¬ H.Adj (f y) (f v)).card ≤
        ((H.neighborFinset (f v))ᶜ).card := by
      refine card_le_card_of_injOn f ?_ hf.injOn
      intro y hy
      have hy := (mem_filter.1 (mem_coe.1 hy)).2
      refine mem_coe.2 (mem_compl.2 fun h => hy ?_)
      exact ((H.mem_neighborFinset _ _).1 h).symm
    have h4 := card_compl_add_card (H.neighborFinset (f v))
    rw [H.card_neighborFinset_eq_degree, Fintype.card_fin] at h4
    have := hH (f v)
    omega
  have h3 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ h2)
  rw [F.card_neighborFinset_eq_degree] at h3
  have h4 : F.degree u * ((n + 1) / 4) ≤ 3 * ((n + 1) / 4) := Nat.mul_le_mul_right _ (hF u)
  have h5 := card_compl_add_card Ou
  rw [Fintype.card_fin] at h5
  omega

theorem transfer : ∃ (β κ : ℝ) (n₀ : ℕ), 0 < β ∧ 0 < κ ∧ ∀ (n m : ℕ) (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj], n₀ ≤ n → m ≤ n → F.maxDegree ≤ 3 →
    (∀ v, 3 * n ≤ 4 * H.degree v + 1) →
    (∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v)) →
    PointwisePrepared F H m β κ := by
  classical
  obtain ⟨M, hM, hclosed⟩ := closed_small' (1 / 150) (by norm_num)
  obtain ⟨th, hth⟩ : ∃ th : ℝ, th = 1 / (8 * 400 ^ 5) := ⟨_, rfl⟩
  have hth0 : 0 < th := by rw [hth]; positivity
  have hth1 : th ≤ 1 / 100000 := by rw [hth]; norm_num
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℝ, q₁ = th / 8 := ⟨_, rfl⟩
  have hq0 : 0 < q₁ := by rw [hq₁]; positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 640000 * M := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by rw [hG]; linarith
  have hG0 : 0 < G := by linarith
  have hqG : q₁ / G ≤ q₁ := div_le_self hq0.le hG1
  obtain ⟨K, hK, n₁, hcells⟩ := cells (q₁ / G) (by positivity) (by linarith)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / (K * G), 1 / (400 * (K * G)),
    max n₁ (max 15 (max ⌈(K : ℝ) * (800 * M)⌉₊ ⌈(K : ℝ) * G * (2 / th)⌉₊)),
    by positivity, by positivity, ?_⟩
  intro n m F H _ _ hn hmn hF hH hemb
  obtain ⟨f, hf, hfe⟩ := hemb
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn
  have hn3 := Nat.ceil_le.1 hn3
  have hn4 := Nat.ceil_le.1 hn4
  have hF' : ∀ u, F.degree u ≤ 3 := fun u => (F.degree_le_maxDegree u).trans hF
  let O : Fin n → Finset (Fin n) := fun u =>
    univ.filter fun y => ∀ v, F.Adj u v → H.Adj (f y) (f v)
  have hOm : ∀ u y, y ∈ O u → ∀ v, F.Adj u v → H.Adj (f y) (f v) := fun u y hy =>
    (mem_filter.1 hy).2
  obtain ⟨I, Z, E, l, hI, hE, hZ1, hZ2, hreg⟩ := hcells n hn1 O
    fun u => outdeg F H hn2 hF' hH f hf u
  obtain ⟨S, hSI, hS, hSM, hScl⟩ := hclosed _ I E hI hE
  let g := fun v => if h : ∃ w ∈ S, w ∈ E v then h.choose else v
  have hg : ∀ v ∈ S, g v ∈ S ∧ g v ∈ E v := by
    intro v hv
    have h := hScl v hv
    show (if h : ∃ w ∈ S, w ∈ E v then h.choose else v) ∈ S ∧
      (if h : ∃ w ∈ S, w ∈ E v then h.choose else v) ∈ E v
    rw [dif_pos h]
    exact h.choose_spec
  obtain ⟨P, hPS, hP, hinj, himg⟩ := perm_part g _ S le_rfl hS fun v hv => (hg v hv).1
  have hPI : ∀ v ∈ P, v ∈ I := fun v hv => hSI (hPS hv)
  have hgP : ∀ v ∈ P, g v ∈ P := fun v hv => himg ▸ mem_image_of_mem g hv
  obtain ⟨v₀, hv₀⟩ := hP
  -- common size of the clusters
  obtain ⟨t, ht⟩ : ∃ t, t = ⌊((Z v₀).card : ℝ) / (800 * M)⌋₊ := ⟨_, rfl⟩
  have hz0 : 800 * (M : ℝ) ≤ (Z v₀).card := by
    have := hn3.trans (hZ1 v₀ (hPI v₀ hv₀))
    exact le_of_mul_le_mul_left this hK0
  have hM8 : (0 : ℝ) < 800 * M := by linarith
  have ht1 : (t : ℝ) * (800 * M) ≤ (Z v₀).card := by
    rw [← le_div_iff₀ hM8, ht]
    exact Nat.floor_le (by positivity)
  have ht2 : ((Z v₀).card : ℝ) ≤ 2 * t * (800 * M) := by
    have h1 : 1 ≤ ((Z v₀).card : ℝ) / (800 * M) := (one_le_div hM8).2 hz0
    have h2 := Nat.lt_floor_add_one (((Z v₀).card : ℝ) / (800 * M))
    have h3 : (1 : ℝ) ≤ t := by
      rw [ht]
      exact_mod_cast Nat.le_floor (by simpa using h1)
    rw [← ht] at h2
    rw [← div_le_iff₀ hM8]
    linarith
  have hq1 : 2 * q₁ ≤ 1 / 2 := by linarith
  obtain ⟨t', ht'⟩ : ∃ t', t' = t - ⌊2 * q₁ * t⌋₊ := ⟨_, rfl⟩
  have hfl : (⌊2 * q₁ * (t : ℝ)⌋₊ : ℝ) ≤ 2 * q₁ * t := Nat.floor_le (by positivity)
  have htn : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hflt : ⌊2 * q₁ * (t : ℝ)⌋₊ ≤ t := by
    have : (⌊2 * q₁ * (t : ℝ)⌋₊ : ℝ) ≤ t := by nlinarith
    exact_mod_cast this
  have ht'1 : (t' : ℝ) = t - ⌊2 * q₁ * (t : ℝ)⌋₊ := by rw [ht', Nat.cast_sub hflt]
  have ht'2 : (t : ℝ) - 2 * q₁ * t ≤ t' := by linarith
  have ht'3 : (t : ℝ) ≤ 2 * t' := by nlinarith
  have ht'4 : (t' : ℝ) ≤ t := by
    have : (0 : ℝ) ≤ ⌊2 * q₁ * (t : ℝ)⌋₊ := Nat.cast_nonneg _
    linarith
  have hZG : ∀ v ∈ I, ((Z v).card : ℝ) ≤ G * t' := by
    intro v hv
    have h1 := hZ2 v hv v₀ (hPI v₀ hv₀)
    rw [hG]
    have h2 : (t : ℝ) * M ≤ 2 * t' * M := mul_le_mul_of_nonneg_right ht'3 (by linarith)
    linarith
  have hnt : (n : ℝ) ≤ K * G * t' := by
    have h1 := hZ1 v₀ (hPI v₀ hv₀)
    have h2 := mul_le_mul_of_nonneg_left (hZG v₀ (hPI v₀ hv₀)) hK0.le
    linarith
  have hKG : 0 < (K : ℝ) * G := by positivity
  have hbig : 2 ≤ th * t' := by
    have h1 : 2 / th ≤ t' := le_of_mul_le_mul_left (hn4.trans hnt) hKG
    rw [div_le_iff₀ hth0] at h1
    linarith
  have ht'0 : (0 : ℝ) < t' := by
    by_contra h
    push Not at h
    nlinarith
  have ht0 : 0 < t := by
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  obtain ⟨T, hT1, hT2, hT3⟩ := greedy F hF' Z t M P ((card_le_card hPS).trans hSM) (by
    intro v hv
    have h1 := hZ2 v₀ (hPI v₀ hv₀) v (hPI v hv)
    have h2 : (4 : ℝ) * (M * t) ≤ (Z v).card := by linarith
    exact_mod_cast h2)
  have hTreg : ∀ v ∈ P, Rg O (T v) (T (g v)) (l v (g v)) q₁ := by
    intro v hv
    have hgv := hgP v hv
    refine rg_sub O _ _ _ _ _ (q₁ / G) q₁ G (hreg v (hPI v hv) _ (hg v (hPS hv)).2).2
      (hT1 v hv).1 (hT1 _ hgv).1 ?_ ?_ (by positivity) (by field_simp; exact le_rfl) hqG
    · rw [(hT1 v hv).2]
      exact (hZG v (hPI v hv)).trans (mul_le_mul_of_nonneg_left ht'4 hG0.le)
    · rw [(hT1 _ hgv).2]
      exact (hZG _ (hPI _ hgv)).trans (mul_le_mul_of_nonneg_left ht'4 hG0.le)
  -- remove the vertices with small degree
  have hclean : ∀ v ∈ P, ∃ X ⊆ T v, X.card = t' ∧
      (∀ x ∈ X, (l v (g v) - q₁) * t ≤ ((O x ∩ T (g v)).card : ℝ)) ∧
      ∀ u ∈ P, g u = v → ∀ y ∈ X,
        (l u v - q₁) * t ≤ (((T u).filter fun x => y ∈ O x).card : ℝ) := by
    intro v hv
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ P, g u = v := by
      rw [← himg] at hv
      obtain ⟨u, hu, huv⟩ := mem_image.1 hv
      exact ⟨u, hu, huv⟩
    have b1 := badout O _ _ _ _ t (hTreg v hv) (hT1 v hv).2 (hT1 _ (hgP v hv)).2 hq0
      (by linarith) ht0
    have b2 := badin O _ _ _ _ t (hTreg u hu) (hT1 u hu).2 (hT1 _ (hgP u hu)).2 hq0
      (by linarith) ht0
    rw [huv] at b2
    obtain ⟨B1, hB1⟩ : ∃ B, B = (T v).filter fun x =>
      ((O x ∩ T (g v)).card : ℝ) < (l v (g v) - q₁) * t := ⟨_, rfl⟩
    obtain ⟨B2, hB2⟩ : ∃ B, B = (T v).filter fun y =>
      (((T u).filter fun x => y ∈ O x).card : ℝ) < (l u v - q₁) * t := ⟨_, rfl⟩
    rw [← hB1] at b1
    rw [← hB2] at b2
    have h1 : (B1 ∪ B2).card ≤ ⌊2 * q₁ * (t : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      have : ((B1 ∪ B2).card : ℝ) ≤ B1.card + B2.card := by exact_mod_cast card_union_le _ _
      linarith
    have h2 : t' ≤ (T v \ (B1 ∪ B2)).card := by
      have := le_card_sdiff (B1 ∪ B2) (T v)
      rw [(hT1 v hv).2] at this
      omega
    obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq h2
    refine ⟨X, hX.trans sdiff_subset, hXc, ?_, ?_⟩
    · intro x hx
      obtain ⟨x1, x2⟩ := mem_sdiff.1 (hX hx)
      by_contra h
      push Not at h
      exact x2 (mem_union_left _ (hB1 ▸ mem_filter.2 ⟨x1, h⟩))
    · intro u' hu' huv' y hy
      have : u' = u := hinj (mem_coe.2 hu') (mem_coe.2 hu) (huv'.trans huv.symm)
      subst this
      obtain ⟨x1, x2⟩ := mem_sdiff.1 (hX hy)
      by_contra h
      push Not at h
      exact x2 (mem_union_right _ (hB2 ▸ mem_filter.2 ⟨x1, h⟩))
  choose! T' hT'1 hT'2 hT'3 hT'4 using hclean
  have hTdis : ∀ v ∈ P, ∀ w ∈ P, v ≠ w → Disjoint (T' v) (T' w) := fun v hv w hw h =>
    (hT2 v hv w hw h).mono (hT'1 v hv) (hT'1 w hw)
  have hloss : ∀ v ∈ P, ((T v \ T' v).card : ℝ) = t - t' := by
    intro v hv
    have h1 := card_sdiff_add_card_eq_card (hT'1 v hv)
    rw [hT'2 v hv, (hT1 v hv).2] at h1
    have h2 : ((T v \ T' v).card : ℝ) + t' = t := by exact_mod_cast h1
    linarith
  -- the pairwise bounds of each pair of clusters
  have hpair : ∀ v ∈ P, ∀ A : Fin n → Finset (Fin n),
      (∀ x ∈ T' v, A x = (O x ∩ T' (g v)).image f) →
      PairBounds (T' v) ((T' (g v)).image f) ((T' (g v)).image f) ⌈(t' : ℝ) / 400⌉₊ A := by
    intro v hv A hA
    have hgv := hgP v hv
    obtain ⟨hl, hr⟩ := hreg v (hPI v hv) _ (hg v (hPS hv)).2
    have hnum : (l v (g v) - th) * t' ≤ (l v (g v) - q₁) * t - (t - t') := by
      have h1 : (l v (g v) - 3 * q₁) * t' ≤ (l v (g v) - 3 * q₁) * t :=
        mul_le_mul_of_nonneg_left ht'4 (by linarith)
      have h2 : 3 * q₁ * t' ≤ th * t' := mul_le_mul_of_nonneg_right (by linarith) ht'0.le
      linarith
    refine pairb O (T' v) (T' (g v)) f hf t' (l v (g v)) q₁ th (hT'2 v hv) (hT'2 _ hgv) ?_ hq0
      (by linarith) hth.le hl hbig ?_ ?_ A hA
    · refine rg_sub O _ _ _ _ _ (q₁ / G) q₁ G hr ((hT'1 v hv).trans (hT1 v hv).1)
        ((hT'1 _ hgv).trans (hT1 _ hgv).1) ?_ ?_ (by positivity) (by field_simp; exact le_rfl) hqG
      · rw [hT'2 v hv]
        exact hZG v (hPI v hv)
      · rw [hT'2 _ hgv]
        exact hZG _ (hPI _ hgv)
    · intro x hx
      have h1 := hT'3 v hv x hx
      have h2 : (O x ∩ T (g v)).card ≤ (O x ∩ T' (g v)).card + (T (g v) \ T' (g v)).card := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro y hy
        obtain ⟨y1, y2⟩ := mem_inter.1 hy
        by_cases h : y ∈ T' (g v)
        · exact mem_union_left _ (mem_inter.2 ⟨y1, h⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨y2, h⟩)
      have h3 : ((O x ∩ T (g v)).card : ℝ) ≤ (O x ∩ T' (g v)).card + (T (g v) \ T' (g v)).card := by
        exact_mod_cast h2
      rw [hloss _ hgv] at h3
      linarith
    · intro y hy
      have h1 := hT'4 _ hgv v hv rfl y hy
      have h2 : ((T v).filter fun x => y ∈ O x).card ≤
          ((T' v).filter fun x => y ∈ O x).card + (T v \ T' v).card := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro x hx
        obtain ⟨y1, y2⟩ := mem_filter.1 hx
        by_cases h : x ∈ T' v
        · exact mem_union_left _ (mem_filter.2 ⟨h, y2⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨y1, h⟩)
      have h3 : (((T v).filter fun x => y ∈ O x).card : ℝ) ≤
          ((T' v).filter fun x => y ∈ O x).card + (T v \ T' v).card := by
        exact_mod_cast h2
      rw [hloss v hv] at h3
      linarith
  -- index the clusters by numbers
  let σ : Fin P.card → Finset (Fin n × Fin 3) × Fin 3 := fun i => (P.equivFin.symm i : _)
  have hσP : ∀ i, σ i ∈ P := fun i => (P.equivFin.symm i).2
  have hσ : Function.Injective σ := fun i j h => P.equivFin.symm.injective (Subtype.ext h)
  have hσs : ∀ v ∈ P, ∃ i, σ i = v := fun v hv =>
    ⟨P.equivFin ⟨v, hv⟩, by simp only [σ, Equiv.symm_apply_apply]⟩
  obtain ⟨i₀, -⟩ := hσs v₀ hv₀
  let p : Fin n → Fin P.card := fun u => if h : ∃ i, u ∈ T' (σ i) then h.choose else i₀
  have hp : ∀ u i, u ∈ T' (σ i) → p u = i := by
    intro u i hu
    have h : ∃ i, u ∈ T' (σ i) := ⟨i, hu⟩
    have h1 : p u = h.choose := dif_pos h
    rw [h1]
    by_contra hne
    exact disjoint_left.1 (hTdis _ (hσP _) _ (hσP _) (fun h2 => hne (hσ h2))) h.choose_spec hu
  let D : Finset (Fin n) := univ.filter fun u => ¬ ∃ i, u ∈ T' (σ i)
  have hD : ∀ u, u ∉ D ↔ ∃ i, u ∈ T' (σ i) := fun u => by simp [D]
  have hrem : ∀ i, remaining D p i = T' (σ i) := by
    intro i
    ext u
    simp only [remaining, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := (hD u).1 h1
      rwa [← h2, hp u j hj]
    · exact fun h => ⟨(hD u).2 ⟨i, h⟩, hp u i h⟩
  have hfree : ∀ i, free (fun i => (T' (g (σ i))).image f) D f i = (T' (g (σ i))).image f := by
    intro i
    refine sdiff_eq_self_of_disjoint ((disjoint_image hf).2 (disjoint_left.2 fun u hu => ?_))
    obtain ⟨j, hj⟩ := hσs _ (hgP _ (hσP i))
    exact (hD u).2 ⟨j, hj ▸ hu⟩
  refine ⟨P.card, fun i => (T' (g (σ i))).image f, D, f, p, fun _ => ⌈(t' : ℝ) / 400⌉₊,
    fun i => (T' (g (σ i))).image f, fun u => (O u ∩ T' (g (σ (p u)))).image f,
    ?_, hf.injOn, fun u _ v _ => hfe u v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    refine (disjoint_image hf).2 (hTdis _ (hgP _ (hσP i)) _ (hgP _ (hσP j)) fun h => hij ?_)
    exact hσ (hinj (mem_coe.2 (hσP i)) (mem_coe.2 (hσP j)) h)
  · intro u hu v hv
    obtain ⟨i, hi⟩ := (hD u).1 hu
    obtain ⟨j, hj⟩ := (hD v).1 hv
    exact hT3 _ (hσP i) _ (hσP j) u (hT'1 _ (hσP i) hi) v (hT'1 _ (hσP j) hj)
  · have h1 : T' (σ i₀) ⊆ univ \ D := fun u hu =>
      mem_sdiff.2 ⟨mem_univ _, (hD u).2 ⟨i₀, hu⟩⟩
    have h2 : (t' : ℝ) ≤ (univ \ D).card := by
      rw [← hT'2 _ (hσP i₀)]
      exact_mod_cast card_le_card h1
    refine le_trans ?_ h2
    rw [one_div, inv_mul_le_iff₀ hKG]
    exact hnt
  · intro i _
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : (m : ℝ) ≤ K * G * t' := le_trans (by exact_mod_cast hmn) hnt
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  · intro u _ y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    obtain ⟨z1, z2⟩ := mem_inter.1 hz
    simp only [candidates, mem_filter]
    exact ⟨mem_image_of_mem _ z2, fun v _ huv => hOm u z z1 v huv⟩
  · intro i
    rw [hrem, hfree]
    refine hpair _ (hσP i) _ fun x hx => ?_
    simp only [hp x i hx]

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1.transfer

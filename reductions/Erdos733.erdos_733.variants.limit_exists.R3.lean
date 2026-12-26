import FormalConjectures.ErdosProblems.«733»
import Mathlib

/-!
# From counting line-size profiles to one extremal quantity

The number of profiles on `n` points is, up to a factor `exp (ε √n)`, the largest value of a
product of finitely many `multichoose` numbers attached to a single configuration.

* Upper bound: a profile is determined by its low, high and tail records (reduction R2) and by its
  histogram in the window. Fixing the block sums leaves at most the product of the block counts.
* Lower bound: cut the window into short blocks and raise the size of every windowed line to any
  value in the next block by adding generic points on it. All new lines have two points, so the
  chosen sizes can be read off. Szemerédi–Trotter bounds the number of added points by `ε n`.

Hence approximate scaling of the block score (`H1`) implies convergence. `H2` is the known uniform
rich-line bound, proved on main as `OMA.ST105.rich` in
`proofs/Erdos105.erdos_105.variants.beck_szemeredi_trotter.lean`.

Sources of adapted code (merged files of this repository):
`reductions/Erdos733.erdos_733.variants.limit_exists.R2.lean` (line set, records, encoding, cost),
`proofs/Erdos733.erdos_733.variants.limit_exists.R1.H1.lean` (generic points),
`proofs/Erdos733.erdos_733.variants.limit_exists.R2.H2.lean` (tail entropy, section `Tail`).
-/
-- Credit: @SirMacke
open Erdos733 EuclideanGeometry Finset Filter Topology MeasureTheory

namespace OMA.R_Erdos733_erdos_733_variants_limit_exists_R3

/-- Approximate scaling of the block entropy of rich lines.  Cut the window of line sizes
`[√r / k, k √r]` into blocks of length `√r / m + 1`, let `S_j` be the number of lines determined
by a configuration of `r` points with size in the `j`-th block, and score the configuration by
`(1 / √r) * log ∏_j multichoose (√r / m + 1) S_j`.  Every score reached with `n` points is nearly
reached with `N` points, for `n` large and `N` large in terms of `n`.  No profile is counted here:
this is a statement about single configurations and boundedly many numbers `S_j`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k0 : ℕ, ∃ k : ℕ, k0 ≤ k ∧ ∀ m0 : ℕ, ∃ m : ℕ, m0 ≤ m ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ X ∈ allLinesSequences n, ∃ Y ∈ allLinesSequences N,
      let score := fun (r : ℕ) (Z : List ℕ) =>
        Real.log ((∏ j ∈ Finset.range (k*m+1), Nat.multichoose (r.sqrt/m+1)
          (Z.countP fun x => decide ((r.sqrt ≤ k*x ∧ x ≤ k*r.sqrt) ∧ x/(r.sqrt/m+1) = j)) : ℕ) : ℝ)
          / Real.sqrt r
      score n X ≤ score N Y + ε

/-- The uniform Szemerédi–Trotter bound for `k`-rich lines, including `k > √|Q|`. -/
def H2 : Prop :=
  ∀ (Q : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ), 2 ≤ k →
    (∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set ℝ²) ∩ (l : Set ℝ²)).ncard) →
    k^3 * L.card ≤ 2304 * (Q.card^2 + k^2 * Q.card)


private noncomputable def through (u v : ℝ²) (hne : u ≠ v) : Line :=
  ⟨affineSpan ℝ {u,v}, ⟨u, left_mem_affineSpan_pair _ _ _⟩, by
    rw [IsLine, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hne)⟩

private theorem through_left (u v : ℝ²) (hne : u ≠ v) : u ∈ (through u v hne).val :=
  left_mem_affineSpan_pair _ _ _

private theorem through_right (u v : ℝ²) (hne : u ≠ v) : v ∈ (through u v hne).val :=
  right_mem_affineSpan_pair _ _ _

private theorem eq_through {ℓ : Line} {u v : ℝ²} (hu : u ∈ ℓ.val) (hv : v ∈ ℓ.val) (hne : u ≠ v) :
    ℓ = through u v hne := by
  have hc : Collinear ℝ (ℓ.val : Set ℝ²) := by
    rw [collinear_iff_finrank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe]
    exact ℓ.property.2.le
  apply Subtype.ext
  simp only [through]
  rw [hc.affineSpan_eq_of_ne hu hv hne, AffineSubspace.affineSpan_coe]

open scoped Classical in
private noncomputable def lines (P : Finset ℝ²) : Finset Line :=
  P.offDiag.attach.image (fun uv => through uv.val.1 uv.val.2 (mem_offDiag.mp uv.property).2.2)

private theorem mem_lines {P : Finset ℝ²} {ℓ : Line} : ℓ ∈ lines P ↔ 2 ≤ lineCount P ℓ := by
  classical
  constructor
  · intro h
    obtain ⟨uv, -, rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv,hn⟩ := mem_offDiag.mp uv.property
    unfold lineCount
    exact Nat.succ_le_of_lt (Finset.one_lt_card.mpr
      ⟨uv.val.1, mem_filter.mpr ⟨hu, through_left _ _ _⟩,
        uv.val.2, mem_filter.mpr ⟨hv, through_right _ _ _⟩, hn⟩)
  · intro h
    unfold lineCount at h
    obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp (show 1 < _ from h)
    obtain ⟨huP,huL⟩ := mem_filter.mp hu
    obtain ⟨hvP,hvL⟩ := mem_filter.mp hv
    exact mem_image.mpr ⟨⟨(u,v), mem_offDiag.mpr ⟨huP,hvP,hn⟩⟩,
      mem_attach _ _, (eq_through huL hvL hn).symm⟩

private theorem exists_outside (P : Finset ℝ²) :
    ∃ x : ℝ², x ∉ P ∧ ∀ ℓ ∈ lines P, x ∉ ℓ.val := by
  classical
  let V : Set ℝ² := (P : Set ℝ²) ∪ ⋃ ℓ : lines P, (ℓ.val.val : Set ℝ²)
  have hzero : volume V = 0 := by
    apply measure_union_null (P.finite_toSet.measure_zero volume)
    apply measure_iUnion_null
    intro ℓ
    apply Measure.addHaar_affineSubspace
    intro he
    have hl := ℓ.val.property.2
    rw [IsLine, he, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hl
    omega
  have hb : V ≠ Set.univ := fun he => by
    rw [he] at hzero
    exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' hzero
  obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr hb
  refine ⟨x, fun hp => hx (Or.inl hp), fun ℓ hℓ hxℓ => hx (Or.inr ?_)⟩
  exact Set.mem_iUnion.mpr ⟨⟨ℓ,hℓ⟩, hxℓ⟩

open scoped Classical in
private theorem count_insert {P : Finset ℝ²} {x : ℝ²} (hx : x ∉ P) (ℓ : Line) :
    lineCount (insert x P) ℓ = if x ∈ ℓ.val then lineCount P ℓ + 1 else lineCount P ℓ := by
  classical
  unfold lineCount
  rw [filter_insert]
  split
  · exact card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)
  · rfl

private theorem line_infinite (ℓ : Line) : (ℓ.val : Set ℝ²).Infinite := by
  obtain ⟨p, hp⟩ := ℓ.property.1
  have hd : Module.finrank ℝ ℓ.val.direction = 1 := ℓ.property.2
  have : Nontrivial ℓ.val.direction := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : ℓ.val.direction)
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => (t • (v:ℝ²)) +ᵥ p) ?_ ?_
  · intro a b h
    have h' : a • (v:ℝ²) = b • (v:ℝ²) := by simpa using h
    exact smul_left_injective ℝ (by simpa using hv) h'
  · intro t
    exact AffineSubspace.vadd_mem_of_mem_direction (ℓ.val.direction.smul_mem t v.2) hp

private theorem exists_on (P : Finset ℝ²) (L : Finset Line) (ℓ : Line) :
    ∃ x ∈ (ℓ.val : Set ℝ²), x ∉ P ∧ ∀ m ∈ L, x ∈ m.val → m = ℓ := by
  classical
  have hfin : ((P : Set ℝ²) ∪ ⋃ m ∈ ((L.erase ℓ : Finset Line) : Set Line), ((ℓ.val:Set ℝ²) ∩ m.val)).Finite := by
    refine P.finite_toSet.union (Set.Finite.biUnion (Finset.finite_toSet _) fun m hm => ?_)
    have hne : m ≠ ℓ := (Finset.mem_erase.mp (Finset.mem_coe.mp hm)).1
    apply Set.Subsingleton.finite
    rintro u ⟨hu1,hu2⟩ v ⟨hv1,hv2⟩
    by_contra huv
    exact hne ((eq_through hu2 hv2 huv).trans (eq_through hu1 hv1 huv).symm)
  obtain ⟨x, hx, hn⟩ := (line_infinite ℓ).exists_notMem_finite hfin
  refine ⟨x, hx, fun h => hn (Or.inl h), fun m hm hxm => ?_⟩
  by_contra hne
  apply hn
  right
  exact Set.mem_biUnion (show m ∈ (↑(L.erase ℓ) : Set Line) from
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hm⟩)) ⟨hx, hxm⟩

/-- Inserting a point meeting only old lines from `L0` creates only two-point lines. -/
private theorem insert_inv {P : Finset ℝ²} {L0 : Finset Line} {x : ℝ²} (hx : x ∉ P)
    (h0 : L0 ⊆ lines P) (h2 : ∀ ℓ ∈ lines P, ℓ ∉ L0 → lineCount P ℓ = 2)
    (hm : ∀ m ∈ lines P, x ∈ m.val → m ∈ L0) :
    L0 ⊆ lines (insert x P) ∧
      ∀ ℓ ∈ lines (insert x P), ℓ ∉ L0 → lineCount (insert x P) ℓ = 2 := by
  classical
  constructor
  · intro ℓ hℓ
    have := mem_lines.mp (h0 hℓ)
    rw [mem_lines, count_insert hx]
    split <;> omega
  · intro ℓ hℓ hn
    have h := mem_lines.mp hℓ
    rw [count_insert hx] at h ⊢
    by_cases hxl : x ∈ ℓ.val
    · have hnot : ¬ 2 ≤ lineCount P ℓ := fun hc => hn (hm ℓ (mem_lines.mpr hc) hxl)
      rw [if_pos hxl] at h ⊢
      omega
    · rw [if_neg hxl] at h ⊢
      exact h2 ℓ (mem_lines.mpr h) hn

/-- Generic points on the old lines, and generic points of the plane, realize any larger
sizes on `L0` at the cost of the added points. -/
private theorem realize (L0 : Finset Line) (g : Line → ℕ) (d : ℕ) : ∀ P : Finset ℝ²,
    L0 ⊆ lines P → (∀ ℓ ∈ lines P, ℓ ∉ L0 → lineCount P ℓ = 2) →
    (∀ ℓ ∈ L0, lineCount P ℓ ≤ g ℓ) → ∑ ℓ ∈ L0, (g ℓ - lineCount P ℓ) ≤ d →
    ∃ P' : Finset ℝ², P'.card = P.card + d ∧ ∃ r,
      lineSizeMultiset P' (lines P') = L0.val.map g + Multiset.replicate r 2 := by
  classical
  induction d with
  | zero =>
    intro P h0 h2 hg hs
    refine ⟨P, rfl, (lines P \ L0).card, ?_⟩
    have he : ∀ ℓ ∈ L0, lineCount P ℓ = g ℓ := fun ℓ hℓ => by
      have := (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hs)) ℓ hℓ
      have := hg ℓ hℓ
      omega
    have hd : lines P = L0.disjUnion (lines P \ L0) Finset.disjoint_sdiff := by
      rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset h0]
    unfold lineSizeMultiset
    conv_lhs => rw [hd]
    change (L0.val + (lines P \ L0).val).map _ = _
    rw [Multiset.map_add]
    congr 1
    · exact Multiset.map_congr rfl he
    · rw [Multiset.map_congr rfl (g := fun _ => 2) (fun ℓ hℓ => by
        obtain ⟨h1, h3⟩ := Finset.mem_sdiff.mp (Finset.mem_val.mp hℓ)
        exact h2 ℓ h1 h3), Multiset.map_const']
      rfl
  | succ d ih =>
    intro P h0 h2 hg hs
    by_cases h : ∃ ℓ ∈ L0, lineCount P ℓ < g ℓ
    · obtain ⟨ℓ, hℓ, hlt⟩ := h
      obtain ⟨x, hxl, hxP, hxo⟩ := exists_on P (lines P) ℓ
      obtain ⟨h0', h2'⟩ := insert_inv hxP h0 h2 (fun m hm hxm => hxo m hm hxm ▸ hℓ)
      have hc : ∀ m ∈ L0, lineCount (insert x P) m =
          if m = ℓ then lineCount P m + 1 else lineCount P m := fun m hm => by
        rw [count_insert hxP]
        by_cases hml : m = ℓ
        · subst hml; rw [if_pos (show x ∈ m.val from hxl), if_pos rfl]
        · rw [if_neg (fun hxm => hml (hxo m (h0 hm) hxm)), if_neg hml]
      obtain ⟨P', hP', r, hr⟩ := ih (insert x P) h0' h2' (fun m hm => by
          rw [hc m hm]; split
          · next e => subst e; omega
          · exact hg m hm) (by
          rw [← Finset.add_sum_erase _ _ hℓ] at hs ⊢
          rw [hc ℓ hℓ, if_pos rfl]
          have : ∑ m ∈ L0.erase ℓ, (g m - lineCount (insert x P) m) =
              ∑ m ∈ L0.erase ℓ, (g m - lineCount P m) := Finset.sum_congr rfl fun m hm => by
            rw [hc m (Finset.mem_of_mem_erase hm), if_neg (Finset.ne_of_mem_erase hm)]
          rw [this]; omega)
      exact ⟨P', by rw [hP', card_insert_of_notMem hxP]; omega, r, hr⟩
    · push Not at h
      obtain ⟨x, hxP, hxo⟩ := exists_outside P
      obtain ⟨h0', h2'⟩ := insert_inv hxP h0 h2 (fun m hm hxm => absurd hxm (hxo m hm))
      have hc : ∀ m ∈ L0, lineCount (insert x P) m = lineCount P m := fun m hm => by
        rw [count_insert hxP, if_neg (hxo m (h0 hm))]
      obtain ⟨P', hP', r, hr⟩ := ih (insert x P) h0' h2' (fun m hm => (hc m hm).trans_le (hg m hm)) (by
          rw [Finset.sum_eq_zero (fun m hm => by rw [hc m hm]; have := h m hm; omega)]
          omega)
      exact ⟨P', by rw [hP', card_insert_of_notMem hxP]; omega, r, hr⟩

private theorem exists_map_eq {α β : Type*} [Nonempty β] (s : Finset α) :
    ∀ M : Multiset β, M.card = s.card → ∃ f : α → β, s.val.map f = M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro M hM
    exact ⟨fun _ => Classical.arbitrary β, by simpa using (Multiset.card_eq_zero.mp (by simpa using hM)).symm⟩
  | @insert a s ha ih =>
    intro M hM
    rw [card_insert_of_notMem ha] at hM
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M.card)
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨f, hf⟩ := ih M' (by simpa using hM)
    refine ⟨Function.update f a b, ?_⟩
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Function.update_self]
    congr 1
    rw [← hf]
    apply Multiset.map_congr rfl
    intro x hx
    exact Function.update_of_ne (fun e => ha (by rw [← e]; exact Finset.mem_val.mp hx)) _ _


/- ### Counting profiles block by block -/

private theorem block_split {w q j a b : ℕ} (ha : a < w) (hb : b < w) :
    q * w + a = j * w + b ↔ q = j ∧ a = b := by
  constructor
  · intro h
    have hw : 0 < w := by omega
    have h1 := congrArg (· / w) h
    simp only [Nat.mul_comm _ w, Nat.mul_add_div hw, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
      Nat.add_zero] at h1
    subst h1
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem countP_block (p : ℕ → Prop) [DecidablePred p] {w : ℕ} (hw : 0 < w) (j : ℕ)
    (X : List ℕ) :
    ∑ i : Fin w, (if p (j*w+i.val) then X.count (j*w+i.val) else 0) =
      X.countP (fun x => decide (p x ∧ x / w = j)) := by
  induction X with
  | nil => simp
  | cons a X ih =>
    rw [List.countP_cons, ← ih]
    have h : ∑ i : Fin w, (if p (j*w+i.val) ∧ a = j*w+i.val then 1 else 0) =
        if (p a ∧ a / w = j) then 1 else 0 := by
      have hdm := Nat.div_add_mod' a w
      have hml := Nat.mod_lt a hw
      by_cases hc : p a ∧ a / w = j
      · rw [if_pos hc, Finset.sum_eq_single (⟨a % w, hml⟩ : Fin w)]
        · have : a = j*w + a % w := by rw [← hc.2]; exact hdm.symm
          rw [if_pos ⟨this ▸ hc.1, this⟩]
        · intro i _ hi
          rw [if_neg]
          rintro ⟨-, h2⟩
          apply hi
          apply Fin.ext
          exact ((block_split hml i.isLt).mp (hdm.trans h2)).2.symm
        · simp
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hc ⟨h2 ▸ h1, ((block_split hml i.isLt).mp (hdm.trans h2)).1⟩
    simp only [decide_eq_true_eq]
    rw [← h, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [List.count_cons]
    by_cases h1 : p (j*w+i.val) <;> by_cases h2 : a = j*w+i.val <;> simp [h1, h2]

private theorem multiset_count_sum {w : ℕ} (c : Fin w → ℕ) (i : Fin w) :
    (∑ t : Fin w, c t • ({t} : Multiset (Fin w))).count i = c i := by
  classical
  rw [Multiset.count_sum']
  simp [Multiset.count_nsmul, Multiset.count_singleton]

/-- The number of windowed records is at most polynomially larger than the best product. -/
private theorem product_upper (A : Set (List ℕ)) (hA : A.Finite) (hne : A.Nonempty)
    (w J K : ℕ) (hw : 0 < w) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ x, p x → x / w < J)
    (hK : ∀ X ∈ A, X.length ≤ K) :
    ∃ X ∈ A, ((fun (X : List ℕ) (x : ℕ) => if p x then X.count x else 0) '' A).ncard ≤
      (K+1)^J * ∏ j ∈ Finset.range J,
        Nat.multichoose w (X.countP fun x => decide (p x ∧ x / w = j)) := by
  classical
  let F (X : List ℕ) := ∏ j ∈ Finset.range J,
        Nat.multichoose w (X.countP fun x => decide (p x ∧ x / w = j))
  obtain ⟨X, hX, hmax⟩ := Set.exists_max_image A F hA hne
  refine ⟨X, hX, ?_⟩
  let rec' := fun (X : List ℕ) (x : ℕ) => if p x then X.count x else 0
  let B := hA.toFinset.image rec'
  let f (β : ℕ → ℕ) (j : Fin J) : ℕ := ∑ i : Fin w, β (j.val*w+i.val)
  have hB : (rec' '' A).ncard = B.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [B]
  have hf (Y : List ℕ) (j : Fin J) :
      f (rec' Y) j = Y.countP (fun x => decide (p x ∧ x / w = j.val)) := countP_block p hw j.val Y
  have himg : (B.image f).card ≤ (K+1)^J := by
    have hsub : B.image f ⊆ Fintype.piFinset (fun _ : Fin J => Finset.range (K+1)) := by
      intro a ha
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hβ
      rw [Fintype.mem_piFinset]
      intro j
      rw [hf, Finset.mem_range]
      exact Nat.lt_succ_of_le (List.countP_le_length.trans (hK Y (hA.mem_toFinset.mp hY)))
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = _ := by simp [Fintype.card_piFinset]
  have hfib : ∀ a ∈ B.image f, (B.filter fun β => f β = a).card ≤ F X := by
    intro a ha
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hβ
    refine le_trans ?_ (hmax Y (hA.mem_toFinset.mp hY))
    let D : Finset (Fin J → Multiset (Fin w)) := Fintype.piFinset fun j =>
      (Finset.univ : Finset (Sym (Fin w) (f (rec' Y) j))).image Sym.toMultiset
    have hD : D.card = F Y := by
      simp only [D, F, Fintype.card_piFinset]
      rw [Finset.prod_range]
      apply Finset.prod_congr rfl
      intro j _
      rw [Finset.card_image_of_injective _ Sym.coe_injective, Finset.card_univ,
        Sym.card_sym_eq_multichoose, Fintype.card_fin, hf]
    rw [← hD]
    apply Finset.card_le_card_of_injOn
      (fun β j => ∑ t : Fin w, β (j.val*w+t.val) • ({t} : Multiset (Fin w)))
    · intro β hβ
      have hβ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hβ)).2
      apply Finset.mem_coe.mpr
      rw [Fintype.mem_piFinset]
      intro j
      have hcard : (∑ t : Fin w, β (j.val*w+t.val) • ({t} : Multiset (Fin w))).card =
          ∑ t : Fin w, β (j.val*w+t.val) := by
        rw [Multiset.card_sum]
        exact Finset.sum_congr rfl fun t _ => by simp
      exact Finset.mem_image.mpr
        ⟨Sym.mk (∑ t : Fin w, β (j.val*w+t.val) • ({t} : Multiset (Fin w)))
          (hcard.trans (congrFun hβ' j)), Finset.mem_univ _, rfl⟩
    · intro β hβ γ hγ he
      obtain ⟨Y1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hβ)).1
      obtain ⟨Y2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hγ)).1
      funext x
      by_cases hx : p x
      · have h1 := congrArg (Multiset.count (⟨x % w, Nat.mod_lt x hw⟩ : Fin w))
          (congrFun he ⟨x / w, hp x hx⟩)
        simp only [multiset_count_sum] at h1
        rwa [Nat.div_add_mod' x w] at h1
      · simp [rec', hx]
  change (rec' '' A).ncard ≤ _
  rw [hB]
  calc B.card ≤ F X * (B.image f).card := Finset.card_le_mul_card_image _ _ hfib
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ himg

/-- Every product of block counts is dominated by the number of profiles on slightly more points. -/
private theorem product_lower (T w J : ℕ) (hw : 3 ≤ w) (p : ℕ → Prop) [DecidablePred p]
    (P : Finset ℝ²) (hfin : (allLinesSequences T).Finite)
    (hT : P.card + 2*w*((lines P).filter fun ℓ => p (lineCount P ℓ)).card ≤ T) :
    ∏ j ∈ Finset.range J, Nat.multichoose w
      ((lines P).filter fun ℓ => p (lineCount P ℓ) ∧ lineCount P ℓ / w = j).card ≤
      (allLinesSequences T).ncard := by
  classical
  have hw0 : 0 < w := by omega
  have : Nonempty (Fin w) := ⟨⟨0, hw0⟩⟩
  let W (j : ℕ) := (lines P).filter fun ℓ => p (lineCount P ℓ) ∧ lineCount P ℓ / w = j
  let D := (j : Fin J) → Sym (Fin w) (W j.val).card
  let c (x : ℕ) := ((lines P).filter fun ℓ => ¬ p (lineCount P ℓ) ∧ lineCount P ℓ = x).card
  have key : ∀ Y : D, ∃ Z ∈ allLinesSequences T, ∀ (j : Fin J) (i : Fin w),
      Z.count ((j.val+1)*w+i.val) = (Y j).val.count i + c ((j.val+1)*w+i.val) := by
    intro Y
    have hh : ∀ j : ℕ, ∃ h : Line → Fin w, ∀ hj : j < J, (W j).val.map h = (Y ⟨j,hj⟩).val := by
      intro j
      by_cases hj : j < J
      · obtain ⟨h, hh⟩ := exists_map_eq (W j) (Y ⟨j,hj⟩).val (Y ⟨j,hj⟩).property
        exact ⟨h, fun _ => hh⟩
      · exact ⟨fun _ => ⟨0,hw0⟩, fun h => absurd h hj⟩
    choose h hh using hh
    let g (ℓ : Line) : ℕ := if p (lineCount P ℓ) then
      (lineCount P ℓ / w + 1)*w + (h (lineCount P ℓ / w) ℓ).val else lineCount P ℓ
    have hbound (ℓ : Line) : lineCount P ℓ ≤ g ℓ ∧
        g ℓ - lineCount P ℓ ≤ if p (lineCount P ℓ) then 2*w else 0 := by
      have h1 := Nat.div_add_mod' (lineCount P ℓ) w
      have h2 := Nat.mod_lt (lineCount P ℓ) hw0
      have h3 := (h (lineCount P ℓ / w) ℓ).isLt
      simp only [g]
      split
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · omega
    have hsum : ∑ ℓ ∈ lines P, (g ℓ - lineCount P ℓ) ≤ T - P.card := by
      calc _ ≤ ∑ ℓ ∈ lines P, (if p (lineCount P ℓ) then 2*w else 0) :=
            Finset.sum_le_sum fun ℓ _ => (hbound ℓ).2
        _ = 2*w*((lines P).filter fun ℓ => p (lineCount P ℓ)).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ _ := by omega
    obtain ⟨P', hP', r, hr⟩ := realize (lines P) g (T - P.card) P (Finset.Subset.refl _)
      (fun ℓ h1 h2 => absurd h1 h2) (fun ℓ _ => (hbound ℓ).1) hsum
    refine ⟨lineSizeSequence P' (lines P'), ⟨P', by omega, lines P', fun _ => mem_lines, rfl⟩, ?_⟩
    intro j i
    set x := (j.val+1)*w+i.val with hx
    have hx3 : 3 ≤ x := by rw [hx, Nat.add_mul]; omega
    rw [← Multiset.coe_count, lineSizeSequence, Multiset.sort_eq, hr, Multiset.count_add,
      Multiset.count_replicate, if_neg (by omega), Nat.add_zero, Multiset.count_map,
      ← hh j.val j.isLt, Multiset.count_map]
    change ((lines P).filter fun ℓ => x = g ℓ).card =
      ((W j.val).filter fun ℓ => i = h j.val ℓ).card + _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ℓ
      simp only [W, Finset.mem_union, Finset.mem_filter]
      by_cases hpl : p (lineCount P ℓ)
      · have hg : g ℓ = (lineCount P ℓ / w + 1)*w + (h (lineCount P ℓ / w) ℓ).val := if_pos hpl
        rw [hg, hx, block_split i.isLt (h (lineCount P ℓ / w) ℓ).isLt]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have h4 : lineCount P ℓ / w = j.val := by omega
          exact Or.inl ⟨⟨h1, hpl, h4⟩, Fin.ext (by rw [h3, h4])⟩
        · rintro (⟨⟨h1, _, h4⟩, h5⟩ | ⟨_, h6, _⟩)
          · exact ⟨h1, by omega, by rw [h4, ← h5]⟩
          · exact absurd hpl h6
      · have hg : g ℓ = lineCount P ℓ := if_neg hpl
        rw [hg]
        constructor
        · rintro ⟨h1, h2⟩; exact Or.inr ⟨h1, hpl, h2.symm⟩
        · rintro (⟨⟨_, h6, _⟩, _⟩ | ⟨h1, _, h2⟩)
          · exact absurd h6 hpl
          · exact ⟨h1, h2.symm⟩
    · apply Finset.disjoint_left.mpr
      intro ℓ h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
  choose Z hZ hc using key
  have hinj : Function.Injective Z := by
    intro Y1 Y2 he
    funext j
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i
    have h1 := hc Y1 j i
    rw [he, hc Y2 j i] at h1
    omega
  have hcard : Fintype.card D = ∏ j ∈ Finset.range J, Nat.multichoose w (W j).card := by
    rw [Fintype.card_pi, Finset.prod_range]
    exact Finset.prod_congr rfl fun j _ => by
      rw [Sym.card_sym_eq_multichoose, Fintype.card_fin]
  change ∏ j ∈ Finset.range J, Nat.multichoose w (W j).card ≤ _
  rw [← hcard, ← Finset.card_univ, Set.ncard_eq_toFinset_card _ hfin]
  exact Finset.card_le_card_of_injOn Z (fun Y _ => by simpa using hZ Y) hinj.injOn


/- ### Window and tails, from the merged reduction R2 -/

private theorem card_lines (P : Finset ℝ²) : (lines P).card ≤ P.card*P.card := by
  classical
  calc
    (lines P).card ≤ P.offDiag.card := by unfold lines; exact card_image_le.trans_eq card_attach
    _ ≤ P.card*P.card := by
      rw [← card_product]
      exact card_le_card fun _ h => mem_product.mpr ⟨(mem_offDiag.mp h).1, (mem_offDiag.mp h).2.1⟩

private theorem finite_sequences (n : ℕ) : (allLinesSequences n).Finite := by
  classical
  let W := ⋃ m : Fin (n*n+1), Set.range (fun F : Fin m.val → Fin (n+1) =>
    List.ofFn fun i => (F i).val)
  have hW : W.Finite := by
    unfold W
    exact Set.finite_iUnion fun _ => Set.finite_range _
  apply hW.subset
  intro X hX
  obtain ⟨P,hP,L,hL,rfl⟩ := hX
  have hLe : L = lines P := Finset.ext fun ℓ => (hL ℓ).trans mem_lines.symm
  subst L
  let Y := lineSizeSequence P (lines P)
  have hlen : Y.length ≤ n*n := by
    simpa [Y, lineSizeSequence, lineSizeMultiset, hP] using card_lines P
  let m : Fin (n*n+1) := ⟨Y.length, by omega⟩
  have hvals (a : ℕ) (ha : a ∈ Y) : a ≤ n := by
    simp only [Y, lineSizeSequence, lineSizeMultiset, Multiset.mem_sort, Multiset.mem_map] at ha
    obtain ⟨ℓ,hℓ,rfl⟩ := ha
    rw [← hP]
    exact Finset.card_le_card (filter_subset _ _)
  let F (i : Fin m.val) : Fin (n+1) :=
    ⟨Y[i.val], Nat.lt_succ_of_le (hvals _ (List.getElem_mem _))⟩
  change Y ∈ W
  exact Set.mem_iUnion.mpr ⟨m, ⟨F, List.ofFn_getElem⟩⟩

private theorem profiles_nonempty (n : ℕ) : (allLinesSequences n).Nonempty := by
  obtain ⟨P, hp⟩ := Finset.exists_card_eq (α := ℝ²) n
  exact ⟨lineSizeSequence P (lines P), P, hp, lines P, fun _ => mem_lines, rfl⟩

private theorem profile_bounds {n : ℕ} {X : List ℕ} (hx : X ∈ allLinesSequences n) :
    X.Pairwise (· ≤ ·) ∧ X.length ≤ n*n := by
  obtain ⟨P,hP,L,hL,rfl⟩ := hx
  have he : L = lines P := Finset.ext fun ℓ => (hL ℓ).trans mem_lines.symm
  subst L
  exact ⟨Multiset.pairwise_sort _ _, by
    simpa [lineSizeSequence, lineSizeMultiset, hP] using card_lines P⟩

/-- Above this size, a family of lines has at most `a` members. -/
private def cutoff (n a : ℕ) := n / (a+1) + a

theorem rich_lines_bound (P : Finset ℝ²) (L : Finset Line) (a : ℕ) :
    (L.filter (fun l => cutoff P.card a < lineCount P l)).card ≤ a := by
  classical
  let pts (l : Line) := P.filter (fun p => p ∈ l.val)
  have meet {l m : Line} (hne : l ≠ m) : (pts l ∩ pts m).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra huv
    obtain ⟨hu₁,hu₂⟩ := Finset.mem_inter.mp hu
    obtain ⟨hv₁,hv₂⟩ := Finset.mem_inter.mp hv
    exact hne ((eq_through (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hv₁).2 huv).trans
      (eq_through (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp hv₂).2 huv).symm)
  let q := P.card / (a+1) + 1
  have pack (T : Finset Line) (hs : T.card ≤ a+1)
      (hr : ∀ l ∈ T, cutoff P.card a < lineCount P l) :
      T.card * q ≤ (T.biUnion pts).card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert l T hl ih =>
      rw [Finset.card_insert_of_notMem hl] at hs ⊢
      have old := ih (by omega) (fun m hm => hr m (Finset.mem_insert_of_mem hm))
      have hmeet : (pts l ∩ T.biUnion pts).card ≤ T.card := by
        rw [Finset.inter_biUnion]
        exact (Finset.card_biUnion_le_card_mul T _ 1 fun m hm =>
          meet (l := l) (m := m) (fun h => hl (h.symm ▸ hm))).trans_eq (Nat.mul_one _)
      have rich := hr l (Finset.mem_insert_self _ _)
      change P.card / (a+1) + a < (pts l).card at rich
      have hcard := Finset.card_union_add_card_inter (pts l) (T.biUnion pts)
      rw [Finset.biUnion_insert, Nat.add_mul, Nat.one_mul]
      dsimp [q] at *
      omega
  by_contra! h
  obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  have lower := pack T hc.le (fun l hl => (Finset.mem_filter.mp (hT hl)).2)
  have upper : (T.biUnion pts).card ≤ P.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hl).1
  rw [hc] at lower
  exact (Nat.lt_mul_div_succ P.card (Nat.succ_pos a)).not_ge (lower.trans upper)

private def high (n : ℕ) (X : List ℕ) :=
  X.filter (fun x => decide (cutoff n n.sqrt.sqrt < x))

private theorem high_length {n : ℕ} {X : List ℕ} (hx : X ∈ allLinesSequences n) :
    (high n X).length ≤ n.sqrt.sqrt := by
  obtain ⟨P,rfl,L,_,rfl⟩ := hx
  rw [high, ← List.countP_eq_length_filter, ← Multiset.coe_countP, lineSizeSequence,
    Multiset.sort_eq, lineSizeMultiset, Multiset.countP_map]
  exact rich_lines_bound P L _

private theorem value_bound {n : ℕ} {X : List ℕ} (hx : X ∈ allLinesSequences n)
    {x : ℕ} (h : x ∈ X) : x ≤ n := by
  classical
  obtain ⟨P,rfl,L,_,rfl⟩ := hx
  simp only [lineSizeSequence,lineSizeMultiset,Multiset.mem_sort,Multiset.mem_map] at h
  obtain ⟨l,_,rfl⟩ := h
  exact Finset.card_filter_le _ _

private def highCode (n : ℕ) (X : List ℕ) (i : Fin n.sqrt.sqrt) : Option (Fin (n+1)) :=
  (high n X)[i.val]?.map (fun x => ⟨min x n, Nat.lt_succ_of_le (min_le_right _ _)⟩)

private theorem high_decode {n : ℕ} {X : List ℕ} (hx : X ∈ allLinesSequences n)
    (i : Fin n.sqrt.sqrt) : (highCode n X i).map Fin.val = (high n X)[i.val]? := by
  cases h : (high n X)[i.val]? with
  | none => simp [highCode,h]
  | some x =>
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
    have hm : x ∈ high n X := he ▸ List.getElem_mem hi
    simp [highCode, h, min_eq_left (value_bound hx (List.mem_filter.mp hm).1)]

private def window (k n x : ℕ) : Prop := n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt

private instance (k n x : ℕ) : Decidable (window k n x) := by unfold window; infer_instance

private def band (k n : ℕ) (X : List ℕ) (x : ℕ) : ℕ :=
  if window k n x then X.count x else 0

private def tail (k n : ℕ) (X : List ℕ) (x : ℕ) : ℕ :=
  if n.sqrt.sqrt ≤ x ∧ x ≤ cutoff n n.sqrt.sqrt ∧ ¬ window k n x then X.count x else 0

private noncomputable def rate (n m : ℕ) : ℝ := Real.log (m : ℝ) / Real.sqrt n



private def low (n : ℕ) (X : List ℕ) (i : Fin n.sqrt.sqrt) : Fin (n*n+1) :=
  ⟨min (X.count i.val) (n*n), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem profile_count_bound (k n : ℕ) :
    (allLinesSequences n).ncard ≤
      (n*n+2)^(2*n.sqrt.sqrt) * ((band k n '' allLinesSequences n).ncard *
        (tail k n '' allLinesSequences n).ncard) := by
  classical
  let U := (Set.univ : Set ((Fin n.sqrt.sqrt → Fin (n*n+1)) × (Fin n.sqrt.sqrt → Option (Fin (n+1))))) ×ˢ
    ((band k n '' allLinesSequences n) ×ˢ (tail k n '' allLinesSequences n))
  let enc (X : List ℕ) := ((low n X, highCode n X), band k n X, tail k n X)
  have maps : ∀ X ∈ allLinesSequences n, enc X ∈ U := fun X h =>
    ⟨Set.mem_univ _, Set.mem_image_of_mem _ h, Set.mem_image_of_mem _ h⟩
  have inj : Set.InjOn enc (allLinesSequences n) := by
    intro X hx Y hy he
    obtain ⟨hsx, hlx⟩ := profile_bounds hx
    obtain ⟨hsy, hly⟩ := profile_bounds hy
    apply List.Perm.eq_of_pairwise' hsx hsy
    apply List.perm_iff_count.mpr
    intro x
    by_cases hw : window k n x
    · simpa [enc, band, hw] using congrArg (fun z => z.2.1 x) he
    by_cases hh : cutoff n n.sqrt.sqrt < x
    · have eqhigh : high n X = high n Y := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j < n.sqrt.sqrt
        · let i : Fin n.sqrt.sqrt := ⟨j,hj⟩
          exact (high_decode hx i).symm.trans ((congrArg (fun z => (z.1.2 i).map Fin.val) he).trans
            (high_decode hy i))
        · rw [List.getElem?_eq_none (by have := high_length hx; omega),
              List.getElem?_eq_none (by have := high_length hy; omega)]
      have hc := congrArg (List.count x) eqhigh
      have hp : (fun t => decide (cutoff n n.sqrt.sqrt < t)) x = true := by simp [hh]
      unfold high at hc
      simpa only [List.count_filter (p := fun t : ℕ => decide (cutoff n n.sqrt.sqrt < t))
        (a := x) hp] using hc
    by_cases h : n.sqrt.sqrt ≤ x
    · simpa [enc, tail, h, hw, Nat.le_of_not_gt hh] using congrArg (fun z => z.2.2 x) he
    let i : Fin n.sqrt.sqrt := ⟨x, by omega⟩
    have h1 : X.count x ≤ n*n := List.count_le_length.trans hlx
    have h2 : Y.count x ≤ n*n := List.count_le_length.trans hly
    simpa [enc, low, i, min_eq_left h1, min_eq_left h2] using
      congrArg (fun z => (z.1.1 i).val) he
  have hu : U.Finite := Set.finite_univ.prod
    (((finite_sequences n).image _).prod ((finite_sequences n).image _))
  have raw := Set.ncard_le_ncard_of_injOn enc maps inj hu
  simp [U, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] at raw
  apply raw.trans
  apply Nat.mul_le_mul_right
  rw [two_mul, pow_add]
  apply Nat.mul_le_mul <;> apply Nat.pow_le_pow_left <;> have := Nat.le_mul_self n <;> omega

private noncomputable def cost (n : ℕ) : ℝ :=
  (2*(n.sqrt.sqrt : ℝ)) * Real.log ((n:ℝ)*n+2) / Real.sqrt n

private theorem rate_bounds (k n : ℕ) :
    rate n ((band k n '' allLinesSequences n).ncard) ≤ rate n (allLinesSequences n).ncard ∧
    rate n (allLinesSequences n).ncard ≤ rate n ((band k n '' allLinesSequences n).ncard)
      + rate n ((tail k n '' allLinesSequences n).ncard) + cost n := by
  have hf := (Set.ncard_pos (finite_sequences n)).mpr (profiles_nonempty n)
  have hb := (Set.ncard_pos ((finite_sequences n).image (band k n))).mpr
    ((profiles_nonempty n).image _)
  have ht := (Set.ncard_pos ((finite_sequences n).image (tail k n))).mpr
    ((profiles_nonempty n).image _)
  constructor
  · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.log_le_log (by exact_mod_cast hb)
    exact_mod_cast Set.ncard_image_le (f := band k n) (finite_sequences n)
  · rw [rate, rate, rate, cost, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := Real.log_le_log (by exact_mod_cast hf : (0:ℝ) < ((allLinesSequences n).ncard : ℝ))
      (Nat.cast_le (α := ℝ) |>.mpr (profile_count_bound k n))
    push_cast at h
    have hb' : ((band k n '' allLinesSequences n).ncard : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have ht' : ((tail k n '' allLinesSequences n).ncard : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [Real.log_mul (by positivity) (mul_ne_zero hb' ht'), Real.log_pow,
      Real.log_mul hb' ht'] at h
    push_cast at h
    linarith

theorem cost_vanishes : Tendsto cost atTop (𝓝 0) := by
  have hlog := ((isLittleO_log_rpow_atTop (r := (1/4:ℝ)) (by norm_num)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have upper : Tendsto (fun n : ℕ => 6 * (Real.log n / (n:ℝ)^(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (6:ℝ))).mul hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards with n
    unfold cost
    apply div_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg (n:ℝ)]))
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    have hq : 0 < (n:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hp _
    have hs (m : ℕ) : (m.sqrt:ℝ) ≤ Real.sqrt m :=
      Real.le_sqrt_of_sq_le (by simpa [pow_two] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le m))
    have h4 : (n.sqrt.sqrt:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
      calc
        _ ≤ Real.sqrt (Real.sqrt n) := (hs _).trans (Real.sqrt_le_sqrt (hs n))
        _ = _ := by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; norm_num
    have hcube : (n:ℝ)*n+2 ≤ (n:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0 ≤ (n:ℝ)-2 by linarith), sq_nonneg ((n:ℝ)-1)]
    have hl := Real.log_le_log (by positivity) hcube
    rw [Real.log_pow] at hl
    have hden : Real.sqrt n = (n:ℝ)^(1/4:ℝ) * (n:ℝ)^(1/4:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]; norm_num
    rw [cost, hden]
    calc
      _ ≤ ((2*(n:ℝ)^(1/4:ℝ)) * (3 * Real.log n)) / _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) _ (Real.log_nonneg (by nlinarith [sq_nonneg (n:ℝ)])) (by positivity)
        simpa using hl
      _ = _ := by field_simp; ring

namespace Tail

open Erdos733 EuclideanGeometry Finset Filter Topology
open scoped Classical

/- ### Stars-and-bars counting for histograms with bounded total multiplicity -/

private lemma sum_choose_add (b R : ℕ) :
    ∑ j ∈ Finset.range (R + 1), (b + j).choose j = (b + 1 + R).choose R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : b + 1 + (R + 1) = (b + 1 + R) + 1 := by omega
    have h2 : b + (R + 1) = b + 1 + R := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

private lemma card_hist_fin (b R : ℕ) :
    Fintype.card { f : Fin b → Fin (R + 1) // (∑ i : Fin b, (f i).val) ≤ R } =
      (b + R).choose R := by
  induction b generalizing R with
  | zero =>
    letI : Unique { f : Fin 0 → Fin (R + 1) // (∑ i : Fin 0, (f i).val) ≤ R } :=
      ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0)⟩
    simp [Fintype.card_unique]
  | succ b ih =>
    let e : { f : Fin (b + 1) → Fin (R + 1) // (∑ i : Fin (b + 1), (f i).val) ≤ R } ≃
        Σ m : Fin (R + 1), { g : Fin b → Fin (R - m.val + 1) // (∑ i : Fin b, (g i).val) ≤ R - m.val } :=
      { toFun := fun ⟨f, hf⟩ =>
          have hsum : (f 0).val + ∑ i : Fin b, (f i.succ).val ≤ R := by
            simpa [Fin.sum_univ_succ] using hf
          ⟨f 0, ⟨fun i => ⟨(f i.succ).val, by
              have hi : (f i.succ).val ≤ ∑ j : Fin b, (f j.succ).val :=
                Finset.single_le_sum (f := fun j : Fin b => (f j.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩, by dsimp; omega⟩⟩
        invFun := fun ⟨m, ⟨g, hg⟩⟩ =>
          ⟨Fin.cons m (fun i => ⟨(g i).val, by have := (g i).isLt; omega⟩), by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hm := m.isLt
            omega⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨m, ⟨g, _⟩⟩ => by
          refine Sigma.ext ?_ (heq_of_eq ?_)
          · simp
          · apply Subtype.ext
            funext i
            apply Fin.ext
            simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [ih]
    let revEquiv : Fin (R + 1) ≃ Fin (R + 1) := Fin.revPerm
    rw [← Equiv.sum_comp revEquiv (fun m : Fin (R + 1) => (b + (R - m.val)).choose (R - m.val))]
    have hrew : ∀ m : Fin (R + 1), R - (revEquiv m).val = m.val := by
      intro m
      simp only [revEquiv, Fin.revPerm_apply, Fin.val_rev]
      omega
    simp_rw [hrew]
    rw [Fin.sum_univ_eq_sum_range (fun j => (b + j).choose j) (R + 1)]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using sum_choose_add b R

/- ### Binomial-theorem entropy bounds for `log (choose (b + r) r)` -/

private lemma choose_mul_pow_le (b r : ℕ) {α : ℝ} (hα : 0 < α) :
    (((b + r).choose r : ℕ) : ℝ) * α ^ r ≤ (1 + α) ^ (b + r) := by
  have hpow : (α + 1) ^ (b + r) =
      ∑ j ∈ Finset.range (b + r + 1), α ^ j * (1 : ℝ) ^ (b + r - j) * ((b + r).choose j : ℕ) :=
    add_pow α 1 (b + r)
  have hmem : r ∈ Finset.range (b + r + 1) := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum
    (f := fun j => α ^ j * (1 : ℝ) ^ (b + r - j) * (((b + r).choose j : ℕ) : ℝ))
    (fun j _ => by positivity) hmem
  rw [add_comm (1 : ℝ) α, hpow]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsingle

private lemma log_choose_le_right (b r : ℕ) {α : ℝ} (hα : 0 < α) :
    Real.log (((b + r).choose r : ℕ) : ℝ) ≤ ((b : ℝ) + r) * α + (r : ℝ) * Real.log (1 / α) := by
  have hpos_ch : (0 : ℝ) < (((b + r).choose r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left r b)
  have hpos_pow : (0 : ℝ) < α ^ r := pow_pos hα r
  have hle : (((b + r).choose r : ℕ) : ℝ) ≤ (1 + α) ^ (b + r) / α ^ r :=
    (le_div_iff₀ hpos_pow).mpr (choose_mul_pow_le b r hα)
  have hlog := Real.log_le_log hpos_ch hle
  rw [Real.log_div (by positivity) hpos_pow.ne', Real.log_pow, Real.log_pow] at hlog
  have hlog1 : Real.log (1 + α) ≤ α := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + α by linarith)
    linarith
  have hlog_inv : -Real.log α = Real.log (1 / α) := by
    rw [one_div, Real.log_inv]
  have hmul : ((b + r : ℕ) : ℝ) * Real.log (1 + α) ≤ ((b : ℝ) + r) * α := by
    push_cast
    exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
  linarith [hlog, hmul, show -(r : ℝ) * Real.log α = (r : ℝ) * Real.log (1 / α) by
    rw [← hlog_inv]; ring]

private lemma log_choose_le_left (b r : ℕ) {α : ℝ} (hα : 0 < α) :
    Real.log (((b + r).choose r : ℕ) : ℝ) ≤ ((b : ℝ) + r) * α + (b : ℝ) * Real.log (1 / α) := by
  have hsymm : (b + r).choose r = (r + b).choose b := by
    rw [add_comm b r]
    exact Nat.choose_symm_add
  rw [hsymm]
  have h := log_choose_le_right r b hα
  linarith

/- ### Szemerédi–Trotter multiplicity bound for `allLinesSequences` -/

private lemma sum_count_lineSizeSequence (P : Finset ℝ²) (L : Finset Line) (S : Finset ℕ) :
    ∑ x ∈ S, (lineSizeSequence P L).count x = (L.filter fun ℓ => lineCount P ℓ ∈ S).card := by
  have hcount : ∀ x : ℕ, (lineSizeSequence P L).count x =
      (L.filter fun ℓ => lineCount P ℓ = x).card := by
    intro x
    rw [← Multiset.coe_count, lineSizeSequence, Multiset.sort_eq, lineSizeMultiset,
      Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro ℓ _
    exact eq_comm
  simp_rw [hcount]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ℓ => lineCount P ℓ)
    (s := L.filter fun ℓ => lineCount P ℓ ∈ S) (t := S)
    (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  ext ℓ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hL, _⟩, rfl⟩; exact ⟨hL, rfl⟩
  · rintro ⟨hL, rfl⟩; exact ⟨⟨hL, hx⟩, rfl⟩

private def richBound (n t : ℕ) : ℕ := 2304 * (n ^ 2 + t ^ 2 * n) / t ^ 3

private lemma allLines_block_sum_le (hst : H2) {n t : ℕ} (ht : 2 ≤ t) {X : List ℕ}
    (hX : X ∈ allLinesSequences n) :
    ∑ x ∈ Finset.Ico t (2 * t), X.count x ≤ richBound n t := by
  obtain ⟨P, hP, L, _, rfl⟩ := hX
  rw [sum_count_lineSizeSequence]
  let Lge : Finset Line := L.filter fun ℓ => t ≤ lineCount P ℓ
  have hsub : (L.filter fun ℓ => lineCount P ℓ ∈ Finset.Ico t (2 * t)).card ≤ Lge.card := by
    apply Finset.card_le_card
    intro ℓ hℓ
    obtain ⟨hL, hmem⟩ := Finset.mem_filter.mp hℓ
    exact Finset.mem_filter.mpr ⟨hL, (Finset.mem_Ico.mp hmem).1⟩
  let L' : Finset (AffineSubspace ℝ ℝ²) := Lge.image Subtype.val
  have hcard' : L'.card = Lge.card := Finset.card_image_of_injective Lge Subtype.val_injective
  have hrich := hst P L' t ht (by
    intro l hl
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨ℓ.2.2, ?_⟩
    have hnc : ((P : Set ℝ²) ∩ (ℓ.1 : Set ℝ²)).ncard = lineCount P ℓ := by
      unfold lineCount
      rw [← Set.ncard_coe_finset]
      congr 1
      ext p
      simp
    rw [hnc]
    exact (Finset.mem_filter.mp hℓ).2)
  rw [hcard', hP] at hrich
  have ht3 : 0 < t ^ 3 := by positivity
  exact hsub.trans ((Nat.le_div_iff_mul_le ht3).mpr (by simpa [Nat.mul_comm] using hrich))

/- ### Elementary real inequalities and geometric sums -/

private lemma two_mul_sqrt_two_le_three : 2 * Real.sqrt 2 ≤ 3 := by
  have h : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma sum_sqrt_two_pow (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (Real.sqrt 2) ^ j ≤ 4 * (Real.sqrt 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : (Real.sqrt 2) ^ (m + 1) = (Real.sqrt 2) ^ m * Real.sqrt 2 := pow_succ _ m
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hstep : 4 + Real.sqrt 2 ≤ 4 * Real.sqrt 2 := by
      have h2 : 2 * Real.sqrt 2 ≤ 3 := two_mul_sqrt_two_le_three
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsq' : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hnonneg : 0 ≤ (Real.sqrt 2) ^ m := by positivity
    calc
      (∑ j ∈ Finset.range (m + 1), (Real.sqrt 2) ^ j) + (Real.sqrt 2) ^ (m + 1)
        ≤ 4 * (Real.sqrt 2) ^ m + (Real.sqrt 2) ^ m * Real.sqrt 2 := by linarith [ih, hpow]
      _ = (4 + Real.sqrt 2) * (Real.sqrt 2) ^ m := by ring
      _ ≤ (4 * Real.sqrt 2) * (Real.sqrt 2) ^ m := mul_le_mul_of_nonneg_right hstep hnonneg
      _ = 4 * (Real.sqrt 2) ^ (m + 1) := by rw [hpow]; ring

private lemma sum_inv_sqrt_two_pow (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (1 / Real.sqrt 2) ^ i ≤ 4 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ i : ℕ, (1 / Real.sqrt 2) ^ (i + 1) = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ i :=
      fun i => pow_succ' _ i
    simp_rw [hshift]
    rw [← Finset.mul_sum, pow_zero]
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h4 : (1 / Real.sqrt 2) * 4 = 2 * Real.sqrt 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hpos.ne']
      nlinarith
    have hle : (1 / Real.sqrt 2) * (∑ i ∈ Finset.range (d + 1), (1 / Real.sqrt 2) ^ i) ≤
        (1 / Real.sqrt 2) * 4 := mul_le_mul_of_nonneg_left ih (by positivity)
    linarith [two_mul_sqrt_two_le_three]

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    have := Real.mul_self_sqrt hu.le
    conv_lhs => rw [← this]
    rw [Real.log_mul hs.ne' hs.ne']
    ring
  have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hs
  linarith

private lemma log_4608_le : Real.log (4608 : ℝ) ≤ 13 := by
  have h1 : (4608 : ℝ) ≤ (2 : ℝ) ^ 13 := by norm_num
  have h2 : Real.log (4608 : ℝ) ≤ Real.log ((2 : ℝ) ^ 13) :=
    Real.log_le_log (by norm_num) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  linarith

/- ### Per-block entropy estimates for the lower and upper tails -/

private lemma lower_block_log_le {n k j : ℕ} (hn : 16 ≤ n) (hk : 400 ≤ k)
    (hj1 : 1 ≤ j) (hj2 : k * 2 ^ j < n.sqrt) :
    Real.log (((2 ^ j + richBound n (2 ^ j)).choose (richBound n (2 ^ j)) : ℕ) : ℝ) ≤
      23 * Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j := by
  set t : ℕ := 2 ^ j
  set r : ℕ := richBound n t
  have ht_ge2 : 2 ≤ t := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    simpa [t] using this
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hkt_real : (k : ℝ) * (t : ℝ) ≤ Real.sqrt n := by
    have hns : (n.sqrt : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by simpa [pow_two] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le n))
    have hkt' : (k : ℝ) * (t : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hj2.le
    exact hkt'.trans hns
  set u : ℝ := Real.sqrt n / (t : ℝ)
  have hu_ge_k : (k : ℝ) ≤ u := (le_div_iff₀ ht_pos).mpr hkt_real
  have hu_ge1 : (1 : ℝ) ≤ u := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  have hu_pos : 0 < u := by linarith
  have ht_le_sn : (t : ℝ) ≤ Real.sqrt n := by
    have := (le_div_iff₀ ht_pos).mp hu_ge1
    linarith
  have ht2_le_n : (t : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hsq := mul_le_mul ht_le_sn ht_le_sn ht_pos.le hsn_pos.le
    rw [Real.mul_self_sqrt hn_pos.le] at hsq
    simpa [pow_two] using hsq
  have hr_le_real : (r : ℝ) ≤ 4608 * u ^ 3 * Real.sqrt n := by
    have hr1 : (r : ℝ) ≤ (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 := by
      have hnat : r * t ^ 3 ≤ 2304 * (n ^ 2 + t ^ 2 * n) := Nat.div_mul_le_self _ _
      have hcast : (r : ℝ) * (t : ℝ) ^ 3 ≤ 2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n) := by
        exact_mod_cast hnat
      exact (le_div_iff₀ (pow_pos ht_pos 3)).mpr hcast
    have hr2 : (n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hr3 : (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 ≤
        4608 * (n : ℝ) ^ 2 / (t : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hu3 : 4608 * u ^ 3 * Real.sqrt n = 4608 * (n : ℝ) ^ 2 / (t : ℝ) ^ 3 := by
      dsimp [u]
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have h4 : Real.sqrt n ^ 3 * Real.sqrt n = (n : ℝ) ^ 2 := by
        calc
          Real.sqrt n ^ 3 * Real.sqrt n = (Real.sqrt n ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [hsq]
      rw [div_pow]
      field_simp [ht_pos.ne']
      linarith [h4]
    linarith
  set R_real : ℝ := 4608 * u ^ 3 * Real.sqrt n
  set α : ℝ := (t : ℝ) / R_real
  have hR_pos : 0 < R_real := by positivity
  have hα_pos : 0 < α := div_pos ht_pos hR_pos
  have ht_le_R : (t : ℝ) ≤ R_real := by
    have hu3_ge1 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu_ge1
    dsimp [R_real]
    nlinarith
  have hbase := log_choose_le_left t r hα_pos
  have hterm1 : ((t : ℝ) + r) * α ≤ 2 * (t : ℝ) := by
    have h1 : ((t : ℝ) + r) * α ≤ ((t : ℝ) + R_real) * ((t : ℝ) / R_real) :=
      mul_le_mul_of_nonneg_right (by linarith) hα_pos.le
    have h2 : ((t : ℝ) + R_real) * ((t : ℝ) / R_real) = (t : ℝ) * ((t : ℝ) / R_real + 1) := by
      field_simp [hR_pos.ne']
    have h3 : (t : ℝ) / R_real ≤ 1 := (div_le_one hR_pos).mpr ht_le_R
    nlinarith
  have hinv : 1 / α = 4608 * u ^ 4 := by
    dsimp [α, R_real, u]
    field_simp [ht_pos.ne', hsn_pos.ne']
  have hlog_inv : Real.log (1 / α) ≤ 13 + 8 * Real.sqrt u := by
    rw [hinv, Real.log_mul (by norm_num) (pow_pos hu_pos 4).ne', Real.log_pow]
    have hlu := log_le_two_sqrt hu_pos
    have h4608 := log_4608_le
    push_cast
    linarith
  have hcomb : Real.log (((t + r).choose r : ℕ) : ℝ) ≤ (t : ℝ) * (15 + 8 * Real.sqrt u) := by
    have hterm2 : (t : ℝ) * Real.log (1 / α) ≤ (t : ℝ) * (13 + 8 * Real.sqrt u) :=
      mul_le_mul_of_nonneg_left hlog_inv ht_pos.le
    linarith
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsu_le_u : Real.sqrt u ≤ u := by
    rw [Real.sqrt_le_iff]
    exact ⟨hu_pos.le, by nlinarith⟩
  have hfrac : (t : ℝ) * (15 + 8 * Real.sqrt u) ≤ 23 * Real.sqrt n / Real.sqrt u := by
    have ht_eq : (t : ℝ) = Real.sqrt n / u := by
      dsimp [u]; field_simp [ht_pos.ne', hsn_pos.ne']
    rw [ht_eq]
    have hsq_u : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hu_pos hsu_pos]
    have h15 : 15 * Real.sqrt u ≤ 15 * u := by linarith
    nlinarith [hsq_u]
  have hid : Real.sqrt n / Real.sqrt u = Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j := by
    have hlhs_nonneg : 0 ≤ Real.sqrt n / Real.sqrt u := by positivity
    have hrhs_nonneg : 0 ≤ Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j := by positivity
    have hsq : (Real.sqrt n / Real.sqrt u) ^ 2 = (Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j) ^ 2 := by
      have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hu_pos.le,
        Real.sq_sqrt hsn_pos.le, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]
      dsimp [u, t]
      push_cast
      field_simp [hsn_pos.ne']
      nlinarith only [hsqn]
    exact (sq_eq_sq₀ hlhs_nonneg hrhs_nonneg).mp hsq
  linarith [hcomb, hfrac, show 23 * Real.sqrt n / Real.sqrt u =
    23 * Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j by rw [mul_div_assoc, hid]; ring]

private lemma upper_block_log_le {n k j : ℕ} (hn : 16 ≤ n) (hk : 400 ≤ k)
    (_hj1 : 1 ≤ j) (hj2 : k * n.sqrt < 2 ^ (j + 1)) :
    Real.log (((2 ^ j + richBound n (2 ^ j)).choose (richBound n (2 ^ j)) : ℕ) : ℝ) ≤
      27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j := by
  set t : ℕ := 2 ^ j
  set r : ℕ := richBound n t
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hns_ge4 : 4 ≤ n.sqrt := by
    have : 4 ^ 2 ≤ n := by omega
    exact Nat.le_sqrt.mpr (by simpa [pow_two] using this)
  have hsn_le_2ns : Real.sqrt n ≤ 2 * (n.sqrt : ℝ) := by
    have hlt : n < (n.sqrt + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt n
    have h1 : Real.sqrt n ≤ (n.sqrt : ℝ) + 1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      exact_mod_cast hlt.le
    have hns4 : (4 : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hns_ge4
    linarith
  have hkt : (k : ℝ) * Real.sqrt n ≤ 4 * (t : ℝ) := by
    have h1 : (k : ℝ) * (n.sqrt : ℝ) ≤ 2 * (t : ℝ) := by
      have : k * n.sqrt ≤ 2 * t := by
        dsimp [t]; rw [pow_succ'] at hj2; omega
      exact_mod_cast this
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsn_le_2ns hk_nonneg]
  set u : ℝ := (t : ℝ) / Real.sqrt n
  have hu_ge_k4 : (k : ℝ) / 4 ≤ u := by
    rw [le_div_iff₀ hsn_pos]
    linarith
  have hu_ge100 : (100 : ℝ) ≤ u := by
    have hk400 : (400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hsn_le_t : Real.sqrt n ≤ (t : ℝ) := by
    have := (le_div_iff₀ hsn_pos).mp hu_ge1
    linarith
  have hn_le_t2 : (n : ℝ) ≤ (t : ℝ) ^ 2 := by
    have hsq := mul_le_mul hsn_le_t hsn_le_t hsn_pos.le ht_pos.le
    rw [Real.mul_self_sqrt hn_pos.le] at hsq
    simpa [pow_two] using hsq
  have hr_le_real : (r : ℝ) ≤ (4608 / u) * Real.sqrt n := by
    have hr1 : (r : ℝ) ≤ (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 := by
      have hnat : r * t ^ 3 ≤ 2304 * (n ^ 2 + t ^ 2 * n) := Nat.div_mul_le_self _ _
      have hcast : (r : ℝ) * (t : ℝ) ^ 3 ≤ 2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n) := by
        exact_mod_cast hnat
      exact (le_div_iff₀ (pow_pos ht_pos 3)).mpr hcast
    have hr2 : (n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n ≤ 2 * (t : ℝ) ^ 2 * n := by nlinarith
    have hr3 : (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 ≤
        4608 * (n : ℝ) / (t : ℝ) := by
      calc
        (2304 * ((n : ℝ) ^ 2 + (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3
          ≤ (2304 * (2 * (t : ℝ) ^ 2 * n)) / (t : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 4608 * (n : ℝ) / (t : ℝ) := by field_simp [ht_pos.ne']; ring
    have hu_id : (4608 / u) * Real.sqrt n = 4608 * (n : ℝ) / (t : ℝ) := by
      dsimp [u]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [ht_pos.ne', hsn_pos.ne']
      nlinarith
    linarith
  set R_real : ℝ := (4608 / u) * Real.sqrt n
  set α : ℝ := 4608 / u ^ 2
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one (pow_pos hu_pos 2)]
    nlinarith
  have hbase := log_choose_le_right t r hα_pos
  have hlog_nonneg : 0 ≤ Real.log (1 / α) :=
    Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
  have hstep1 : ((t : ℝ) + r) * α + (r : ℝ) * Real.log (1 / α) ≤
      ((t : ℝ) + R_real) * α + R_real * Real.log (1 / α) := by
    have h1 := mul_le_mul_of_nonneg_right (show (t : ℝ) + r ≤ (t : ℝ) + R_real by linarith) hα_pos.le
    have h2 := mul_le_mul_of_nonneg_right hr_le_real hlog_nonneg
    linarith
  have hta : (t : ℝ) * α = R_real := by
    dsimp [α, R_real, u]
    field_simp [ht_pos.ne', hsn_pos.ne']
  have hRa : R_real * α ≤ R_real := mul_le_of_le_one_right (by positivity) hα_le1
  have hlog_inv : Real.log (1 / α) ≤ 4 * Real.sqrt u := by
    have h1 : 1 / α = u ^ 2 / 4608 := by dsimp [α]; field_simp [hu_pos.ne']
    rw [h1]
    have h2 : u ^ 2 / 4608 ≤ u ^ 2 := by nlinarith [pow_pos hu_pos 2]
    have h3 : Real.log (u ^ 2 / 4608) ≤ Real.log (u ^ 2) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := log_le_two_sqrt hu_pos
    push_cast at h3
    linarith
  have hsu_ge1 : (1 : ℝ) ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by norm_num) hu_pos.le]; linarith
  have hcomb : Real.log (((t + r).choose r : ℕ) : ℝ) ≤ 27648 * Real.sqrt n / Real.sqrt u := by
    have hR_nonneg : 0 ≤ R_real := by positivity
    have h3 : R_real * Real.log (1 / α) ≤ R_real * (4 * Real.sqrt u) :=
      mul_le_mul_of_nonneg_left hlog_inv hR_nonneg
    have h4 : ((t : ℝ) + R_real) * α + R_real * Real.log (1 / α) ≤ R_real * (2 + 4 * Real.sqrt u) := by
      linarith [hta, hRa, h3]
    have h5 : R_real * (2 + 4 * Real.sqrt u) ≤ R_real * (6 * Real.sqrt u) :=
      mul_le_mul_of_nonneg_left (by linarith) hR_nonneg
    have h6 : R_real * (6 * Real.sqrt u) = 27648 * Real.sqrt n / Real.sqrt u := by
      dsimp [R_real]
      have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      field_simp [hu_pos.ne', hsu_pos.ne']
      nlinarith
    linarith [hbase, hstep1, h4, h5, h6]
  have hid : Real.sqrt n / Real.sqrt u =
      Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j := by
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq : (Real.sqrt n / Real.sqrt u) ^ 2 =
        (Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j) ^ 2 := by
      have hpow2 : ((1 / Real.sqrt 2) ^ j) ^ 2 = (1 / (2 : ℝ)) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hu_pos.le,
        Real.sq_sqrt hsn_pos.le, hpow2, div_pow, one_pow]
      dsimp [u, t]
      push_cast
      field_simp [hsn_pos.ne', pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)]
    have hlhs : 0 ≤ Real.sqrt n / Real.sqrt u := by positivity
    have hrhs : 0 ≤ Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j := by positivity
    exact (sq_eq_sq₀ hlhs hrhs).mp hsq
  linarith [hcomb, show 27648 * Real.sqrt n / Real.sqrt u =
    27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j by
    rw [mul_div_assoc, hid]; ring]

/- ### Main tail entropy theorem (`R2.H2`) -/

theorem tail_bound (hst : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k, k0 ≤ k → ∀ᶠ n : ℕ in atTop,
      let a := n.sqrt.sqrt
      let record := fun (X : List ℕ) (x : ℕ) =>
        if a ≤ x ∧ x ≤ n / (a+1) + a ∧ ¬ (n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt)
        then X.count x else 0
      Real.log ((record '' allLinesSequences n).ncard : ℝ) / Real.sqrt n ≤ ε := by
  refine ⟨max 400 (Nat.ceil ((221276 / ε) ^ 2) + 1),
    le_trans (by norm_num) (le_max_left _ _), fun k hk => ?_⟩
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
  have hk400 : 400 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ha_ge2 : 2 ≤ n.sqrt.sqrt := by
    have h4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hcut_le_n : n / (n.sqrt.sqrt + 1) + n.sqrt.sqrt ≤ n := by
    have h4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have hns_le : 4 * n.sqrt ≤ n := by
      have := Nat.sqrt_le n
      nlinarith
    have ha_le_ns : n.sqrt.sqrt ≤ n.sqrt := Nat.sqrt_le_self _
    have hdiv : n / (n.sqrt.sqrt + 1) ≤ n / 3 := Nat.div_le_div_left (by omega) (by omega)
    omega
  set a : ℕ := n.sqrt.sqrt
  set record : List ℕ → ℕ → ℕ := fun X x =>
    if a ≤ x ∧ x ≤ n / (a + 1) + a ∧ ¬ (n.sqrt ≤ k * x ∧ x ≤ k * n.sqrt)
    then X.count x else 0
  set T : Set (ℕ → ℕ) := record '' allLinesSequences n
  change Real.log (T.ncard : ℝ) / Real.sqrt n ≤ ε
  by_cases hT0 : T.ncard = 0
  · rw [hT0]; simp [hε.le]
  have hT_pos : 0 < T.ncard := Nat.pos_of_ne_zero hT0
  let J_low : Finset ℕ := (Finset.range (n + 1)).filter fun j => 1 ≤ j ∧ k * 2 ^ j < n.sqrt
  let J_upper : Finset ℕ := (Finset.range (n + 1)).filter fun j =>
    1 ≤ j ∧ k * n.sqrt < 2 ^ (j + 1) ∧ 2 ^ j ≤ n
  let J : Finset ℕ := J_low ∪ J_upper
  let B : ℕ → Finset ℕ := fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)
  let R : ℕ → ℕ := fun j => richBound n (2 ^ j)
  let Code := ∀ j : J, { g : Fin (B j.1).card → Fin (R j.1 + 1) // (∑ i, (g i).val) ≤ R j.1 }
  have hmem_sum : ∀ f ∈ T, ∀ j : J, (∑ x ∈ B j.1, f x) ≤ R j.1 := by
    rintro f ⟨X, hX, rfl⟩ ⟨j, hj⟩
    have hj1 : 1 ≤ j := by
      rcases Finset.mem_union.mp hj with h | h
      · exact (Finset.mem_filter.mp h).2.1
      · exact (Finset.mem_filter.mp h).2.1
    have ht2 : 2 ≤ 2 ^ j := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
      simpa using this
    calc
      ∑ x ∈ B j, record X x ≤ ∑ x ∈ B j, X.count x := by
        apply Finset.sum_le_sum
        intro x _
        dsimp [record]
        split_ifs <;> omega
      _ ≤ R j := allLines_block_sum_le hst ht2 hX
  let enc (f : T) : Code := fun j =>
    let e := (B j.1).equivFin.symm
    ⟨fun i => ⟨f.1 (e i).1, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (f := f.1) (fun _ _ => Nat.zero_le _) (e i).2)
      (hmem_sum f.1 f.2 j))⟩, by
      have hsum : ∑ i : Fin (B j.1).card, f.1 (e i).1 = ∑ x ∈ B j.1, f.1 x := by
        rw [← Finset.sum_coe_sort (B j.1) f.1]
        exact Fintype.sum_equiv e (fun i => f.1 (e i).1) (fun x => f.1 x.1) (fun _ => rfl)
      simpa [hsum] using hmem_sum f.1 f.2 j⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
    apply Subtype.ext
    funext x
    obtain ⟨Xf, _, rfl⟩ := hf
    obtain ⟨Xg, _, rfl⟩ := hg
    by_cases hcond : a ≤ x ∧ x ≤ n / (a + 1) + a ∧ ¬ (n.sqrt ≤ k * x ∧ x ≤ k * n.sqrt)
    · have hx2 : 2 ≤ x := le_trans ha_ge2 hcond.1
      have hxn : x ≤ n := le_trans hcond.2.1 hcut_le_n
      let j : ℕ := Nat.log 2 x
      have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by simpa using hx2)
      have hpow_le : 2 ^ j ≤ x := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : x < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
      have hj_range : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by
        have hlt : j < 2 ^ j := Nat.lt_two_pow_self
        omega)
      have hj_mem : j ∈ J := by
        have hor : k * x < n.sqrt ∨ k * n.sqrt < x := by
          have := hcond.2.2
          omega
        rcases hor with hlo | hhi
        · apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hj_range, hj1, lt_of_le_of_lt (Nat.mul_le_mul_left k hpow_le) hlo⟩
        · apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨hj_range, hj1, lt_trans hhi hlt_pow, le_trans hpow_le hxn⟩
      have hxB : x ∈ B j := Finset.mem_Ico.mpr ⟨hpow_le, by rwa [pow_succ'] at hlt_pow⟩
      let j' : J := ⟨j, hj_mem⟩
      let i : Fin (B j).card := (B j).equivFin ⟨x, hxB⟩
      have hval := congrArg (fun (c : Code) => (c j').1 i |>.val) hfg
      simpa [enc, j', i] using hval
    · simp only [record, if_neg hcond]
  have hT_fin : T.Finite := by
    have : Finite T := Finite.of_injective enc henc_inj
    exact Set.toFinite T
  have hcard_le : T.ncard ≤ ∏ j ∈ J, ((2 ^ j + R j).choose (R j)) := by
    have h1 : T.ncard = Nat.card T := (Set.ncard_def T).symm ▸ rfl
    have h2 : Nat.card T ≤ Fintype.card Code := by
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective enc henc_inj
    rw [h1]
    apply h2.trans_eq
    rw [Fintype.card_pi]
    simp_rw [card_hist_fin]
    rw [Finset.prod_coe_sort J (fun j => ((B j).card + R j).choose (R j))]
    apply Finset.prod_congr rfl
    intro j _
    have hBcard : (B j).card = 2 ^ j := by
      dsimp [B]
      rw [Nat.card_Ico]
      omega
    rw [hBcard]
  have hlog_le : Real.log (T.ncard : ℝ) ≤
      ∑ j ∈ J, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) := by
    have hcast : (T.ncard : ℝ) ≤ ∏ j ∈ J, (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) := by
      simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hcard_le
    have hle := Real.log_le_log (by exact_mod_cast hT_pos) hcast
    rwa [Real.log_prod (fun j _ => by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left (R j) (2 ^ j))).ne')] at hle
  have hsplit : ∑ j ∈ J, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
      (∑ j ∈ J_low, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ)) +
      (∑ j ∈ J_upper, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ)) := by
    have hnonneg : ∀ j, 0 ≤ Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) := fun j =>
      Real.log_nonneg (by exact_mod_cast Nat.choose_pos (Nat.le_add_left (R j) (2 ^ j)))
    have hui := Finset.sum_union_inter (s₁ := J_low) (s₂ := J_upper)
      (f := fun j => Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ))
    have hinter : 0 ≤ ∑ j ∈ J_low ∩ J_upper, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) :=
      Finset.sum_nonneg fun j _ => hnonneg j
    dsimp [J]
    linarith
  have hlow_sum : ∑ j ∈ J_low, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
      92 * Real.sqrt n / Real.sqrt k := by
    by_cases hne : J_low.Nonempty
    · let m := J_low.max' hne
      have hm_mem : m ∈ J_low := Finset.max'_mem J_low hne
      have hsub : J_low ⊆ Finset.range (m + 1) := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J_low j hj))
      have h1 : ∑ j ∈ J_low, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
          ∑ j ∈ J_low, 23 * Real.sqrt (Real.sqrt n) * (Real.sqrt 2) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.mp hj
        exact lower_block_log_le hn hk400 hj1 hj2
      have h2 : ∑ j ∈ J_low, (Real.sqrt 2) ^ j ≤ 4 * (Real.sqrt 2) ^ m := by
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_sqrt_two_pow m)
      have hm_lt : k * 2 ^ m < n.sqrt := (Finset.mem_filter.mp hm_mem).2.2
      have hm_real : (k : ℝ) * (2 : ℝ) ^ m ≤ Real.sqrt n := by
        have hns : (n.sqrt : ℝ) ≤ Real.sqrt n :=
          Real.le_sqrt_of_sq_le (by simpa [pow_two] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le n))
        exact (show (k : ℝ) * (2 : ℝ) ^ m ≤ (n.sqrt : ℝ) by exact_mod_cast hm_lt.le).trans hns
      have hm_pow : (Real.sqrt 2) ^ m ≤ Real.sqrt (Real.sqrt n) / Real.sqrt k := by
        have hsq : ((Real.sqrt 2) ^ m) ^ 2 ≤ (Real.sqrt (Real.sqrt n) / Real.sqrt k) ^ 2 := by
          rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num),
            div_pow, Real.sq_sqrt hsn_pos.le, Real.sq_sqrt hk_pos.le]
          exact (le_div_iff₀ hk_pos).mpr (by linarith)
        have hnonneg : 0 ≤ Real.sqrt (Real.sqrt n) / Real.sqrt k := by positivity
        nlinarith [sq_nonneg ((Real.sqrt 2) ^ m - Real.sqrt (Real.sqrt n) / Real.sqrt k)]
      have hmul : 23 * Real.sqrt (Real.sqrt n) * (4 * (Real.sqrt 2) ^ m) ≤
          92 * Real.sqrt n / Real.sqrt k := by
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_pow (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ 23 * Real.sqrt (Real.sqrt n))
        have h4 : 23 * Real.sqrt (Real.sqrt n) * (4 * (Real.sqrt (Real.sqrt n) / Real.sqrt k)) =
            92 * Real.sqrt n / Real.sqrt k := by
          have hsq : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
            Real.mul_self_sqrt hsn_pos.le
          field_simp [Real.sqrt_pos.mpr hk_pos |>.ne']
          nlinarith
        linarith
      rw [← Finset.mul_sum] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hmul)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hup_sum : ∑ j ∈ J_upper, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
      221184 * Real.sqrt n / Real.sqrt k := by
    by_cases hne : J_upper.Nonempty
    · let m := J_upper.min' hne
      let M := J_upper.max' hne
      have hm_mem : m ∈ J_upper := Finset.min'_mem J_upper hne
      have hm_le_M : m ≤ M := Finset.min'_le J_upper M (Finset.max'_mem J_upper hne)
      have hsub : J_upper ⊆ Finset.Icc m M := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le J_upper j hj, Finset.le_max' J_upper j hj⟩
      have h1 : ∑ j ∈ J_upper, Real.log (((2 ^ j + R j).choose (R j) : ℕ) : ℝ) ≤
          ∑ j ∈ J_upper, 27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) * (1 / Real.sqrt 2) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨_, hj1, hj2, _⟩ := Finset.mem_filter.mp hj
        exact upper_block_log_le hn hk400 hj1 hj2
      have hIcc : ∑ j ∈ Finset.Icc m M, (1 / Real.sqrt 2) ^ j ≤ 4 * (1 / Real.sqrt 2) ^ m := by
        have hbij : ∑ j ∈ Finset.Icc m M, (1 / Real.sqrt 2) ^ j =
            ∑ i ∈ Finset.range (M - m + 1), (1 / Real.sqrt 2) ^ (m + i) := by
          have hIcc_eq : Finset.Icc m M = Finset.Ico m (M + 1) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
          have hsub_eq : M + 1 - m = M - m + 1 := by omega
          rw [hsub_eq]
        rw [hbij]
        simp_rw [pow_add]
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (sum_inv_sqrt_two_pow (M - m))
          (by positivity : 0 ≤ (1 / Real.sqrt 2) ^ m)
        linarith
      have h2 : ∑ j ∈ J_upper, (1 / Real.sqrt 2) ^ j ≤ 4 * (1 / Real.sqrt 2) ^ m :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hIcc
      have hm_gt : k * n.sqrt < 2 ^ (m + 1) := (Finset.mem_filter.mp hm_mem).2.2.1
      have hns_ge4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      have hsn_le_2ns : Real.sqrt n ≤ 2 * (n.sqrt : ℝ) := by
        have hlt : n < (n.sqrt + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt n
        have h1' : Real.sqrt n ≤ (n.sqrt : ℝ) + 1 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hlt.le⟩
        have hns4 : (4 : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hns_ge4
        linarith
      have hm_real : (k : ℝ) * Real.sqrt n ≤ 4 * (2 : ℝ) ^ m := by
        have h1' : (k : ℝ) * (n.sqrt : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
          have : k * n.sqrt ≤ 2 * 2 ^ m := by rw [pow_succ'] at hm_gt; omega
          exact_mod_cast this
        nlinarith [mul_le_mul_of_nonneg_left hsn_le_2ns hk_pos.le]
      have hm_pow : (1 / Real.sqrt 2) ^ m ≤ 2 / (Real.sqrt k * Real.sqrt (Real.sqrt n)) := by
        have hden : 0 < Real.sqrt k * Real.sqrt (Real.sqrt n) := by positivity
        have hsq : ((1 / Real.sqrt 2) ^ m) ^ 2 ≤ (2 / (Real.sqrt k * Real.sqrt (Real.sqrt n))) ^ 2 := by
          have hpow2 : ((1 / Real.sqrt 2) ^ m) ^ 2 = 1 / (2 : ℝ) ^ m := by
            rw [← pow_mul, mul_comm m 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num),
              div_pow, one_pow]
          rw [hpow2, div_pow, mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hsn_pos.le]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        nlinarith [sq_nonneg ((1 / Real.sqrt 2) ^ m - 2 / (Real.sqrt k * Real.sqrt (Real.sqrt n))),
          show 0 ≤ 2 / (Real.sqrt k * Real.sqrt (Real.sqrt n)) by positivity]
      have hmul : 27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) * (4 * (1 / Real.sqrt 2) ^ m) ≤
          221184 * Real.sqrt n / Real.sqrt k := by
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_pow (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ 27648 * Real.sqrt n * Real.sqrt (Real.sqrt n))
        have h4 : 27648 * Real.sqrt n * Real.sqrt (Real.sqrt n) *
            (4 * (2 / (Real.sqrt k * Real.sqrt (Real.sqrt n)))) =
            221184 * Real.sqrt n / Real.sqrt k := by
          have hs4 : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hsn_pos
          have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
          field_simp [hs4.ne', hsk.ne']
          ring
        linarith
      rw [← Finset.mul_sum] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hmul)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have htotal : Real.log (T.ncard : ℝ) ≤ 221276 * Real.sqrt n / Real.sqrt k := by
    have h92 : 92 * Real.sqrt n / Real.sqrt k + 221184 * Real.sqrt n / Real.sqrt k =
        221276 * Real.sqrt n / Real.sqrt k := by ring
    linarith [hlog_le, hsplit, hlow_sum, hup_sum]
  have hdiv : Real.log (T.ncard : ℝ) / Real.sqrt n ≤ 221276 / Real.sqrt k := by
    rw [div_le_iff₀ hsn_pos]
    have : 221276 / Real.sqrt k * Real.sqrt n = 221276 * Real.sqrt n / Real.sqrt k := by ring
    linarith
  have hk_large : 221276 / Real.sqrt k ≤ ε := by
    have hk_ceil : ((221276 / ε) ^ 2 : ℝ) ≤ (k : ℝ) := by
      have h1 : Nat.ceil ((221276 / ε) ^ 2) ≤ k :=
        (le_trans (Nat.le_succ _) (le_max_right _ _)).trans hk
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsqrt_k : 221276 / ε ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by positivity) hk_pos.le]
      exact hk_ceil
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    rw [div_le_iff₀ hsk_pos]
    have := (div_le_iff₀ hε).mp hsqrt_k
    linarith
  exact hdiv.trans hk_large

end Tail


/- ### Block scores -/

/-- Number of histograms with the block sums of `Z`: the window about `√r` is cut into blocks
of length `√r / m + 1`. -/
private def blockProd (k m r : ℕ) (Z : List ℕ) : ℕ :=
  ∏ j ∈ Finset.range (k*m+1), Nat.multichoose (r.sqrt/m+1)
    (Z.countP fun x => decide ((r.sqrt ≤ k*x ∧ x ≤ k*r.sqrt) ∧ x/(r.sqrt/m+1) = j))

private noncomputable def score (k m r : ℕ) (Z : List ℕ) : ℝ :=
  Real.log (blockProd k m r Z : ℝ) / Real.sqrt r

private theorem block_lt {k m r x : ℕ} (hm : 1 ≤ m) (hx : r.sqrt ≤ k*x ∧ x ≤ k*r.sqrt) :
    x/(r.sqrt/m+1) < k*m+1 := by
  have h1 : r.sqrt < m*(r.sqrt/m+1) := Nat.lt_mul_div_succ _ hm
  have hw : 0 < r.sqrt/m+1 := Nat.succ_pos _
  generalize r.sqrt/m+1 = W at *
  rw [Nat.div_lt_iff_lt_mul hw]
  calc x ≤ k*(m*W) := hx.2.trans (Nat.mul_le_mul_left _ h1.le)
    _ < k*(m*W)+W := Nat.lt_add_of_pos_right hw
    _ = _ := by ring

private theorem blockProd_pos (k m r : ℕ) (Z : List ℕ) : 0 < blockProd k m r Z := by
  apply Finset.prod_pos
  intro j _
  rw [← Fintype.card_fin (r.sqrt/m+1), ← Sym.card_sym_eq_multichoose]
  exact Fintype.card_pos

private theorem countP_lines (P : Finset ℝ²) (L : Finset Line) (q : ℕ → Prop) [DecidablePred q] :
    (lineSizeSequence P L).countP (fun x => decide (q x)) =
      (L.filter fun ℓ => q (lineCount P ℓ)).card := by
  rw [← Multiset.coe_countP, lineSizeSequence, Multiset.sort_eq, lineSizeMultiset,
    Multiset.countP_map]
  simp [Finset.card_def]

/-- By Szemerédi–Trotter, only `O(√n)` lines have a size in the window. -/
private theorem window_count (hst : H2) {k n : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n.sqrt)
    {X : List ℕ} (hX : X ∈ allLinesSequences n) :
    X.countP (fun x => decide (n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt)) ≤ 82944*k^3*n.sqrt := by
  classical
  obtain ⟨P, hP, L, -, rfl⟩ := hX
  rw [countP_lines P L (fun x => n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt)]
  set s := n.sqrt with hs
  set t := s/k with htdef
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le hk).mpr hn
  let W := L.filter fun ℓ => s ≤ k*lineCount P ℓ ∧ lineCount P ℓ ≤ k*s
  have hr := hst P (W.image Subtype.val) t ht (by
    intro l hl
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨ℓ.2.2, ?_⟩
    have hnc : ((P : Set ℝ²) ∩ (ℓ.1 : Set ℝ²)).ncard = lineCount P ℓ := by
      unfold lineCount
      rw [← Set.ncard_coe_finset]
      congr 1
      ext p
      simp
    rw [hnc]
    exact Nat.div_le_of_le_mul (Finset.mem_filter.mp hℓ).2.1)
  rw [Finset.card_image_of_injective _ Subtype.val_injective, hP] at hr
  change W.card ≤ _
  have h1 : n ≤ 2*s^2 := by
    have := Nat.sqrt_le_add n
    have h2 : 2 ≤ s := by omega
    rw [← hs] at this
    nlinarith
  have h2 : s ≤ 2*k*t := by
    have h3 : s < k*(t+1) := Nat.lt_mul_div_succ s hk
    nlinarith
  have h4 : s^3 ≤ 8*k^3*t^3 := by
    calc s^3 ≤ (2*k*t)^3 := Nat.pow_le_pow_left h2 3
      _ = _ := by ring
  have h5 : n^2 ≤ 32*k^3*t^3*s := by
    calc n^2 ≤ (2*s^2)^2 := Nat.pow_le_pow_left h1 2
      _ = 4*s*s^3 := by ring
      _ ≤ 4*s*(8*k^3*t^3) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  have h6 : t^2*n ≤ 4*k^3*t^3*s := by
    calc t^2*n ≤ t^2*(2*s^2) := Nat.mul_le_mul_left _ h1
      _ = 2*t^2*s*s := by ring
      _ ≤ 2*t^2*s*(2*k*t) := Nat.mul_le_mul_left _ h2
      _ = 4*k*(t^3*s) := by ring
      _ ≤ 4*k^3*(t^3*s) := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) k))
      _ = _ := by ring
  have h7 : t^3*W.card ≤ t^3*(82944*k^3*s) := by
    calc t^3*W.card ≤ 2304*(n^2+t^2*n) := hr
      _ ≤ 2304*(32*k^3*t^3*s+4*k^3*t^3*s) := Nat.mul_le_mul_left _ (Nat.add_le_add h5 h6)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h7 (by positivity)

private theorem sum_blocks_le (q : ℕ → Prop) [DecidablePred q] (w J : ℕ) (X : List ℕ) :
    ∑ j ∈ Finset.range J, X.countP (fun x => decide (q x ∧ x/w = j)) ≤
      X.countP (fun x => decide (q x)) := by
  induction X with
  | nil => simp
  | cons a X ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, decide_eq_true_eq]
    apply Nat.add_le_add ih
    by_cases h : q a
    · simp only [h, true_and, if_true, Finset.sum_ite_eq]
      split <;> omega
    · simp [h]

private theorem multichoose_le_two_pow (w S : ℕ) : Nat.multichoose w S ≤ 2^(w+S) := by
  rw [Nat.multichoose_eq]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

private theorem score_le (hst : H2) {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn : 2*k ≤ n.sqrt) (hn' : k*m+1 ≤ n.sqrt) {X : List ℕ} (hX : X ∈ allLinesSequences n) :
    score k m n X ≤ 82944*(k:ℝ)^3+k+2 := by
  have hs0 : 0 < n.sqrt := by omega
  have hsq : (n.sqrt:ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by simpa [pow_two] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le n))
  have hpos : 0 < Real.sqrt n := lt_of_lt_of_le (by exact_mod_cast hs0) hsq
  have hle : blockProd k m n X ≤ 2^((82944*k^3+k+2)*n.sqrt) := by
    calc blockProd k m n X ≤ ∏ j ∈ Finset.range (k*m+1), 2^((n.sqrt/m+1) +
            X.countP fun x => decide ((n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt) ∧ x/(n.sqrt/m+1) = j)) :=
          Finset.prod_le_prod' fun j _ => multichoose_le_two_pow _ _
      _ = 2^((k*m+1)*(n.sqrt/m+1) + ∑ j ∈ Finset.range (k*m+1),
            X.countP fun x => decide ((n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt) ∧ x/(n.sqrt/m+1) = j)) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]; simp
      _ ≤ _ := by
          apply Nat.pow_le_pow_right (by norm_num)
          have h1 := (sum_blocks_le (fun x => n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt) (n.sqrt/m+1) (k*m+1) X).trans
            (window_count hst hk hn hX)
          have h2 : m*(n.sqrt/m) ≤ n.sqrt := Nat.mul_div_le _ _
          have h3 : n.sqrt/m ≤ n.sqrt := Nat.div_le_self _ _
          have h4 : (k*m+1)*(n.sqrt/m+1) ≤ (k+2)*n.sqrt := by
            calc _ = k*(m*(n.sqrt/m)) + n.sqrt/m + (k*m+1) := by ring
              _ ≤ k*n.sqrt + n.sqrt + n.sqrt :=
                Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h2) h3) hn'
              _ = _ := by ring
          calc _ ≤ (k+2)*n.sqrt + 82944*k^3*n.sqrt := Nat.add_le_add h4 h1
            _ = _ := by ring
  rw [score, div_le_iff₀ hpos]
  have hl := Real.log_le_log (by exact_mod_cast blockProd_pos k m n X)
    ((Nat.cast_le (α := ℝ)).mpr hle)
  push_cast at hl
  rw [Real.log_pow] at hl
  push_cast at hl
  have hc : (0:ℝ) ≤ 82944*(k:ℝ)^3+k+2 := by positivity
  calc _ ≤ _ := hl
    _ ≤ (82944*(k:ℝ)^3+k+2)*(n.sqrt:ℝ)*1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [Real.log_two_lt_d9]
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hsq hc

/-- The windowed entropy is attained, up to a logarithmic term, by the best block product. -/
private theorem band_le_score {k m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ X ∈ allLinesSequences n, rate n ((band k n '' allLinesSequences n).ncard) ≤
      score k m n X + ((k*m+1 : ℕ):ℝ)*Real.log ((n:ℝ)*n+1)/Real.sqrt n := by
  obtain ⟨X, hX, h⟩ := product_upper (allLinesSequences n) (finite_sequences n)
    (profiles_nonempty n) (n.sqrt/m+1) (k*m+1) (n*n) (Nat.succ_pos _)
    (fun x => n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt) (fun _ hx => block_lt hm hx)
    (fun _ hx => (profile_bounds hx).2)
  refine ⟨X, hX, ?_⟩
  change (band k n '' allLinesSequences n).ncard ≤ (n*n+1)^(k*m+1) * blockProd k m n X at h
  have hb := (Set.ncard_pos ((finite_sequences n).image (band k n))).mpr
    ((profiles_nonempty n).image _)
  have hl := Real.log_le_log (by exact_mod_cast hb) ((Nat.cast_le (α := ℝ)).mpr h)
  have hp : (0:ℝ) < blockProd k m n X := by exact_mod_cast blockProd_pos k m n X
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hp.ne', Real.log_pow] at hl
  rw [rate, score, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  push_cast at hl ⊢
  linarith

private theorem log_term_vanishes (c : ℝ) :
    Tendsto (fun n : ℕ => c*Real.log ((n:ℝ)*n+1)/Real.sqrt n) atTop (𝓝 0) := by
  have hlog := ((isLittleO_log_rpow_atTop (r := (1/2:ℝ)) (by norm_num)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h3 : Tendsto (fun n : ℕ => 3*(Real.log n/(n:ℝ)^(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3:ℝ))).mul hlog
  have h1 : Tendsto (fun n : ℕ => Real.log ((n:ℝ)*n+1)/Real.sqrt n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    · filter_upwards with n
      exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg (n:ℝ)])) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.sqrt_eq_rpow, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := Real.log_le_log (by positivity)
        (show (n:ℝ)*n+1 ≤ (n:ℝ)^3 by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hn')])
      rw [Real.log_pow] at h
      exact_mod_cast h
  simpa [mul_div_assoc] using (tendsto_const_nhds (x := c)).mul h1

/-- Any `N`-point block product is realized by profiles on slightly more points. -/
private theorem blockProd_le (hst : H2) {k m N M : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hN : 2*k ≤ N.sqrt) (hN' : 2*m ≤ N.sqrt)
    (hM : N + 2*(N.sqrt/m+1)*(82944*k^3*N.sqrt) ≤ M) {Y : List ℕ} (hY : Y ∈ allLinesSequences N) :
    blockProd k m N Y ≤ (allLinesSequences M).ncard := by
  classical
  have hc := window_count hst hk hN hY
  obtain ⟨P, hP, L, hL, rfl⟩ := hY
  have hLe : L = lines P := Finset.ext fun ℓ => (hL ℓ).trans mem_lines.symm
  subst hLe
  rw [countP_lines P _ (fun x => N.sqrt ≤ k*x ∧ x ≤ k*N.sqrt)] at hc
  have hw : 3 ≤ N.sqrt/m+1 := by
    have : 2 ≤ N.sqrt/m := (Nat.le_div_iff_mul_le hm).mpr hN'
    omega
  have h := product_lower M (N.sqrt/m+1) (k*m+1) hw
    (fun x => N.sqrt ≤ k*x ∧ x ≤ k*N.sqrt) P (finite_sequences M)
    (by rw [hP]; exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _).trans hM)
  refine le_trans (le_of_eq ?_) h
  unfold blockProd
  apply Finset.prod_congr rfl
  intro j _
  rw [countP_lines P _ (fun x => (N.sqrt ≤ k*x ∧ x ≤ k*N.sqrt) ∧ x/(N.sqrt/m+1) = j)]

/-- Passing from scores on `N` points to all large `M`. -/
private theorem transfer (hst : H2) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m, m0 ≤ m → ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᶠ M in atTop, ∀ Y ∈ allLinesSequences (φ M),
        score k m (φ M) Y ≤ rate M (allLinesSequences M).ncard + ε := by
  set K := 82944*k^3 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 1 ≤ k^3 := Nat.one_le_pow _ _ hk; omega
  set C : ℝ := 82944*(k:ℝ)^3+k+2 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨q, hq⟩ := exists_nat_ge (2*C/ε+1)
  have hq1R : (1:ℝ) ≤ q := le_trans (by linarith [div_pos (mul_pos two_pos hC0) hε]) hq
  have hq1 : 1 ≤ q := by exact_mod_cast hq1R
  refine ⟨4*K*q, by nlinarith [Nat.mul_le_mul hK1 hq1], fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by nlinarith [Nat.mul_le_mul hK1 hq1]
  have hφ : Tendsto (fun M : ℕ => M*q/(q+1)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b*(q+1))] with M hM
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
    exact hM.trans (Nat.le_mul_of_pos_right _ hq1)
  refine ⟨_, hφ, ?_⟩
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b*b)] with a ha
    exact Nat.le_sqrt.mpr ha
  filter_upwards [(hsqrt.comp hφ).eventually_ge_atTop (2*k+2*m+(k*m+1)+4*K*q),
    eventually_ge_atTop (q+1)] with M hs hMq Y hY
  simp only [Function.comp] at hs
  set N := M*q/(q+1) with hN
  set s := N.sqrt with hsdef
  have hNM : N*(q+1) ≤ M*q := Nat.div_mul_le_self _ _
  have hss : s*s ≤ N := Nat.sqrt_le N
  have hroom : N + 2*(s/m+1)*(K*s) ≤ M := by
    have h1 : 4*K*q*(s/m) ≤ s := (Nat.mul_le_mul_right _ hm).trans (Nat.mul_div_le _ _)
    have h2 : 4*K*q ≤ s := by omega
    have h3 : 2*q*(2*(s/m+1)*(K*s)) ≤ 2*(s*s) := by
      calc _ = (4*K*q*(s/m) + 4*K*q)*s := by ring
        _ ≤ (s+s)*s := Nat.mul_le_mul_right _ (Nat.add_le_add h1 h2)
        _ = _ := by ring
    have h4 : q*(2*(s/m+1)*(K*s)) ≤ N := by nlinarith
    have h5 : q*(N + 2*(s/m+1)*(K*s)) ≤ q*M := by nlinarith
    exact Nat.le_of_mul_le_mul_left h5 hq1
  have hprod := blockProd_le hst hk hm1 (by omega) (by omega) hroom hY
  have hscore := score_le hst hk hm1 (by omega) (by omega) hY
  have hs1 : 1 ≤ s := by nlinarith [Nat.mul_le_mul hK1 hq1]
  have hN1 : 1 ≤ N := by nlinarith
  have hNR : (0:ℝ) < N := by exact_mod_cast hN1
  have hMR : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hNMR : (N:ℝ) ≤ M := by exact_mod_cast (Nat.le_add_right _ _).trans hroom
  have hgap : (M:ℝ)*q < (N+1)*(q+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (M*q) (Nat.succ_pos q)).trans_eq (Nat.mul_comm _ _)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMR
  have hp : (0:ℝ) < blockProd k m N Y := by exact_mod_cast blockProd_pos k m N Y
  have hlog := Real.log_le_log hp ((Nat.cast_le (α := ℝ)).mpr hprod)
  have hlog0 : 0 ≤ Real.log (blockProd k m N Y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast blockProd_pos k m N Y)
  have hsc0 : 0 ≤ score k m N Y := div_nonneg hlog0 hsN.le
  have hL : Real.log (blockProd k m N Y : ℝ) = score k m N Y * Real.sqrt N := by
    rw [score, div_mul_cancel₀ _ hsN.ne']
  -- the ratio of the square roots is at least `N / M`
  have hratio : (N:ℝ)/M ≤ Real.sqrt N/Real.sqrt M := by
    rw [div_le_div_iff₀ hMR hsM]
    have h1 := Real.mul_self_sqrt hNR.le
    have h2 := Real.mul_self_sqrt hMR.le
    have h3 := Real.sqrt_le_sqrt hNMR
    calc (N:ℝ)*Real.sqrt M = Real.sqrt N*(Real.sqrt N*Real.sqrt M) := by rw [← mul_assoc, h1]
      _ ≤ Real.sqrt N*(Real.sqrt M*Real.sqrt M) := by gcongr
      _ = _ := by rw [h2]
  have hrate : score k m N Y * ((N:ℝ)/M) ≤ rate M (allLinesSequences M).ncard := by
    calc _ ≤ score k m N Y * (Real.sqrt N/Real.sqrt M) := mul_le_mul_of_nonneg_left hratio hsc0
      _ = Real.log (blockProd k m N Y : ℝ)/Real.sqrt M := by rw [hL]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hlog hsM.le
  have hloss : C*(1-(N:ℝ)/M) ≤ ε := by
    have h1 : 1-(N:ℝ)/M ≤ 2/(q+1) := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hMR]
      have hMq' : (q:ℝ)+1 ≤ M := by exact_mod_cast hMq
      have hq0 : (0:ℝ) < (q:ℝ)+1 := by positivity
      have h2 : (1-2/((q:ℝ)+1))*M*(q+1) ≤ N*(q+1) := by
        have : (1-2/((q:ℝ)+1))*M*(q+1) = (q-1)*M := by field_simp; ring
        rw [this]; nlinarith
      exact le_of_mul_le_mul_right h2 hq0
    have h2 : 2*C/ε ≤ q+1 := by linarith
    have h3 : C*(2/((q:ℝ)+1)) ≤ ε := by
      rw [div_le_iff₀ hε] at h2
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hC0.le).trans h3
  have hone : 0 ≤ 1-(N:ℝ)/M := by
    rw [sub_nonneg, div_le_one hMR]; exact hNMR
  have h9 : score k m N Y * (1-(N:ℝ)/M) ≤ C*(1-(N:ℝ)/M) :=
    mul_le_mul_of_nonneg_right hscore hone
  nlinarith

private theorem converge (r : ℕ → ℝ) (h0 : ∀ n, 0 ≤ r n) (C : ℝ) (hC : ∀ᶠ n in atTop, r n ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ M in atTop, r n ≤ r M + ε) :
    ∃ c : ℝ, Tendsto r atTop (𝓝 c) := by
  have ha : IsBoundedUnder (· ≤ ·) atTop r := isBoundedUnder_of_eventually_le hC
  have hb : IsBoundedUnder (· ≥ ·) atTop r := isBoundedUnder_of_eventually_ge (Eventually.of_forall h0)
  refine ⟨liminf r atTop, tendsto_of_le_liminf_of_limsup_le le_rfl ?_ ha hb⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le hb.isCoboundedUnder_le
  filter_upwards [h ε hε] with n hn
  have : r n - ε ≤ liminf r atTop := by
    apply le_liminf_of_le ha.isCoboundedUnder_ge
    filter_upwards [hn] with M hM
    linarith
  linarith

theorem main : H1 → H2 → type_of% @Erdos733.erdos_733.variants.limit_exists := by
  intro hscale hst
  have approx : ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k, k0 ≤ k → ∀ m, 1 ≤ m →
      ∀ᶠ n in atTop, ∃ X ∈ allLinesSequences n,
        rate n (allLinesSequences n).ncard ≤ score k m n X + 3*ε := by
    intro ε hε
    obtain ⟨k0, hk0, ht⟩ := Tail.tail_bound hst ε hε
    refine ⟨k0, hk0, fun k hk m hm => ?_⟩
    have ht := ht k hk
    change ∀ᶠ n in atTop, rate n ((tail k n '' allLinesSequences n).ncard) ≤ ε at ht
    filter_upwards [ht, cost_vanishes.eventually (gt_mem_nhds hε),
      (log_term_vanishes ((k*m+1 : ℕ):ℝ)).eventually (gt_mem_nhds hε)] with n h1 h2 h3
    obtain ⟨X, hX, hb⟩ := band_le_score (k := k) hm n
    refine ⟨X, hX, ?_⟩
    have h4 := (rate_bounds k n).2
    change cost n < ε at h2
    linarith
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b*b)] with a ha
    exact Nat.le_sqrt.mpr ha
  obtain ⟨k1, hk1, ha1⟩ := approx 1 one_pos
  apply converge (fun n => rate n (allLinesSequences n).ncard)
    (fun n => div_nonneg (Real.log_natCast_nonneg _) (Real.sqrt_nonneg _))
    (82944*(k1:ℝ)^3+k1+2+3*1)
  · filter_upwards [ha1 k1 le_rfl 1 le_rfl, hsqrt.eventually_ge_atTop (2*k1+(k1*1+1))] with n hn hs
    obtain ⟨X, hX, h⟩ := hn
    exact h.trans (add_le_add (score_le hst hk1 le_rfl (by omega) (by omega) hX) le_rfl)
  · intro ε hε
    have he : 0 < ε/5 := by linarith
    obtain ⟨k0, hk0, happ⟩ := approx _ he
    obtain ⟨k, hk, hs⟩ := hscale _ he k0
    obtain ⟨m0, hm0, htr⟩ := transfer hst (hk0.trans hk) he
    obtain ⟨m, hm, hs⟩ := hs m0
    obtain ⟨φ, hφ, hM⟩ := htr m hm
    filter_upwards [happ k hk m (hm0.trans hm), hs] with n h1 h2
    obtain ⟨X, hX, h1⟩ := h1
    filter_upwards [hφ.eventually h2, hM] with M h3 h4
    obtain ⟨Y, hY, h3⟩ := h3 X hX
    change score k m n X ≤ score k m (φ M) Y + ε/5 at h3
    have h5 := h4 Y hY
    linarith

end OMA.R_Erdos733_erdos_733_variants_limit_exists_R3

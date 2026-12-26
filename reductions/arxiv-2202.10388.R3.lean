import OMAStatements.S_arxiv_2202_10388

-- Reduction arxiv-2202.10388.R3 of On Ramsey size-linear graphs and related questions
-- Credit: @SirMacke
-- Only irreducible patterns are left. Proved here, for patterns `H` against `K_n`:
-- * deleting one vertex of `H` costs a factor `n`, and patterns may be glued at a vertex;
-- * deleting an independent set of vertices of degree at most `t` costs a factor `n ^ t`
--   (dependent random choice, as a count over `t`-tuples of host vertices);
-- * the bound by treewidth, `R(H, K_n) = O(n ^ tw(H))`, from a family of `(k+1)`-cliques in which
--   every `k`-subset of a member lies in many members;
-- * so a pattern may be assumed to have no cut vertex and treewidth above `k`, and no combination of these deletions may
--   leave a graph whose components satisfy the bound of the conjecture for the remaining exponent.
--   In particular every degree is at most `k`, every `k - 1` vertices miss a cycle, and `H` has no
--   bipartition. The case `k = 1` is proved completely.
-- H1 has the irreducible patterns for `k ≤ 4`, H2 those for `k ≥ 5`.
-- The degree cleanup `host_core` follows reduction R1 of this problem (@chenran818). The feedback
-- vertex bound contained in the last condition was found before in R1.H2.R1 (@Deldor14).
open Finset SimpleGraph

namespace OMA.R_arxiv_2202_10388_R3

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Either a large part of the host has large minimum degree, or there is an independent set. -/
theorem host_core {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (d L n : ℕ) (S : Finset W) (hS : L + d * n ≤ #S) :
    (∃ T ⊆ S, L ≤ #T ∧ ∀ v ∈ T, d ≤ #(T.filter (G.Adj v))) ∨ ∃ T ⊆ S, Gᶜ.IsNClique n T := by
  induction n generalizing S with
  | zero => exact Or.inr ⟨∅, empty_subset _, by simp⟩
  | succ n ih =>
    by_cases hg : ∀ v ∈ S, d ≤ #(S.filter (G.Adj v))
    · exact Or.inl ⟨S, le_rfl, by omega, hg⟩
    push Not at hg
    obtain ⟨v, hv, hd⟩ := hg
    have hR : insert v (S.filter (G.Adj v)) ⊆ S := insert_subset hv (filter_subset _ _)
    have hc : #(insert v (S.filter (G.Adj v))) ≤ d := (card_insert_le _ _).trans (by omega)
    have hh := card_sdiff_add_card_eq_card hR
    rw [Nat.mul_succ] at hS
    rcases ih (S \ insert v (S.filter (G.Adj v))) (by omega) with ⟨T, hT, h⟩ | ⟨T, hT, hcl⟩
    · exact Or.inl ⟨T, hT.trans sdiff_subset, h⟩
    · refine Or.inr ⟨insert v T, insert_subset hv (hT.trans sdiff_subset), hcl.insert ?_⟩
      intro b hb
      have hbb := mem_sdiff.mp (hT hb)
      rw [SimpleGraph.compl_adj]
      exact ⟨fun e => hbb.2 (by simp [e]),
        fun ha => hbb.2 (mem_insert_of_mem (mem_filter.mpr ⟨hbb.1, ha⟩))⟩

theorem good_mono {H : SimpleGraph V} {A : Finset V} {j k : ℕ} (h : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ j ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ A, f x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s))
    (hjk : j ≤ k) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ A, f x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n hn W G T hT => hC n hn W G T
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hjk)).trans hT)⟩

/-- Edgeless patterns. -/
theorem good_indep (H : SimpleGraph V) (A : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ 0 ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ A, f x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  refine ⟨#A + 1, fun n hn W G T hT => Or.inl ?_⟩
  simp only [pow_zero, mul_one] at hT
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #T by omega)
  obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (show #A ≤ #T by omega)
  let e : A ≃ T' := Fintype.equivOfCardEq (by simp [hc])
  have hv : ∀ x (hx : x ∈ A), (if h : x ∈ A then (e ⟨x, h⟩ : W) else w) = e ⟨x, hx⟩ :=
    fun x hx => dif_pos hx
  refine ⟨fun x => if h : x ∈ A then (e ⟨x, h⟩ : W) else w, fun x hx => ?_, fun x hx y hy h => ?_,
    fun x hx y hy h => (hA x hx y hy h).elim⟩
  · simp only [hv x hx]; exact hT' (e ⟨x, hx⟩).2
  · simp only [hv x hx, hv y hy] at h
    simpa using e.injective (Subtype.ext h)

/-- Deleting one vertex costs at most a factor `n`. -/
theorem good_vertex {H : SimpleGraph V} {A : Finset V} {k : ℕ} (u : V)
    (h : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (A.erase u), f x ∈ T) ∧ (∀ x ∈ (A.erase u), ∀ y ∈ (A.erase u), f x = f y → x = y) ∧
      ∀ x ∈ (A.erase u), ∀ y ∈ (A.erase u), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s)) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ (k + 1) ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ A, f x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  classical
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 1, fun n hn W G T hT => ?_⟩
  have hp : 0 < n ^ (k + 1) := pow_pos (by omega) _
  rcases host_core G (C * n ^ k) 1 n T (by
    have : C * n ^ k * n = C * n ^ (k + 1) := by ring
    rw [this]; nlinarith) with ⟨S, hST, hS, hd⟩ | h
  · obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #S by omega)
    rcases hC n hn W G _ (hd w hw) with ⟨f, h1, h2, h3⟩ | ⟨s, hs, hc⟩
    · left
      have hv : ∀ x ∈ A, x ≠ u → f x ∈ S ∧ G.Adj w (f x) := fun x hx hu =>
        mem_filter.mp (h1 x (mem_erase.mpr ⟨hu, hx⟩))
      refine ⟨Function.update f u w, fun x hx => ?_, fun x hx y hy e => ?_, fun x hx y hy e => ?_⟩
      · by_cases hu : x = u
        · subst hu; simpa using hST hw
        · simpa [hu] using hST (hv x hx hu).1
      · by_cases hu : x = u <;> by_cases hu' : y = u
        · rw [hu, hu']
        · subst hu
          simp only [Function.update_self, Function.update_of_ne hu'] at e
          exact (G.ne_of_adj (hv y hy hu').2 e).elim
        · subst hu'
          simp only [Function.update_self, Function.update_of_ne hu] at e
          exact (G.ne_of_adj (hv x hx hu).2 e.symm).elim
        · simp only [Function.update_of_ne hu', Function.update_of_ne hu] at e
          exact h2 x (mem_erase.mpr ⟨hu, hx⟩) y (mem_erase.mpr ⟨hu', hy⟩) e
      · by_cases hu : x = u <;> by_cases hu' : y = u
        · exact (H.ne_of_adj e (hu.trans hu'.symm)).elim
        · subst hu
          simpa only [Function.update_self, Function.update_of_ne hu'] using (hv y hy hu').2
        · subst hu'
          simpa only [Function.update_self, Function.update_of_ne hu] using (hv x hx hu).2.symm
        · simp only [Function.update_of_ne hu', Function.update_of_ne hu]
          exact h3 x (mem_erase.mpr ⟨hu, hx⟩) y (mem_erase.mpr ⟨hu', hy⟩) e
    · exact Or.inr ⟨s, hs.trans ((filter_subset _ _).trans hST), hc⟩
  · exact Or.inr h

/-- Deleting a set of vertices. -/
theorem good_delete {H : SimpleGraph V} {k : ℕ} (S : Finset V) :
    ∀ A : Finset V, (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (A \ S), f x ∈ T) ∧ (∀ x ∈ (A \ S), ∀ y ∈ (A \ S), f x = f y → x = y) ∧
      ∀ x ∈ (A \ S), ∀ y ∈ (A \ S), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) → (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ (k + #S) ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ A, f x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  induction S using Finset.induction_on with
  | empty => intro A h; simpa using h
  | insert u S hu ih =>
    intro A h
    rw [card_insert_of_notMem hu, ← Nat.add_assoc]
    apply good_vertex u
    apply ih
    have he : A.erase u \ S = A \ insert u S := by
      ext x; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
    rw [he]
    exact h

/-- Many disjoint copies with prescribed roots. -/
theorem pack {H : SimpleGraph V} {A : Finset V} {c : V} (hc : c ∈ A) {W : Type}
    [DecidableEq W] (G : SimpleGraph W) (n M : ℕ)
    (hM : ∀ T : Finset W, M ≤ #T → (∃ f : V → W, ((∀ x ∈ A, f x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) (j : ℕ) :
    ∀ T : Finset W, M + #A * j ≤ #T → (∃ s ⊆ T, Gᶜ.IsNClique n s) ∨
      ∃ (R : Finset W) (g : W → V → W), R ⊆ T ∧ #R = j ∧ (∀ r ∈ R, ((∀ x ∈ A, (g r) x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, (g r) x = (g r) y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G ((g r) x) ((g r) y)) ∧ g r c = r) ∧
        ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ x ∈ A, ∀ y ∈ A, g r x ≠ g r' y := by
  induction j with
  | zero => intro T _; exact Or.inr ⟨∅, fun w _ => w, by simp, by simp, by simp, by simp⟩
  | succ j ih =>
    intro T hT
    rw [Nat.mul_succ] at hT
    rcases hM T (by omega) with ⟨f, hf⟩ | h
    swap
    · exact Or.inl h
    have hi : #(A.image f) ≤ #A := card_image_le
    have hh := le_card_sdiff (A.image f) T
    rcases ih (T \ A.image f) (by omega) with ⟨s, hs, h⟩ | ⟨R, g, hR, hj, hg, hd⟩
    · exact Or.inl ⟨s, hs.trans sdiff_subset, h⟩
    right
    have hfR : f c ∉ R := fun h => (mem_sdiff.mp (hR h)).2 (mem_image_of_mem f hc)
    have hne : ∀ r ∈ R, r ≠ f c := fun r hr e => hfR (e ▸ hr)
    have hav : ∀ r ∈ R, ∀ x ∈ A, ∀ y ∈ A, g r x ≠ f y := fun r hr x hx y hy e =>
      (mem_sdiff.mp ((hg r hr).1.1 x hx)).2 (e ▸ mem_image_of_mem f hy)
    refine ⟨insert (f c) R, Function.update g (f c) f, ?_, by rw [card_insert_of_notMem hfR, hj],
      ?_, ?_⟩
    · exact insert_subset (hf.1 c hc) (hR.trans sdiff_subset)
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · simpa using hf
      · rw [Function.update_of_ne (hne r hr)]
        exact ⟨⟨fun x hx => (mem_sdiff.mp ((hg r hr).1.1 x hx)).1, (hg r hr).1.2⟩, (hg r hr).2⟩
    · intro r hr r' hr' hrr x hx y hy
      rcases mem_insert.mp hr with rfl | hr <;> rcases mem_insert.mp hr' with rfl | hr'
      · exact (hrr rfl).elim
      · rw [Function.update_self, Function.update_of_ne (hne r' hr')]
        exact (hav r' hr' y hy x hx).symm
      · rw [Function.update_self, Function.update_of_ne (hne r hr)]
        exact hav r hr x hx y hy
      · rw [Function.update_of_ne (hne r hr), Function.update_of_ne (hne r' hr')]
        exact hd r hr r' hr' hrr x hx y hy

/-- Gluing two patterns at one vertex. -/
theorem good_glue {H : SimpleGraph V} {A B : Finset V} {k : ℕ} {c : V} (hA : c ∈ A)
    (hB : c ∈ B) (hAB : ∀ x ∈ A, x ∈ B → x = c)
    (hno : ∀ x ∈ A, ∀ y ∈ B, x ≠ c → y ≠ c → ¬ H.Adj x y)
    (h1 : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ A, f x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s)) (h2 : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ B, f x ∈ T) ∧ (∀ x ∈ B, ∀ y ∈ B, f x = f y → x = y) ∧
      ∀ x ∈ B, ∀ y ∈ B, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s)) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (A ∪ B), f x ∈ T) ∧ (∀ x ∈ (A ∪ B), ∀ y ∈ (A ∪ B), f x = f y → x = y) ∧
      ∀ x ∈ (A ∪ B), ∀ y ∈ (A ∪ B), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  classical
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := h2
  refine ⟨C + #A * D, fun n hn W G T hT => ?_⟩
  rcases pack hA G n (C * n ^ k) (fun T hT => hC n hn W G T hT) (D * n ^ k) T
    (by rw [Nat.add_mul, Nat.mul_assoc] at hT; exact hT) with h | ⟨R, g, hR, hj, hg, hd⟩
  · exact Or.inr h
  rcases hD n hn W G R hj.ge with ⟨f, hf1, hf2, hf3⟩ | ⟨s, hs, h⟩
  swap
  · exact Or.inr ⟨s, hs.trans hR, h⟩
  left
  have hr := hf1 c hB
  obtain ⟨⟨g1, g2, g3⟩, gc⟩ := hg _ hr
  have key : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, g (f c) x ≠ f y := by
    intro x hx hxB y hy e
    by_cases hyc : y = c
    · subst hyc
      rw [← gc] at e
      rw [gc] at e
      exact hxB (g2 x hx y hA (e.trans gc.symm) ▸ hB)
    · have hne : f c ≠ f y := fun e => hyc (hf2 _ hB _ hy e).symm
      exact hd _ hr _ (hf1 y hy) hne x hx c hA (e.trans (hg _ (hf1 y hy)).2.symm)
  have hval : ∀ x ∈ A, x ∈ B → f x = g (f c) x := by
    intro x hx hxB
    rw [hAB x hx hxB, gc]
  refine ⟨fun x => if x ∈ B then f x else g (f c) x, fun x hx => ?_, fun x hx y hy e => ?_,
    fun x hx y hy e => ?_⟩
  · by_cases hxB : x ∈ B
    · simpa [hxB] using hR (hf1 x hxB)
    · simpa [hxB] using g1 x ((mem_union.mp hx).resolve_right hxB)
  · by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;> simp only [hxB, hyB, if_true, if_false] at e
    · exact hf2 x hxB y hyB e
    · exact (key y ((mem_union.mp hy).resolve_right hyB) hyB x hxB e.symm).elim
    · exact (key x ((mem_union.mp hx).resolve_right hxB) hxB y hyB e).elim
    · exact g2 x ((mem_union.mp hx).resolve_right hxB) y ((mem_union.mp hy).resolve_right hyB) e
  · by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;> simp only [hxB, hyB, if_true, if_false]
    · exact hf3 x hxB y hyB e
    · have hyA := (mem_union.mp hy).resolve_right hyB
      have hxc : x = c := by
        by_contra hxc
        exact hno y hyA x hxB (fun h => hyB (h ▸ hB)) hxc e.symm
      subst hxc
      have := g3 x hA y hyA e
      rwa [gc] at this
    · have hxA := (mem_union.mp hx).resolve_right hxB
      have hyc : y = c := by
        by_contra hyc
        exact hno x hxA y hyB (fun h => hxB (h ▸ hB)) hyc e
      subst hyc
      have := g3 x hxA y hA e
      rwa [gc] at this
    · exact g3 x ((mem_union.mp hx).resolve_right hxB) y ((mem_union.mp hy).resolve_right hyB) e

/-- Enlarging a copy by an independent set whose vertices have many candidates. -/
theorem extend {H : SimpleGraph V} {A : Finset V} {W : Type} [DecidableEq W]
    (G : SimpleGraph W) (S : Finset W) (f : V → W) (hf : ((∀ x ∈ A, f x ∈ S) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) (B : Finset V) :
    Disjoint A B → (∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) →
    (∀ b ∈ B, ∃ X ⊆ S, Fintype.card V ≤ #X ∧ ∀ x ∈ X, ∀ a ∈ A, H.Adj b a → G.Adj (f a) x) →
    ∃ g : V → W, ((∀ x ∈ (A ∪ B), g x ∈ S) ∧ (∀ x ∈ (A ∪ B), ∀ y ∈ (A ∪ B), g x = g y → x = y) ∧
      ∀ x ∈ (A ∪ B), ∀ y ∈ (A ∪ B), SimpleGraph.Adj H x y → SimpleGraph.Adj G (g x) (g y)) ∧ ∀ a ∈ A, g a = f a := by
  induction B using Finset.induction_on with
  | empty => intro _ _ _; exact ⟨f, by simpa using hf, fun _ _ => rfl⟩
  | insert b B hb ih =>
    intro hd hi hX
    rw [disjoint_insert_right] at hd
    obtain ⟨g, ⟨g1, g2, g3⟩, gf⟩ := ih hd.2
      (fun x hx y hy => hi x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (fun x hx => hX x (mem_insert_of_mem hx))
    obtain ⟨X, hXS, hXc, hXa⟩ := hX b (mem_insert_self _ _)
    have hbn : b ∉ A ∪ B := by simp [hd.1, hb]
    have hlt : #((A ∪ B).image g) < #X := by
      refine (card_image_le.trans_lt ?_).trans_le hXc
      rw [← card_univ]
      exact card_lt_card ⟨subset_univ _, fun h => hbn (h (mem_univ b))⟩
    obtain ⟨w, hw, hwn⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hne : ∀ x ∈ A ∪ B, x ≠ b := fun x hx e => hbn (e ▸ hx)
    have hav : ∀ x ∈ A ∪ B, g x ≠ w := fun x hx e => hwn (e ▸ mem_image_of_mem g hx)
    have hadj : ∀ x ∈ A ∪ B, H.Adj b x → G.Adj (g x) w := by
      intro x hx h
      rcases mem_union.mp hx with hx | hx
      · rw [gf x hx]; exact hXa w hw x hx h
      · exact (hi b (mem_insert_self _ _) x (mem_insert_of_mem hx) h).elim
    have hmem : ∀ x ∈ A ∪ insert b B, x = b ∨ x ∈ A ∪ B := by
      intro x hx
      simp only [mem_union, mem_insert] at hx ⊢
      tauto
    refine ⟨Function.update g b w, ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun x hx y hy e => ?_⟩,
      fun a ha => ?_⟩
    · rcases hmem x hx with h | h
      · rw [h, Function.update_self]; exact hXS hw
      · rw [Function.update_of_ne (hne x h)]; exact g1 x h
    · rcases hmem x hx with h | h <;> rcases hmem y hy with h' | h'
      · rw [h, h']
      · rw [h, Function.update_self, Function.update_of_ne (hne y h')] at e
        exact (hav y h' e.symm).elim
      · rw [h', Function.update_self, Function.update_of_ne (hne x h)] at e
        exact (hav x h e).elim
      · rw [Function.update_of_ne (hne x h), Function.update_of_ne (hne y h')] at e
        exact g2 x h y h' e
    · rcases hmem x hx with h | h <;> rcases hmem y hy with h' | h'
      · rw [h, h'] at e
        exact (H.irrefl e).elim
      · rw [h] at e
        rw [h, Function.update_self, Function.update_of_ne (hne y h')]
        exact (hadj y h' e).symm
      · rw [h'] at e
        rw [h', Function.update_self, Function.update_of_ne (hne x h)]
        exact hadj x h e.symm
      · rw [Function.update_of_ne (hne x h), Function.update_of_ne (hne y h')]
        exact g3 x h y h' e
    · rw [Function.update_of_ne (fun e : a = b => hd.1 (e ▸ ha))]
      exact gf a ha

/-- Dependent random choice, in the form of a count over all `t`-tuples of host vertices. -/
theorem rich {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) (t d m M : ℕ) (hd : ∀ v ∈ S, d ≤ #(S.filter (G.Adj v)))
    (hbig : #S ^ t * (m ^ t + M) < #S * d ^ t) (hmS : m ≤ #S) :
    ∃ A ⊆ S, M ≤ #A ∧ ∀ q : Fin t → W, (∀ i, q i ∈ A) →
      m ≤ #(S.filter fun x => ∀ i, G.Adj (q i) x) := by
  classical
  let P := Fintype.piFinset fun _ : Fin t => S
  have hP : #P = #S ^ t := by simp [P]
  let co : (Fin t → W) → Finset W := fun q => S.filter fun x => ∀ i, G.Adj (q i) x
  let Q := P.filter fun q => #(co q) < m
  let bad : (Fin t → W) → Finset (Fin t → W) := fun w => Q.filter fun q => ∀ i, q i ∈ co w
  have e1 : #S * d ^ t ≤ ∑ w ∈ P, #(co w) := by
    calc #S * d ^ t = ∑ _x ∈ S, d ^ t := by simp
      _ ≤ ∑ x ∈ S, #(P.filter fun w => ∀ i, G.Adj (w i) x) := by
        refine sum_le_sum fun x hx => ?_
        have : (Fintype.piFinset fun _ : Fin t => S.filter (G.Adj x)) ⊆
            P.filter fun w => ∀ i, G.Adj (w i) x := by
          intro w hw
          rw [Fintype.mem_piFinset] at hw
          refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (hw i)).1,
            fun i => (mem_filter.mp (hw i)).2.symm⟩
        refine le_trans ?_ (card_le_card this)
        rw [Fintype.card_piFinset]
        simpa using Nat.pow_le_pow_left (hd x hx) t
      _ = _ := by
        simp only [co, card_filter]
        exact sum_comm
  have e2 : ∑ w ∈ P, #(bad w) ≤ #S ^ t * m ^ t := by
    calc ∑ w ∈ P, #(bad w) = ∑ q ∈ Q, #(P.filter fun w => ∀ i, q i ∈ co w) := by
          simp only [bad, card_filter]
          exact sum_comm
      _ ≤ ∑ _q ∈ Q, m ^ t := by
        refine sum_le_sum fun q hq => ?_
        have : (P.filter fun w => ∀ i, q i ∈ co w) ⊆ Fintype.piFinset fun _ : Fin t => co q := by
          intro w hw
          rw [Fintype.mem_piFinset]
          intro i
          have h := mem_filter.mp hw
          refine mem_filter.mpr ⟨Fintype.mem_piFinset.mp h.1 i, fun i' => ?_⟩
          exact ((mem_filter.mp (h.2 i')).2 i).symm
        refine (card_le_card this).trans ?_
        rw [Fintype.card_piFinset]
        simpa using Nat.pow_le_pow_left (mem_filter.mp hq).2.le t
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hP.le)
  obtain ⟨w, hw, hlt⟩ : ∃ w ∈ P, #(bad w) + M ≤ #(co w) := by
    by_contra hcon
    push Not at hcon
    have : ∑ w ∈ P, #(co w) ≤ ∑ w ∈ P, (#(bad w) + M) := sum_le_sum fun w hw => (hcon w hw).le
    rw [sum_add_distrib, sum_const, smul_eq_mul, hP] at this
    rw [Nat.mul_add] at hbig
    omega
  let kill := (bad w).biUnion fun q => if h : 0 < t then {q ⟨0, h⟩} else ∅
  have hkill : #kill ≤ #(bad w) := by
    refine card_biUnion_le.trans ?_
    rw [card_eq_sum_ones]
    refine sum_le_sum fun q _ => ?_
    split_ifs <;> simp
  refine ⟨co w \ kill, sdiff_subset.trans (filter_subset _ _), ?_, fun q hq => ?_⟩
  · have := le_card_sdiff kill (co w)
    omega
  · by_contra hcon
    push Not at hcon
    have hqb : q ∈ bad w := mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      (mem_filter.mp (mem_sdiff.mp (hq i)).1).1, hcon⟩, fun i => (mem_sdiff.mp (hq i)).1⟩
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      simp at hcon
      omega
    · apply (mem_sdiff.mp (hq ⟨0, h0⟩)).2
      exact mem_biUnion.mpr ⟨q, hqb, by simp [h0]⟩

/-- Removing an independent set of vertices of degree at most `t` costs at most `n ^ t`. -/
theorem good_codegree {H : SimpleGraph V} [DecidableRel H.Adj] {A B : Finset V} {j t : ℕ}
    (hAB : Disjoint A B)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) (hdeg : ∀ b ∈ B, #(A.filter (H.Adj b)) ≤ t)
    (h : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ j ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ A, f x ∈ T) ∧ (∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s)) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ (j + t) ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (A ∪ B), f x ∈ T) ∧ (∀ x ∈ (A ∪ B), ∀ y ∈ (A ∪ B), f x = f y → x = y) ∧
      ∀ x ∈ (A ∪ B), ∀ y ∈ (A ∪ B), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  classical
  obtain ⟨C, hC⟩ := h
  set m := Fintype.card V with hm
  refine ⟨2 * (4 ^ t * (m ^ t + (C + 1)) + 1 + m), fun n hn W G T hT => ?_⟩
  set K := 4 ^ t * (m ^ t + (C + 1)) with hK
  have hp : 0 < n ^ (j + t) := pow_pos (by omega) _
  have hT2 : 2 * ((K + 1 + m) * n ^ (j + t)) ≤ #T := by rw [← Nat.mul_assoc]; exact hT
  have hge : K * n ^ (j + t) + 1 + m ≤ (K + 1 + m) * n ^ (j + t) := by nlinarith
  have hdiv : #T / (2 * n) * n ≤ #T / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc #T / (2 * n) * n * 2 = #T / (2 * n) * (2 * n) := by ring
      _ ≤ #T := Nat.div_mul_le_self _ _
  rcases host_core G (#T / (2 * n)) (K * n ^ (j + t) + 1 + m) n T (by omega) with
    ⟨S, hST, hS, hd⟩ | h
  swap
  · exact Or.inr h
  have hSpos : 0 < #S := by omega
  have hd4 : #S ^ t ≤ (4 * n) ^ t * (#T / (2 * n)) ^ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp
    rw [← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    have hnp : n ≤ n ^ (j + t) := Nat.le_self_pow (by omega) n
    have h1 : 1 ≤ #T / (2 * n) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    have h2 := Nat.lt_div_mul_add (a := #T) (b := 2 * n) (by omega)
    have h3 := card_le_card hST
    nlinarith
  have hbig : #S ^ t * (m ^ t + (C + 1) * n ^ j) < #S * (#T / (2 * n)) ^ t := by
    have hnj : 0 < n ^ j := pow_pos (by omega) _
    have h1 : m ^ t + (C + 1) * n ^ j ≤ (m ^ t + (C + 1)) * n ^ j := by nlinarith [Nat.zero_le (m ^ t)]
    have h2 : (4 * n) ^ t * (m ^ t + (C + 1) * n ^ j) < #S := by
      calc (4 * n) ^ t * (m ^ t + (C + 1) * n ^ j)
          ≤ (4 * n) ^ t * ((m ^ t + (C + 1)) * n ^ j) := Nat.mul_le_mul_left _ h1
        _ = K * n ^ (j + t) := by rw [hK, Nat.mul_pow, pow_add]; ring
        _ < #S := by omega
    have hdp : 0 < (#T / (2 * n)) ^ t := by
      rcases Nat.eq_zero_or_pos ((#T / (2 * n)) ^ t) with h0 | h0
      · rw [h0, Nat.mul_zero] at hd4
        exact absurd hd4 (by have := pow_pos hSpos t; omega)
      · exact h0
    calc #S ^ t * (m ^ t + (C + 1) * n ^ j)
        ≤ ((4 * n) ^ t * (#T / (2 * n)) ^ t) * (m ^ t + (C + 1) * n ^ j) :=
          Nat.mul_le_mul_right _ hd4
      _ = ((4 * n) ^ t * (m ^ t + (C + 1) * n ^ j)) * (#T / (2 * n)) ^ t := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right h2 hdp
  obtain ⟨A', hA', hcard, hrich⟩ := rich G S t _ m _ hd hbig (by omega)
  have hnj : 0 < n ^ j := pow_pos (by omega) _
  rcases hC n hn W G A' (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ C)) hcard) with
    ⟨f, f1, f2, f3⟩ | ⟨s, hs, hcl⟩
  swap
  · exact Or.inr ⟨s, hs.trans (hA'.trans hST), hcl⟩
  left
  obtain ⟨a0, ha0⟩ := card_pos.mp (show 0 < #A' by nlinarith)
  obtain ⟨g, ⟨g1, g2, g3⟩, -⟩ := extend G S f ⟨fun x hx => hA' (f1 x hx), f2, f3⟩ B hAB hB (by
    intro b hb
    let l := (A.filter (H.Adj b)).toList
    let q : Fin t → W := fun i => if h : i.1 < l.length then f (l.get ⟨i.1, h⟩) else a0
    refine ⟨_, filter_subset _ _, hrich q fun i => ?_, fun x hx a ha hab => ?_⟩
    · by_cases h : i.1 < l.length
      · simp only [q, h, dif_pos]
        exact f1 _ (mem_filter.mp (mem_toList.mp (l.get_mem ⟨i.1, h⟩))).1
      · simpa only [q, h, dif_neg, not_false_iff] using ha0
    · have hal : a ∈ l := mem_toList.mpr (mem_filter.mpr ⟨ha, hab⟩)
      obtain ⟨i, hi⟩ := List.get_of_mem hal
      have hlt : i.1 < t := lt_of_lt_of_le i.2 (by simpa [l] using hdeg b hb)
      have := (mem_filter.mp hx).2 ⟨i.1, hlt⟩
      simp only [q, i.2, dif_pos] at this
      rwa [← hi])
  exact ⟨g, fun x hx => hST (g1 x hx), g2, g3⟩

/-- Connectedness of an induced subgraph, in terms of edge cuts. -/
theorem conn_iff (H : SimpleGraph V) (R : Finset V) :
    (H.induce (R : Set V)).Connected ↔ R.Nonempty ∧ (∀ X₀ : Finset V, X₀ ⊆ R → X₀.Nonempty → X₀ ≠ R → ∃ x ∈ X₀, ∃ y ∈ R, y ∉ X₀ ∧ SimpleGraph.Adj H x y) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨r, hr⟩⟩ := h.nonempty
    refine ⟨⟨r, hr⟩, fun X hX hXn hne => ?_⟩
    obtain ⟨x, hx⟩ := hXn
    obtain ⟨y, hy, hyX⟩ := exists_of_ssubset (hX.ssubset_of_ne hne)
    obtain ⟨p⟩ := h.preconnected ⟨x, hX hx⟩ ⟨y, hy⟩
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {z | z.1 ∈ X} hx hyX
    exact ⟨d.fst.1, h1, d.snd.1, d.snd.2, h2, d.adj⟩
  · rintro ⟨⟨r, hr⟩, h⟩
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨r, hr⟩, ?_⟩
    let X := R.filter fun z => ∃ hz : z ∈ R, (H.induce (R : Set V)).Reachable ⟨r, hr⟩ ⟨z, hz⟩
    have hXR : X = R := by
      by_contra hne
      obtain ⟨x, hx, y, hy, hyX, ha⟩ := h X (filter_subset _ _)
        ⟨r, mem_filter.mpr ⟨hr, hr, Reachable.refl _⟩⟩ hne
      obtain ⟨-, hxR, hre⟩ := mem_filter.mp hx
      refine hyX (mem_filter.mpr ⟨hy, hy, hre.trans (Adj.reachable ?_)⟩)
      exact ha
    rintro ⟨w, hw⟩
    have : w ∈ X := by rw [hXR]; exact hw
    exact (mem_filter.mp this).2.2

theorem vol_eq (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) :
    (∑ x ∈ R, #((R).filter (SimpleGraph.Adj H x))) = 2 * (H.induce (R : Set V)).edgeSet.ncard := by
  classical
  have h := (H.induce (R : Set V)).sum_degrees_eq_twice_card_edges
  rw [show (H.induce (R : Set V)).edgeSet.ncard = #(H.induce (R : Set V)).edgeFinset by
    rw [Set.ncard_eq_toFinset_card']; rfl, ← h]
  rw [← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← card_neighborFinset_eq_degree]
  refine (card_bij (fun (y : (R : Set V)) _ => y.1) ?_ ?_ ?_).symm
  · intro y hy
    exact mem_filter.mpr ⟨y.2, by simpa using hy⟩
  · intro y _ z _ e
    exact Subtype.ext e
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    exact ⟨⟨y, h1⟩, by simpa using h2, rfl⟩

theorem vol_insert (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) (c : V)
    (hc : c ∉ R) : (∑ x ∈ (insert c R), #(((insert c R)).filter (SimpleGraph.Adj H x))) = (∑ x ∈ R, #((R).filter (SimpleGraph.Adj H x))) + 2 * #(R.filter (H.Adj c)) := by
  rw [sum_insert hc]
  have h1 : #((insert c R).filter (H.Adj c)) = #(R.filter (H.Adj c)) := by
    rw [filter_insert, if_neg (H.irrefl)]
  have h2 : ∀ x ∈ R, #((insert c R).filter (H.Adj x)) =
      #(R.filter (H.Adj x)) + if H.Adj c x then 1 else 0 := by
    intro x hx
    rw [filter_insert]
    by_cases h : H.Adj x c
    · rw [if_pos h, if_pos h.symm, card_insert_of_notMem (by simp [hc])]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), Nat.add_zero]
  have h3 : (∑ x ∈ R, if H.Adj c x then 1 else 0) = #(R.filter (H.Adj c)) := by rw [card_filter]
  rw [h1, sum_congr rfl h2, sum_add_distrib, h3]
  omega

theorem vol_lower (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V)
    (hR : R.Nonempty) (h : (∀ X₀ : Finset V, X₀ ⊆ R → X₀.Nonempty → X₀ ≠ R → ∃ x ∈ X₀, ∃ y ∈ R, y ∉ X₀ ∧ SimpleGraph.Adj H x y)) : 2 * #R ≤ (∑ x ∈ R, #((R).filter (SimpleGraph.Adj H x))) + 2 := by
  have key : ∀ s, 1 ≤ s → s ≤ #R → ∃ X ⊆ R, #X = s ∧ 2 * s ≤ (∑ x ∈ X, #((X).filter (SimpleGraph.Adj H x))) + 2 := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨r, hr⟩ := hR
      exact ⟨{r}, by simpa using hr, by simp, by omega⟩
    | succ s hs ih =>
      intro hsR
      obtain ⟨X, hX, hc, hv⟩ := ih (by omega)
      obtain ⟨x, hx, y, hy, hyX, ha⟩ := h X hX (card_pos.mp (by omega))
        (fun e => by rw [e] at hc; omega)
      refine ⟨insert y X, insert_subset hy hX, by rw [card_insert_of_notMem hyX, hc], ?_⟩
      rw [vol_insert H X y hyX]
      have : 0 < #(X.filter (H.Adj y)) := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, ha.symm⟩⟩
      omega
  obtain ⟨X, hX, hc, hv⟩ := key #R (card_pos.mpr hR) le_rfl
  rwa [eq_of_subset_of_card_le hX hc.ge] at hv

theorem vol_union (H : SimpleGraph V) [DecidableRel H.Adj] (X Y : Finset V)
    (hd : Disjoint X Y) (hno : ∀ x ∈ X, ∀ y ∈ Y, ¬ H.Adj x y) :
    (∑ x ∈ (X ∪ Y), #(((X ∪ Y)).filter (SimpleGraph.Adj H x))) = (∑ x ∈ X, #((X).filter (SimpleGraph.Adj H x))) + (∑ x ∈ Y, #((Y).filter (SimpleGraph.Adj H x))) := by
  rw [sum_union hd]
  congr 1 <;> refine sum_congr rfl fun x hx => ?_ <;> congr 1 <;> ext z <;>
    simp only [mem_filter, mem_union]
  · exact ⟨fun h => ⟨h.1.resolve_right fun hz => hno x hx z hz h.2, h.2⟩,
      fun h => ⟨Or.inl h.1, h.2⟩⟩
  · exact ⟨fun h => ⟨h.1.resolve_left fun hz => hno z hz x hx h.2.symm, h.2⟩,
      fun h => ⟨Or.inr h.1, h.2⟩⟩

/-- One side of a cut vertex stays connected. -/
theorem conn_side (H : SimpleGraph V) (A X Y : Finset V) (c : V) (hA : A = insert c (X ∪ Y))
    (hcX : c ∉ X) (_hd : Disjoint X Y) (hno : ∀ x ∈ X, ∀ y ∈ Y, ¬ H.Adj x y) (h : (∀ X₀ : Finset V, X₀ ⊆ A → X₀.Nonempty → X₀ ≠ A → ∃ x ∈ X₀, ∃ y ∈ A, y ∉ X₀ ∧ SimpleGraph.Adj H x y)) :
    (∀ X₀ : Finset V, X₀ ⊆ (insert c X) → X₀.Nonempty → X₀ ≠ (insert c X) → ∃ x ∈ X₀, ∃ y ∈ (insert c X), y ∉ X₀ ∧ SimpleGraph.Adj H x y) := by
  have key : ∀ Z ⊆ X, Z.Nonempty → ∃ x ∈ Z, ∃ y ∈ insert c X, y ∉ Z ∧ H.Adj x y := by
    intro Z hZ hZn
    obtain ⟨x, hx, y, hy, hyZ, ha⟩ := h Z (by
      rw [hA]; exact hZ.trans (subset_union_left.trans (subset_insert _ _))) hZn (fun e =>
        hcX (hZ (e ▸ hA ▸ mem_insert_self _ _)))
    refine ⟨x, hx, y, ?_, hyZ, ha⟩
    rw [hA] at hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_insert_self _ _
    · rcases mem_union.mp hy with hy | hy
      · exact mem_insert_of_mem hy
      · exact (hno x (hZ hx) y hy ha).elim
  intro Z hZ hZn hne
  by_cases hcZ : c ∈ Z
  · obtain ⟨x, hx, y, hy, hyZ, ha⟩ := key (insert c X \ Z) (by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
      exact (mem_insert.mp h1).resolve_left fun e => h2 (e ▸ hcZ))
      (sdiff_nonempty.mpr fun h' => hne (hZ.antisymm h'))
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    refine ⟨y, ?_, x, h1, h2, ha.symm⟩
    by_contra hy'
    exact hyZ (mem_sdiff.mpr ⟨hy, hy'⟩)
  · exact key Z (fun z hz => (mem_insert.mp (hZ hz)).resolve_left fun e => hcZ (e ▸ hz)) hZn

/-- Two patterns with no edges between them. -/
theorem good_disjoint {H : SimpleGraph V} {X Y : Finset V} {k : ℕ} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hd : Disjoint X Y) (hno : ∀ x ∈ X, ∀ y ∈ Y, ¬ H.Adj x y)
    (h1 : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ X, f x ∈ T) ∧ (∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) ∧
      ∀ x ∈ X, ∀ y ∈ X, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s)) (h2 : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ Y, f x ∈ T) ∧ (∀ x ∈ Y, ∀ y ∈ Y, f x = f y → x = y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s)) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (X ∪ Y), f x ∈ T) ∧ (∀ x ∈ (X ∪ Y), ∀ y ∈ (X ∪ Y), f x = f y → x = y) ∧
      ∀ x ∈ (X ∪ Y), ∀ y ∈ (X ∪ Y), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  obtain ⟨p, hp⟩ := hX
  obtain ⟨c, hc⟩ := hY
  have hcX : c ∉ X := fun h => (disjoint_left.mp hd h) hc
  have h0 : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ ({p, c} : Finset V), f x ∈ T) ∧ (∀ x ∈ ({p, c} : Finset V), ∀ y ∈ ({p, c} : Finset V), f x = f y → x = y) ∧
      ∀ x ∈ ({p, c} : Finset V), ∀ y ∈ ({p, c} : Finset V), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
    refine good_mono (good_indep H {p, c} ?_) (Nat.zero_le k)
    intro x hx y hy ha
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact H.irrefl ha
    · exact hno _ hp _ hc ha
    · exact hno _ hp _ hc ha.symm
    · exact H.irrefl ha
  have h3 := good_glue (c := p) hp (by simp) (by
      intro x hx hx'
      simp only [mem_insert, mem_singleton] at hx'
      exact hx'.resolve_right fun e => hcX (e ▸ hx)) (by
      intro x hx y hy _ hyp ha
      simp only [mem_insert, mem_singleton] at hy
      exact hno x hx c hc (hy.resolve_left hyp ▸ ha)) h1 h0
  have h4 := good_glue (c := c) (by simp) hc (by
      intro x hx hxY
      simp only [mem_union, mem_insert, mem_singleton] at hx
      rcases hx with hx | rfl | hx
      · exact (disjoint_left.mp hd hx hxY).elim
      · exact (disjoint_left.mp hd hp hxY).elim
      · exact hx) (by
      intro x hx y hy hxc _ ha
      simp only [mem_union, mem_insert, mem_singleton] at hx
      rcases hx with hx | rfl | hx
      · exact hno x hx y hy ha
      · exact hno _ hp y hy ha
      · exact hxc hx) h3 h2
  have he : X ∪ {p, c} ∪ Y = X ∪ Y := by
    ext z
    simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ((h | rfl | rfl) | h)
      exacts [Or.inl h, Or.inl hp, Or.inr hc, Or.inr h]
    · rintro (h | h)
      exacts [Or.inl (Or.inl h), Or.inr h]
  rw [he] at h4
  exact h4

/-- It is enough to treat connected subsets. -/
theorem good_of_conn {H : SimpleGraph V} {j : ℕ} (N : ℕ) : ∀ Q : Finset V, #Q ≤ N →
    (∀ R ⊆ Q, (H.induce (R : Set V)).Connected → (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ j ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ R, f x ∈ T) ∧ (∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y) ∧
      ∀ x ∈ R, ∀ y ∈ R, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s)) → (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ j ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ Q, f x ∈ T) ∧ (∀ x ∈ Q, ∀ y ∈ Q, f x = f y → x = y) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  induction N with
  | zero =>
    intro Q hQ _
    have : Q = ∅ := card_eq_zero.mp (by omega)
    subst this
    exact good_mono (good_indep H ∅ (by simp)) (Nat.zero_le j)
  | succ N ih =>
    intro Q hQ h
    by_cases hc : (H.induce (Q : Set V)).Connected
    · exact h Q le_rfl hc
    rcases Q.eq_empty_or_nonempty with rfl | hQn
    · exact good_mono (good_indep H ∅ (by simp)) (Nat.zero_le j)
    rw [conn_iff] at hc
    push Not at hc
    obtain ⟨X, hX, hXn, hne, hno⟩ := hc hQn
    have hYn : (Q \ X).Nonempty := sdiff_nonempty.mpr fun h' => hne (hX.antisymm h')
    have hcard := card_sdiff_add_card_eq_card hX
    have := card_pos.mpr hXn
    have := card_pos.mpr hYn
    have hg := good_disjoint hXn hYn disjoint_sdiff
      (fun x hx y hy => hno x hx y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2)
      (ih X (by omega) fun R hR => h R (hR.trans hX))
      (ih (Q \ X) (by omega) fun R hR => h R (hR.trans sdiff_subset))
    rw [union_sdiff_of_subset hX] at hg
    exact hg

/-- From the graph induced on `R` back to the pattern `R` in `H`. -/
theorem good_transfer {H : SimpleGraph V} {k : ℕ} (R : Finset V) (hR : R.Nonempty)
    (h : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (univ : Finset (R : Set V)), f x ∈ T) ∧ (∀ x ∈ (univ : Finset (R : Set V)), ∀ y ∈ (univ : Finset (R : Set V)), f x = f y → x = y) ∧
      ∀ x ∈ (univ : Finset (R : Set V)), ∀ y ∈ (univ : Finset (R : Set V)), SimpleGraph.Adj (H.induce (R : Set V)) x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s)) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ R, f x ∈ T) ∧ (∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y) ∧
      ∀ x ∈ R, ∀ y ∈ R, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  classical
  obtain ⟨r, hr⟩ := hR
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn W G T hT => ?_⟩
  rcases hC n hn W G T hT with ⟨f, h1, h2, h3⟩ | h
  swap
  · exact Or.inr h
  left
  have hv : ∀ x (hx : x ∈ R), (if h : x ∈ R then f ⟨x, h⟩ else f ⟨r, hr⟩) = f ⟨x, hx⟩ :=
    fun x hx => dif_pos hx
  refine ⟨fun x => if h : x ∈ R then f ⟨x, h⟩ else f ⟨r, hr⟩, fun x hx => ?_, fun x hx y hy e => ?_,
    fun x hx y hy e => ?_⟩
  · simp only [hv x hx]; exact h1 _ (mem_univ _)
  · simp only [hv x hx, hv y hy] at e
    exact congrArg Subtype.val (h2 _ (mem_univ _) _ (mem_univ _) e)
  · simp only [hv x hx, hv y hy]
    exact h3 _ (mem_univ _) _ (mem_univ _) e

theorem two_choose (k : ℕ) : 2 * (k + 1).choose 2 = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ' (k + 1) 1, Nat.mul_add, ih, Nat.choose_one_right]
    ring

/-- Double counting of pairs (clique, common neighbour). `K j` stands for the `j`-cliques in `T`. -/
theorem clique_count {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (T : Finset W) (K : ℕ → Finset (Finset W))
    (hK : ∀ j s, s ∈ K j ↔ s ⊆ T ∧ #s = j ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y)
    (φ : Finset W → ℕ) (j : ℕ) :
    ∑ Q ∈ K j, ∑ x ∈ T.filter (fun x => ∀ q ∈ Q, G.Adj q x), φ (insert x Q) =
      (j + 1) * ∑ P ∈ K (j + 1), φ P := by
  have h : (j + 1) * ∑ P ∈ K (j + 1), φ P = ∑ P ∈ K (j + 1), ∑ _x ∈ P, φ P := by
    rw [mul_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [sum_const, ((hK _ _).mp hP).2.1, smul_eq_mul]
  rw [h, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Q, x⟩ hp
    obtain ⟨hQ, hx⟩ := mem_sigma.mp hp
    obtain ⟨h1, h2, h3⟩ := (hK _ _).mp hQ
    obtain ⟨hxT, hxQ⟩ := mem_filter.mp hx
    have hn : x ∉ Q := fun h => G.irrefl (hxQ x h)
    refine mem_sigma.mpr ⟨(hK _ _).mpr ⟨insert_subset hxT h1,
      by rw [card_insert_of_notMem hn, h2], ?_⟩, mem_insert_self _ _⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact (hab rfl).elim
    · exact (hxQ b hb).symm
    · exact hxQ a ha
    · exact h3 a ha b hb hab
  · rintro ⟨P, x⟩ hp
    obtain ⟨hP, hx⟩ := mem_sigma.mp hp
    obtain ⟨h1, h2, h3⟩ := (hK _ _).mp hP
    refine mem_sigma.mpr ⟨(hK _ _).mpr ⟨(erase_subset _ _).trans h1,
      by rw [card_erase_of_mem hx, h2]; rfl, fun a ha b hb => h3 a (mem_of_mem_erase ha) b
        (mem_of_mem_erase hb)⟩, mem_filter.mpr ⟨h1 hx, fun q hq => ?_⟩⟩
    exact h3 q (mem_of_mem_erase hq) x hx (ne_of_mem_erase hq)
  · rintro ⟨Q, x⟩ hp
    have hx := (mem_filter.mp (mem_sigma.mp hp).2).2
    have hn : x ∉ Q := fun h => G.irrefl (hx x h)
    simp only [erase_insert hn]
  · rintro ⟨P, x⟩ hp
    have hx : x ∈ P := (mem_sigma.mp hp).2
    simp only [insert_erase hx]
  · rintro ⟨Q, x⟩ _
    rfl

/-- Few vertices have small degree when there is no independent `n`-set. -/
theorem degree_sum {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (n d : ℕ)
    (S : Finset W) (hS : ¬ ∃ s ⊆ S, Gᶜ.IsNClique n s) :
    d * #S ≤ ∑ x ∈ S, #(S.filter (G.Adj x)) + d * (d * n) := by
  set L := S.filter fun x => #(S.filter (G.Adj x)) < d with hL
  have hLS : L ⊆ S := filter_subset _ _
  have hc : #L ≤ d * n := by
    by_contra hcon
    rcases host_core G d 1 n L (by omega) with ⟨R, hR, h1, h2⟩ | ⟨s, hs, h⟩
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #R by omega)
      have h3 := (mem_filter.mp (hR hx)).2
      have h4 := card_le_card (filter_subset_filter (G.Adj x) (hR.trans hLS))
      have h5 := h2 x hx
      omega
    · exact hS ⟨s, hs.trans hLS, h⟩
  have h1 : d * #(S \ L) ≤ ∑ x ∈ S, #(S.filter (G.Adj x)) := by
    calc d * #(S \ L) = ∑ _x ∈ S \ L, d := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ S \ L, #(S.filter (G.Adj x)) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
        by_contra hcon
        exact hx2 (mem_filter.mpr ⟨hx1, by omega⟩)
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have h2 := card_sdiff_add_card_eq_card hLS
  calc d * #S = d * #(S \ L) + d * #L := by rw [← h2, Nat.mul_add]
    _ ≤ _ := Nat.add_le_add h1 (Nat.mul_le_mul_left _ hc)

/-- Cliques of consecutive sizes grow by a constant factor in a host with `R * (4 * n) ^ j`
vertices and no independent `n`-set. -/
theorem clique_growth {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (T : Finset W) (K : ℕ → Finset (Finset W))
    (hK : ∀ j s, s ∈ K j ↔ s ⊆ T ∧ #s = j ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y)
    (n : ℕ) (hn : 1 ≤ n) (hT : ¬ ∃ s ⊆ T, Gᶜ.IsNClique n s) (j : ℕ) :
    ∀ R, 1 ≤ R → R * (4 * n) ^ j ≤ #T → 0 < #(K j) ∧ R * #(K j) ≤ (j + 1) * #(K (j + 1)) := by
  have cc := fun j => clique_count G T K hK (fun _ => 1) j
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at cc
  induction j with
  | zero =>
    intro R _ hR
    have h0 : K 0 = {∅} := by
      ext s; rw [hK, mem_singleton, card_eq_zero]
      constructor
      · exact fun h => h.2.1
      · rintro rfl; simp
    have := cc 0
    rw [h0, sum_singleton] at this
    simp only [notMem_empty, false_imp_iff, implies_true, filter_true] at this
    rw [← this, h0, card_singleton]
    simpa using hR
  | succ j ih =>
    intro R hR hRT
    obtain ⟨h0, h1⟩ := ih (4 * n * R) (by nlinarith) (by
      calc 4 * n * R * (4 * n) ^ j = R * (4 * n) ^ (j + 1) := by ring
        _ ≤ _ := hRT)
    have hpos : 0 < #(K (j + 1)) := by
      by_contra hcon
      have h2 : #(K (j + 1)) = 0 := by omega
      rw [h2, Nat.mul_zero] at h1
      have : 0 < 4 * n * R * #(K j) := by positivity
      omega
    refine ⟨hpos, ?_⟩
    have e2 := clique_count G T K hK (fun P => #(T.filter fun x => ∀ q ∈ P, G.Adj q x)) j
    rw [show ∑ P ∈ K (j + 1), #(T.filter fun x => ∀ q ∈ P, G.Adj q x) =
      (j + 1 + 1) * #(K (j + 1 + 1)) from cc (j + 1)] at e2
    have e3 : (2 * R) * ((j + 1) * #(K (j + 1))) ≤
        (j + 1) * ((j + 1 + 1) * #(K (j + 1 + 1))) + #(K j) * (2 * R * (2 * R * n)) := by
      rw [← e2, ← cc j, mul_sum, ← smul_eq_mul (#(K j)), ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun Q _ => ?_
      refine (degree_sum G n (2 * R) _ fun ⟨s, hs, h⟩ =>
        hT ⟨s, hs.trans (filter_subset _ _), h⟩).trans (Nat.add_le_add_right ?_ _)
      refine sum_le_sum fun x _ => card_le_card fun y hy => ?_
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      obtain ⟨hy3, hy4⟩ := mem_filter.mp hy1
      refine mem_filter.mpr ⟨hy3, fun q hq => ?_⟩
      rcases mem_insert.mp hq with rfl | hq
      · exact hy2
      · exact hy4 q hq
    have e4 : #(K j) * (2 * R * (2 * R * n)) ≤ R * ((j + 1) * #(K (j + 1))) := by
      calc #(K j) * (2 * R * (2 * R * n)) = R * (4 * n * R * #(K j)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have e5 : (j + 1) * (R * #(K (j + 1))) ≤ (j + 1) * ((j + 1 + 1) * #(K (j + 1 + 1))) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left e5 (Nat.succ_pos j)

/-- A family of `(k+1)`-cliques in which every `k`-subset of a member lies in many members. -/
theorem clique_family {W : Type} [DecidableEq W] (k m : ℕ) (A B : Finset (Finset W))
    (hA : ∀ s ∈ A, #s = k + 1) (hB : ∀ s ∈ A, ∀ x ∈ s, s.erase x ∈ B) (hAB : m * #B < #A) :
    ∃ F ⊆ A, F.Nonempty ∧ ∀ s ∈ F, ∀ x ∈ s, m ≤ #(F.filter fun t => s.erase x ⊆ t) := by
  let sh : Finset (Finset W) → Finset (Finset W) := fun F => B.filter fun P =>
    ∃ s ∈ F, ∃ x ∈ s, s.erase x = P
  obtain ⟨F, hF, hmax⟩ := exists_max_image A.powerset
    (fun F => (#F : ℤ) - m * #(sh F)) ⟨∅, empty_mem_powerset _⟩
  have hFA := mem_powerset.mp hF
  refine ⟨F, hFA, ?_, fun s hs x hx => ?_⟩
  · by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have h := hmax A (mem_powerset_self _)
    have h0 : sh ∅ = ∅ := by simp [sh]
    have h1 : #(sh A) ≤ #B := card_le_card (filter_subset _ _)
    have h2 : m * #(sh A) ≤ m * #B := Nat.mul_le_mul_left _ h1
    simp only [hcon, h0, card_empty] at h
    push_cast at h
    have h3 : ((m * #(sh A) : ℕ) : ℤ) < #A := by exact_mod_cast h2.trans_lt hAB
    push_cast at h3
    simp only [mul_zero, sub_zero] at h
    linarith
  · by_contra hcon
    push Not at hcon
    set P := s.erase x with hP
    set D := F.filter fun t => P ⊆ t with hD
    have h := hmax (F \ D) (mem_powerset.mpr (sdiff_subset.trans hFA))
    have h1 := card_sdiff_add_card_eq_card (show D ⊆ F from filter_subset _ _)
    have hPF : P ∈ sh F := mem_filter.mpr ⟨hB s (hFA hs) x hx, s, hs, x, hx, rfl⟩
    have h2 : sh (F \ D) ⊆ (sh F).erase P := by
      intro Q hQ
      obtain ⟨hQB, t, ht, y, hy, e⟩ := mem_filter.mp hQ
      obtain ⟨ht1, ht2⟩ := mem_sdiff.mp ht
      refine mem_erase.mpr ⟨fun hQP => ht2 (mem_filter.mpr ⟨ht1, ?_⟩),
        mem_filter.mpr ⟨hQB, t, ht1, y, hy, e⟩⟩
      rw [← hQP, ← e]
      exact erase_subset _ _
    have h3 := card_le_card h2
    rw [card_erase_of_mem hPF] at h3
    have h4 := card_pos.mpr ⟨P, hPF⟩
    have h5 : m * #(sh (F \ D)) + m ≤ m * #(sh F) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have h6 : ((m * #(sh (F \ D)) + m : ℕ) : ℤ) ≤ ((m * #(sh F) : ℕ) : ℤ) := by exact_mod_cast h5
    push_cast at h6
    have h7 : (#F : ℤ) = #(F \ D) + #D := by exact_mod_cast h1.symm
    have h8 : (#D : ℤ) < m := by exact_mod_cast hcon
    linarith

/-- The treewidth bound: `L` is a chordal supergraph of `H` with elimination order `r`. -/
theorem good_width {H : SimpleGraph V} {k : ℕ} (L : SimpleGraph V) (r : V → ℕ)
    (hr : Function.Injective r) (hHL : H ≤ L)
    (hw : ∀ v : V, L.IsClique {u | L.Adj u v ∧ r u < r v} ∧
      {u | L.Adj u v ∧ r u < r v}.ncard ≤ k) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (univ : Finset V), f x ∈ T) ∧ (∀ x ∈ (univ : Finset V), ∀ y ∈ (univ : Finset V), f x = f y → x = y) ∧
      ∀ x ∈ (univ : Finset V), ∀ y ∈ (univ : Finset V), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  classical
  set m := Fintype.card V with hm
  refine ⟨(k + 1) * (m + 1) * 4 ^ k, fun n hn W G T hT => ?_⟩
  by_cases hind : ∃ s ⊆ T, Gᶜ.IsNClique n s
  · exact Or.inr hind
  left
  let K : ℕ → Finset (Finset W) := fun j =>
    (T.powersetCard j).filter fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y
  have hK : ∀ j s, s ∈ K j ↔ s ⊆ T ∧ #s = j ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y := by
    intro j s
    simp only [K, mem_filter, mem_powersetCard, and_assoc]
  obtain ⟨g0, g1⟩ := clique_growth G T K hK n hn hind k ((k + 1) * (m + 1))
    (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos m)) (by
    rw [Nat.mul_pow, ← Nat.mul_assoc]; exact hT)
  rw [Nat.mul_assoc] at g1
  have g2 := Nat.le_of_mul_le_mul_left g1 (Nat.succ_pos k)
  obtain ⟨F, hFA, ⟨E0, hE0⟩, hF⟩ := clique_family k m (K (k + 1)) (K k)
    (fun s hs => ((hK _ _).mp hs).2.1) (fun s hs x hx => by
      obtain ⟨h1, h2, h3⟩ := (hK _ _).mp hs
      exact (hK _ _).mpr ⟨(erase_subset _ _).trans h1, by rw [card_erase_of_mem hx, h2]; rfl,
        fun a ha b hb => h3 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩) (by nlinarith)
  have hE0c := ((hK _ _).mp (hFA hE0)).2.1
  obtain ⟨w0, -⟩ := card_pos.mp (show 0 < #E0 by omega)
  have key : ∀ N : ℕ, ∃ f : V → W, (∀ x y, r x < N → r y < N → f x = f y → x = y) ∧
      ∀ Q : Finset V, (∀ x ∈ Q, r x < N) → (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → L.Adj x y) →
        ∃ E ∈ F, Q.image f ⊆ E := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun _ => w0, fun x _ h => absurd h (by omega), fun Q hQ _ => ⟨E0, hE0, ?_⟩⟩
      intro y hy
      obtain ⟨x, hx, -⟩ := mem_image.mp hy
      exact absurd (hQ x hx) (by omega)
    | succ N ih =>
      obtain ⟨f, f1, f2⟩ := ih
      by_cases hv : ∃ v, r v = N
      swap
      · have hlt : ∀ x, r x < N + 1 → r x < N := fun x hx =>
          lt_of_le_of_ne (by omega) fun e => hv ⟨x, e⟩
        exact ⟨f, fun x y hx hy => f1 x y (hlt x hx) (hlt y hy),
          fun Q hQ => f2 Q fun x hx => hlt x (hQ x hx)⟩
      obtain ⟨v, hv⟩ := hv
      have hlt : ∀ x, r x < N + 1 → x ≠ v → r x < N := fun x hx hne =>
        lt_of_le_of_ne (by omega) fun e => hne (hr (e.trans hv.symm))
      let Bk : Finset V := univ.filter fun u => L.Adj u v ∧ r u < r v
      have hBc : #Bk ≤ k := by
        refine le_trans (le_of_eq ?_) (hw v).2
        rw [← Set.ncard_coe_finset]
        congr 1
        ext u; simp [Bk]
      obtain ⟨E, hE, hEB⟩ := f2 Bk (fun x hx => hv ▸ (mem_filter.mp hx).2.2) (by
        intro x hx y hy hxy
        exact (hw v).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy)
      have hEc := ((hK _ _).mp (hFA hE)).2.1
      obtain ⟨x, hxE, hxB⟩ := exists_mem_notMem_of_card_lt_card
        (show #(Bk.image f) < #E from (card_image_le.trans hBc).trans_lt (by omega))
      have hsub : Bk.image f ⊆ E.erase x := fun y hy =>
        mem_erase.mpr ⟨fun e => hxB (e ▸ hy), hEB hy⟩
      -- a member of `F` through `E.erase x` with a new vertex
      let used := (univ.erase v).image f
      have hused : #(used.image fun u => insert u (E.erase x)) < m := by
        refine (card_image_le.trans card_image_le).trans_lt ?_
        rw [card_erase_of_mem (mem_univ v), card_univ]
        have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      obtain ⟨t, ht, htn⟩ := exists_mem_notMem_of_card_lt_card (hused.trans_le (hF E hE x hxE))
      obtain ⟨htF, htE⟩ := mem_filter.mp ht
      have htc := ((hK _ _).mp (hFA htF)).2.1
      have hPc : #(E.erase x) = k := by rw [card_erase_of_mem hxE, hEc]; rfl
      obtain ⟨w, hwt, hwE⟩ := exists_mem_notMem_of_card_lt_card
        (show #(E.erase x) < #t by omega)
      have htw : insert w (E.erase x) = t := eq_of_subset_of_card_le (insert_subset hwt htE)
        (by rw [card_insert_of_notMem hwE, hPc, htc])
      have hwn : ∀ y, y ≠ v → f y ≠ w := fun y hy e => htn (mem_image.mpr
        ⟨w, mem_image.mpr ⟨y, mem_erase.mpr ⟨hy, mem_univ _⟩, e⟩, htw⟩)
      refine ⟨Function.update f v w, fun a b ha hb e => ?_, fun Q hQ hQL => ?_⟩
      · by_cases hav : a = v <;> by_cases hbv : b = v
        · rw [hav, hbv]
        · rw [hav, Function.update_self, Function.update_of_ne hbv] at e
          exact (hwn b hbv e.symm).elim
        · rw [hbv, Function.update_self, Function.update_of_ne hav] at e
          exact (hwn a hav e).elim
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv] at e
          exact f1 a b (hlt a ha hav) (hlt b hb hbv) e
      · by_cases hvQ : v ∈ Q
        · refine ⟨t, htF, fun y hy => ?_⟩
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
          by_cases hav : a = v
          · rw [hav, Function.update_self]; exact hwt
          · rw [Function.update_of_ne hav]
            refine htE (hsub (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)))
            · exact hQL a ha v hvQ hav
            · rw [hv]; exact hlt a (hQ a ha) hav
        · have hne : ∀ a ∈ Q, a ≠ v := fun a ha e => hvQ (e ▸ ha)
          obtain ⟨E', hE', hs⟩ := f2 Q (fun a ha => hlt a (hQ a ha) (hne a ha)) hQL
          refine ⟨E', hE', fun y hy => ?_⟩
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
          rw [Function.update_of_ne (hne a ha)]
          exact hs (mem_image_of_mem f ha)
  obtain ⟨f, f1, f2⟩ := key (univ.sup r + 1)
  have hN : ∀ x, r x < univ.sup r + 1 := fun x => Nat.lt_succ_of_le (le_sup (mem_univ x))
  refine ⟨f, fun x _ => ?_, fun x _ y _ e => f1 x y (hN x) (hN y) e, fun x _ y _ h => ?_⟩
  · obtain ⟨E, hE, hs⟩ := f2 {x} (fun y _ => hN y) (by
      intro a ha b hb hab
      rw [mem_singleton] at ha hb
      exact (hab (ha.trans hb.symm)).elim)
    exact ((hK _ _).mp (hFA hE)).1 (hs (mem_image_of_mem f (mem_singleton_self x)))
  · have hxy : L.Adj x y := hHL h
    obtain ⟨E, hE, hs⟩ := f2 {x, y} (fun y _ => hN y) (by
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hxy
      · exact hxy.symm
      · exact (hab rfl).elim)
    exact ((hK _ _).mp (hFA hE)).2.2 _ (hs (mem_image_of_mem f (by simp))) _
      (hs (mem_image_of_mem f (by simp))) fun e => L.ne_of_adj hxy (f1 x y (hN x) (hN y) e)

/-- Irreducible patterns for `k ≤ 4`: no cut vertex, treewidth more than `k` (no chordal supergraph
`L` with elimination order `r` and at most `k` earlier neighbours), and no set `S` of deleted vertices together
with an independent set `B` of vertices of degree at most `t` outside `S` leaves a graph that is
already covered with exponent `j ≤ k - #S - t`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj], H.Connected → (∀ c : V, (H.induce ({c}ᶜ : Set V)).Connected) →
    (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2 →
    (¬ ∃ (L : SimpleGraph V) (r : V → ℕ), Function.Injective r ∧ H ≤ L ∧ ∀ v : V,
      L.IsClique {u | L.Adj u v ∧ r u < r v} ∧ {u | L.Adj u v ∧ r u < r v}.ncard ≤ k) →
    (∀ (S B : Finset V) (t j : ℕ), (S ∪ B).Nonempty → (∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) →
      (∀ b ∈ B, #(Sᶜ.filter (H.Adj b)) ≤ t) → #S + t + j ≤ k →
      (j = 0 → ∃ x ∈ (S ∪ B)ᶜ, ∃ y ∈ (S ∪ B)ᶜ, H.Adj x y) ∧
      (1 ≤ j → ∃ R ⊆ (S ∪ B)ᶜ, (H.induce (R : Set V)).Connected ∧
        ((j + 1).choose 2 : ℤ) - 2 < ((H.induce (R : Set V)).edgeSet.ncard : ℤ) - (#R : ℤ))) →
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C * n ^ k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

/-- The same irreducible patterns for `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj], H.Connected → (∀ c : V, (H.induce ({c}ᶜ : Set V)).Connected) →
    (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2 →
    (¬ ∃ (L : SimpleGraph V) (r : V → ℕ), Function.Injective r ∧ H ≤ L ∧ ∀ v : V,
      L.IsClique {u | L.Adj u v ∧ r u < r v} ∧ {u | L.Adj u v ∧ r u < r v}.ncard ≤ k) →
    (∀ (S B : Finset V) (t j : ℕ), (S ∪ B).Nonempty → (∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) →
      (∀ b ∈ B, #(Sᶜ.filter (H.Adj b)) ≤ t) → #S + t + j ≤ k →
      (j = 0 → ∃ x ∈ (S ∪ B)ᶜ, ∃ y ∈ (S ∪ B)ᶜ, H.Adj x y) ∧
      (1 ≤ j → ∃ R ⊆ (S ∪ B)ᶜ, (H.induce (R : Set V)).Connected ∧
        ((j + 1).choose 2 : ℤ) - 2 < ((H.induce (R : Set V)).edgeSet.ncard : ℤ) - (#R : ℤ))) →
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C * n ^ k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

/-- From hosts given as finite types to hosts given as finite sets. -/
theorem good_of_types {H : SimpleGraph V} {k : ℕ}
    (h : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C * n ^ k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s) : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (univ : Finset V), f x ∈ T) ∧ (∀ x ∈ (univ : Finset V), ∀ y ∈ (univ : Finset V), f x = f y → x = y) ∧
      ∀ x ∈ (univ : Finset V), ∀ y ∈ (univ : Finset V), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn W G T hT => ?_⟩
  rcases hC n hn (T : Set W) (G.induce (T : Set W)) (by simpa using hT) with
    ⟨f, hf, ha⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨fun x => (f x).1, fun x _ => (f x).2, fun x _ y _ e => hf (Subtype.ext e),
      fun x _ y _ e => ha x y e⟩
  · refine Or.inr ⟨s.map (Function.Embedding.subtype _), ?_, ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.mp hx
      exact y.2
    · refine IsNClique.mono ?_ hs.map
      intro x y hxy
      obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ x y).mp hxy
      simpa [SimpleGraph.compl_adj] using hab

theorem all (h1 : H1) (h2 : H2) (M : ℕ) : ∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj], Fintype.card V = M → H.Connected →
    (∑ x ∈ (univ : Finset V), #(((univ : Finset V)).filter (SimpleGraph.Adj H x))) + 4 ≤ 2 * M + k * (k + 1) → (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ k ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ (univ : Finset V), f x ∈ T) ∧ (∀ x ∈ (univ : Finset V), ∀ y ∈ (univ : Finset V), f x = f y → x = y) ∧
      ∀ x ∈ (univ : Finset V), ∀ y ∈ (univ : Finset V), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
  intro k hk V _ _ H _ hM hconn hvol
  classical
  -- the induction hypothesis for proper subsets
  have sub : ∀ j, 1 ≤ j → ∀ R : Finset V, #R < M → R.Nonempty → (∀ X₀ : Finset V, X₀ ⊆ R → X₀.Nonempty → X₀ ≠ R → ∃ x ∈ X₀, ∃ y ∈ R, y ∉ X₀ ∧ SimpleGraph.Adj H x y) →
      (∑ x ∈ R, #((R).filter (SimpleGraph.Adj H x))) + 4 ≤ 2 * #R + j * (j + 1) → (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ j ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ R, f x ∈ T) ∧ (∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y) ∧
      ∀ x ∈ R, ∀ y ∈ R, SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
    intro j hj R hR hRn hc hv
    apply good_transfer R hRn
    have hcard : Fintype.card (R : Set V) = #R := by simp
    refine ih #R hR j hj (R : Set V) (H.induce (R : Set V)) hcard
      ((conn_iff H R).mpr ⟨hRn, hc⟩) ?_
    have e := vol_eq (H.induce (R : Set V)) univ
    have e' : ((H.induce (R : Set V)).induce ((univ : Finset (R : Set V)) : Set (R : Set V))).edgeSet.ncard
        = (H.induce (R : Set V)).edgeSet.ncard := by
      have h := (H.induce (R : Set V)).sum_degrees_eq_twice_card_edges
      have h' : (∑ x ∈ (univ : Finset (R : Set V)), #(((univ : Finset (R : Set V))).filter (SimpleGraph.Adj (H.induce (R : Set V)) x))) =
          ∑ v, (H.induce (R : Set V)).degree v := by
        refine sum_congr rfl fun x _ => ?_
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      have h'' : (H.induce (R : Set V)).edgeSet.ncard = #(H.induce (R : Set V)).edgeFinset := by
        rw [Set.ncard_eq_toFinset_card']; rfl
      omega
    have e2 := vol_eq H R
    omega
  obtain ⟨v0⟩ := hconn.nonempty
  have hMpos : 0 < M := hM ▸ Fintype.card_pos_iff.mpr ⟨v0⟩
  have hunivconn : (∀ X₀ : Finset V, X₀ ⊆ (univ : Finset V) → X₀.Nonempty → X₀ ≠ (univ : Finset V) → ∃ x ∈ X₀, ∃ y ∈ (univ : Finset V), y ∉ X₀ ∧ SimpleGraph.Adj H x y) := by
    refine ((conn_iff H univ).mp ?_).2
    rw [coe_univ]
    exact (SimpleGraph.induceUnivIso H).connected_iff.mpr hconn
  by_cases hM1 : M = 1
  · refine good_mono (good_indep H univ ?_) (Nat.zero_le k)
    intro x _ y _ ha
    obtain ⟨z, hz⟩ := Fintype.card_eq_one_iff.mp (hM.trans hM1)
    exact H.ne_of_adj ha ((hz x).trans (hz y).symm)
  have herase : ∀ c : V, #(univ.erase c) = M - 1 := fun c => by
    rw [card_erase_of_mem (mem_univ c), card_univ, hM]
  have herasen : ∀ c : V, (univ.erase c).Nonempty := fun c => card_pos.mp (by rw [herase c]; omega)
  have hset : ∀ c : V, ({c}ᶜ : Set V) = ((univ.erase c : Finset V) : Set V) := fun c => by
    ext x; simp
  by_cases hcut : ∀ c : V, (H.induce ({c}ᶜ : Set V)).Connected
  swap
  · -- a cut vertex
    push Not at hcut
    obtain ⟨c, hc⟩ := hcut
    rw [hset c, conn_iff] at hc
    push Not at hc
    obtain ⟨X, hX, hXn, hne, hno⟩ := hc (herasen c)
    set Y := univ.erase c \ X with hY
    have hno' : ∀ x ∈ X, ∀ y ∈ Y, ¬ H.Adj x y := fun x hx y hy =>
      hno x hx y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
    have hYn : Y.Nonempty := sdiff_nonempty.mpr fun h' => hne (hX.antisymm h')
    have hcX : c ∉ X := fun h => by simpa using hX h
    have hcY : c ∉ Y := fun h => by simpa using (mem_sdiff.mp h).1
    have hd : Disjoint X Y := disjoint_sdiff
    have hXY : X ∪ Y = univ.erase c := union_sdiff_of_subset hX
    have hA : (univ : Finset V) = insert c (X ∪ Y) := by rw [hXY, insert_erase (mem_univ c)]
    have hcX' : (∀ X₀ : Finset V, X₀ ⊆ (insert c X) → X₀.Nonempty → X₀ ≠ (insert c X) → ∃ x ∈ X₀, ∃ y ∈ (insert c X), y ∉ X₀ ∧ SimpleGraph.Adj H x y) := conn_side H univ X Y c hA hcX hd hno' hunivconn
    have hcY' : (∀ X₀ : Finset V, X₀ ⊆ (insert c Y) → X₀.Nonempty → X₀ ≠ (insert c Y) → ∃ x ∈ X₀, ∃ y ∈ (insert c Y), y ∉ X₀ ∧ SimpleGraph.Adj H x y) := conn_side H univ Y X c (by rw [union_comm]; exact hA) hcY
      hd.symm (fun x hx y hy h => hno' y hy x hx h.symm) hunivconn
    have hcards : #X + #Y = M - 1 := by rw [← card_union_of_disjoint hd, hXY, herase c]
    have hx0 := card_pos.mpr hXn
    have hy0 := card_pos.mpr hYn
    have cX := card_insert_of_notMem hcX
    have cY := card_insert_of_notMem hcY
    have vX := vol_insert H X c hcX
    have vY := vol_insert H Y c hcY
    have vA := vol_insert H (X ∪ Y) c (by simp [hcX, hcY])
    rw [← hA, vol_union H X Y hd hno', filter_union,
      card_union_of_disjoint (disjoint_filter_filter hd)] at vA
    have lX := vol_lower H (insert c X) (insert_nonempty _ _) hcX'
    have lY := vol_lower H (insert c Y) (insert_nonempty _ _) hcY'
    have gX := sub k hk (insert c X) (by omega) (insert_nonempty _ _) hcX' (by omega)
    have gY := sub k hk (insert c Y) (by omega) (insert_nonempty _ _) hcY' (by omega)
    have g := good_glue (c := c) (mem_insert_self _ _) (mem_insert_self _ _) (by
      intro x hx hx'
      by_contra hxc
      exact disjoint_left.mp hd ((mem_insert.mp hx).resolve_left hxc)
        ((mem_insert.mp hx').resolve_left hxc)) (by
      intro x hx y hy hxc hyc
      exact hno' x ((mem_insert.mp hx).resolve_left hxc) y ((mem_insert.mp hy).resolve_left hyc))
      gX gY
    have hu : insert c X ∪ insert c Y = (univ : Finset V) := by
      rw [hA]; ext z; simp only [mem_union, mem_insert]; tauto
    rw [hu] at g
    exact g
  have hce : ∀ c : V, (∀ X₀ : Finset V, X₀ ⊆ (univ.erase c) → X₀.Nonempty → X₀ ≠ (univ.erase c) → ∃ x ∈ X₀, ∃ y ∈ (univ.erase c), y ∉ X₀ ∧ SimpleGraph.Adj H x y) := fun c =>
    ((conn_iff H _).mp (hset c ▸ hcut c)).2
  by_cases hk1 : k = 1
  · -- trees without a cut vertex have two vertices
    subst hk1
    have hdeg : ∀ u : V, #((univ.erase u).filter (H.Adj u)) ≤ 1 := by
      intro u
      have h3 := vol_lower H _ (herasen u) (hce u)
      have h4 := vol_insert H (univ.erase u) u (by simp)
      rw [insert_erase (mem_univ u)] at h4
      rw [herase u] at h3
      omega
    obtain ⟨u, hu, p, -, hpu, hup⟩ := hunivconn {v0} (subset_univ _) (by simp) (by
      intro e
      have := congrArg card e
      rw [card_singleton, card_univ, hM] at this
      omega)
    have huniq : ∀ a b z : V, H.Adj a b → H.Adj a z → z = b := by
      intro a b z hb hz
      refine card_le_one.mp (hdeg a) z ?_ b ?_
      · exact mem_filter.mpr ⟨mem_erase.mpr ⟨(H.ne_of_adj hz).symm, mem_univ _⟩, hz⟩
      · exact mem_filter.mpr ⟨mem_erase.mpr ⟨(H.ne_of_adj hb).symm, mem_univ _⟩, hb⟩
    have hall : ({u, p} : Finset V) = univ := by
      by_contra hne
      obtain ⟨a, ha, z, -, hz, haz⟩ := hunivconn {u, p} (subset_univ _) (by simp) hne
      simp only [mem_insert, mem_singleton] at ha hz
      rcases ha with rfl | rfl
      · exact hz (Or.inr (huniq _ _ _ hup haz))
      · exact hz (Or.inl (huniq _ _ _ hup.symm haz))
    refine good_vertex u (good_indep H (univ.erase u) ?_)
    have hs : ∀ x ∈ (univ : Finset V).erase u, x = p := by
      intro x hx
      have hxu := (mem_erase.mp hx).1
      have : x ∈ ({u, p} : Finset V) := by rw [hall]; exact mem_univ _
      simp only [mem_insert, mem_singleton] at this
      exact this.resolve_left hxu
    intro x hx y hy ha
    exact H.ne_of_adj ha ((hs x hx).trans (hs y hy).symm)
  -- the irreducible patterns are the two hypotheses
  have hvol' : (∑ x ∈ (univ : Finset V), #(((univ : Finset V)).filter (SimpleGraph.Adj H x))) = 2 * H.edgeSet.ncard := by
    have h : (∑ x ∈ (univ : Finset V), #(((univ : Finset V)).filter (SimpleGraph.Adj H x))) = ∑ v, H.degree v := by
      refine sum_congr rfl fun x _ => ?_
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rw [h, sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
    rfl
  have hex : (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2 := by
    have := two_choose k
    rw [hM]
    omega
  by_cases htw : ∃ (L : SimpleGraph V) (r : V → ℕ), Function.Injective r ∧ H ≤ L ∧ ∀ v : V,
      L.IsClique {u | L.Adj u v ∧ r u < r v} ∧ {u | L.Adj u v ∧ r u < r v}.ncard ≤ k
  · obtain ⟨L, r, hr, hHL, hw⟩ := htw
    exact good_width L r hr hHL hw
  by_cases hirr : ∀ (S B : Finset V) (t j : ℕ), (S ∪ B).Nonempty →
      (∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) →
      (∀ b ∈ B, #(Sᶜ.filter (H.Adj b)) ≤ t) → #S + t + j ≤ k →
      (j = 0 → ∃ x ∈ (S ∪ B)ᶜ, ∃ y ∈ (S ∪ B)ᶜ, H.Adj x y) ∧
      (1 ≤ j → ∃ R ⊆ (S ∪ B)ᶜ, (H.induce (R : Set V)).Connected ∧
        ((j + 1).choose 2 : ℤ) - 2 < ((H.induce (R : Set V)).edgeSet.ncard : ℤ) - (#R : ℤ))
  · by_cases hk4 : k ≤ 4
    · exact good_of_types (h1 k (by omega) hk4 V H hconn hcut hex htw hirr)
    · exact good_of_types (h2 k (by omega) V H hconn hcut hex htw hirr)
  push Not at hirr
  obtain ⟨S, B, t, j, hSB, hB, hdeg, hsum, hrest⟩ := hirr
  have hQM : #(S ∪ B)ᶜ < M := by
    rw [card_compl, hM]
    have := card_pos.mpr hSB
    omega
  have hQ : (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (W : Type) (G : SimpleGraph W) (T : Finset W), C * n ^ j ≤ #T →
    (∃ f : _ → W, ((∀ x ∈ ((S ∪ B)ᶜ), f x ∈ T) ∧ (∀ x ∈ ((S ∪ B)ᶜ), ∀ y ∈ ((S ∪ B)ᶜ), f x = f y → x = y) ∧
      ∀ x ∈ ((S ∪ B)ᶜ), ∀ y ∈ ((S ∪ B)ᶜ), SimpleGraph.Adj H x y → SimpleGraph.Adj G (f x) (f y))) ∨ ∃ s ⊆ T, Gᶜ.IsNClique n s) := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      refine good_indep H _ fun x hx y hy ha => ?_
      exact absurd (hrest (fun _ => ⟨x, hx, y, hy, ha⟩)).1 (by omega)
    · obtain ⟨-, hR⟩ := hrest (fun h => absurd h (by omega))
      refine good_of_conn _ _ le_rfl fun R hRQ hRc => ?_
      obtain ⟨hRn, hRc'⟩ := (conn_iff H R).mp hRc
      refine sub j h0 R ((card_le_card hRQ).trans_lt hQM) hRn hRc' ?_
      have e1 := hR R hRQ hRc
      have e2 := two_choose j
      have e3 := vol_eq H R
      omega
  have hd : Disjoint (S ∪ B)ᶜ (B \ S) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    exact (mem_compl.mp hx) (mem_union_right _ (mem_sdiff.mp hx').1)
  have hQB := good_codegree (t := t) hd
    (fun x hx y hy => hB x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1) (fun b hb => by
      refine (card_le_card (filter_subset_filter _ ?_)).trans (hdeg b (mem_sdiff.mp hb).1)
      exact compl_subset_compl.mpr subset_union_left) hQ
  have hu : (S ∪ B)ᶜ ∪ (B \ S) = univ \ S := by
    ext x; simp only [mem_union, mem_compl, mem_sdiff, mem_univ, true_and]; tauto
  rw [hu] at hQB
  exact good_mono (good_delete S univ hQB) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2202_10388.main := by
  intro h1 h2 k hk m H hconn hex
  classical
  have hvol' : (∑ x ∈ (univ : Finset (Fin m)), #(((univ : Finset (Fin m))).filter (SimpleGraph.Adj H x))) = 2 * H.edgeSet.ncard := by
    have h : (∑ x ∈ (univ : Finset (Fin m)), #(((univ : Finset (Fin m))).filter (SimpleGraph.Adj H x))) = ∑ v, H.degree v := by
      refine sum_congr rfl fun x _ => ?_
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rw [h, sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
    rfl
  have h2c := two_choose k
  obtain ⟨C, hC⟩ := all h1 h2 m k hk (Fin m) H (Fintype.card_fin m) hconn (by omega)
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hr : OMA.S_arxiv_2202_10388.ramsey H n ≤ C * n ^ k := by
    apply Nat.sInf_le
    intro G
    rcases hC n hn (Fin (C * n ^ k)) G univ (by simp) with ⟨f, -, hf, ha⟩ | ⟨s, -, hs⟩
    · exact Or.inl ⟨f, fun a b e => hf a (mem_univ _) b (mem_univ _) e,
        fun a b h => ha a (mem_univ _) b (mem_univ _) h⟩
    · exact Or.inr ⟨s, hs⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hr

end OMA.R_arxiv_2202_10388_R3

import OMAReductions.R_wpc_list_edge_colouring_conjecture_R3

-- Credit: @jangsa
-- Builds on the palette minimisation of @KOTATOYADA.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean (via LTS Wiki)
/-!
# Deleting a matching and rotating a palette

This file reduces the remaining branch of R3. The theorem
`resolves_root` also checks the composition back to the original target.
The two open cases are one extra colour and at least two extra colours.

We minimise the number of edges over all list sizes admitting an ordinary
colouring, then minimise the sum of the entries of the lists.

* `exchange_cut` gives a directed obstruction to undoing any cheaper local
  permutation. For a transposition the path alternates between two colours.
  `component_boundary` strengthens the support condition in R3.
* `two_losses` tests deletion of a precoloured set. Deleting an ordinary
  colour class lets its members take different colours, provided each
  remaining list loses at most one entry.
* Regard the disjoint edges of one such class as vertices. An outside edge
  joining two of them is a link, with parallel links counted separately.
  `dense_matching` proves the strict excess of links in a minimal obstruction.
  `indispensable_links` finds a witness for the necessity of each chosen link.
* `ordered_matchings` gives an unconditional sufficient condition for all k.
  `at_most_eight` proves the original conclusion up to eight edges.
* `reduce_on` assembles these arguments and the Hall peeling lemma of R3.

In H1 and H2 a clash means that a link loses two different colours from
its own list. Only the selected links G are tested. In the rotation test,
each arc goes from an edge u to a neighbour v currently using the proposed
new colour of u. Every internal edge of the path admits both choices.
-/

namespace OMA.R_wpc_list_edge_colouring_conjecture_R3_H2_R1
open Finset OMA.S_wpc_list_edge_colouring_conjecture

variable {V E : Type} {ends : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ} {k : ℕ}

-- Credit: @sknowledge1 (following @IvanWest33)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R2.lean (via LTS Wiki)
lemma adj_symm {V E : Type} {ends : E → Sym2 V} {e f : E} (h : Adj ends e f) :
    Adj ends f e :=
  ⟨h.1.symm, let ⟨v, hv1, hv2⟩ := h.2; ⟨v, hv2, hv1⟩⟩

lemma exists_optimal_coloring {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  have hne : {k : ℕ | ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < k}.Nonempty := by
    refine ⟨Fintype.card E, fun e => (Fintype.equivFin E e).1, ?_, fun e => (Fintype.equivFin E e).2⟩
    intro e f hef hEq
    exact hef.1 ((Fintype.equivFin E).injective (Fin.ext hEq))
  exact Nat.sInf_mem hne

/-- For each edge we have a current colour and its image by the same
permutation. An arc records a collision if only its tail is changed.
Between a forced change and a forbidden change we can take all intermediate
edges flexible, i.e. both their options are on their lists. -/
lemma rotation_barrier (p : Equiv.Perm ℕ) (c : E → ℕ)
    (proper : ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y)
    (cover : ∀ x ∈ S, c x ∈ L x ∨ p (c x) ∈ L x)
    (bad : ¬ ∃ d : E → ℕ, (∀ x ∈ S, d x ∈ L x) ∧
      ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → d x ≠ d y) :
    ∃ x ∈ S, c x ∉ L x ∧ ∃ y ∈ S, p (c y) ∉ L y ∧
      Relation.TransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj ends u v ∧ p (c u) = c v ∧
        (v = y ∨ (c v ∈ L v ∧ p (c v) ∈ L v))) x y := by
  classical
  let step := fun u v => u ∈ S ∧ v ∈ S ∧ Adj ends u v ∧ p (c u) = c v ∧
    (c v ∈ L v ∧ p (c v) ∈ L v)
  let change := fun u => ∃ x ∈ S, c x ∉ L x ∧ Relation.ReflTransGen step x u
  have start (x : E) (hx : x ∈ S) (miss : c x ∉ L x) : change x :=
    ⟨x, hx, miss, .refl⟩
  have allowed (u : E) (hu : u ∈ S) (h : change u) : p (c u) ∈ L u := by
    obtain ⟨x, _, miss, path⟩ := h
    cases path with
    | refl => exact (cover _ hu).resolve_left miss
    | tail _ last => exact last.2.2.2.2.2
  by_contra none
  have closed (u : E) (hu : u ∈ S) (h : change u) (v : E) (hv : v ∈ S)
      (adj : Adj ends u v) (hit : p (c u) = c v) : change v := by
    by_cases cv : c v ∈ L v
    · obtain ⟨x, hx, miss, path⟩ := h
      by_cases pv : p (c v) ∈ L v
      · exact ⟨x, hx, miss, path.tail ⟨hu, hv, adj, hit, cv, pv⟩⟩
      exfalso
      apply none
      refine ⟨x, hx, miss, v, hv, pv, Relation.TransGen.tail' ?_
        ⟨hu, hv, adj, hit, Or.inl rfl⟩⟩
      refine Relation.ReflTransGen.mono (r := step) ?_ x u path
      intro a b hab
      exact ⟨hab.1, hab.2.1, hab.2.2.1, hab.2.2.2.1, Or.inr hab.2.2.2.2⟩
    exact start v hv cv
  apply bad
  refine ⟨fun u => if change u then p (c u) else c u, ?_, ?_⟩
  · intro u hu
    dsimp only
    split
    · exact allowed u hu ‹_›
    · exact of_not_not (fun h => ‹¬ change u› (start u hu h))
  intro u hu v hv adj
  dsimp only
  split <;> split
  · exact fun eq => proper u hu v hv adj (p.injective eq)
  · exact fun eq => ‹¬ change v› (closed u hu ‹_› v hv adj eq)
  · exact fun eq => ‹¬ change u› (closed v hv ‹_› u hu (adj_symm adj) eq.symm)
  · exact proper u hu v hv adj

/-- A local discount forces a directed path across its cut. A transposition
gives an alternating two-colour chain. The colouring off the chain is also
part of the certificate. -/
lemma exchange_cut [DecidableEq E]
    (size : ∀ e ∈ S, (L e).card = k)
    (bad : ¬ ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y)
    (lower : ∀ M : E → Finset ℕ, (∀ e ∈ S, (M e).card = k) →
      (∑ e ∈ S, ∑ i ∈ M e, i) < (∑ e ∈ S, ∑ i ∈ L e, i) →
      ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ M e) ∧
        ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y)
    (p : Equiv.Perm ℕ) (U : Finset E) (sub : U ⊆ S)
    (discount : (∑ e ∈ U, ∑ i ∈ L e, p.symm i) < ∑ e ∈ U, ∑ i ∈ L e, i) :
    ∃ c : E → ℕ, (∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y) ∧
      (∀ e ∈ S, (if e ∈ U then p (c e) else c e) ∈ L e) ∧
      ∃ x ∈ U, c x ∉ L x ∧ ∃ y ∈ S \ U, p (c y) ∉ L y ∧
        Relation.TransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj ends u v ∧ p (c u) = c v ∧
          (v = y ∨ (c v ∈ L v ∧ p (c v) ∈ L v))) x y := by
  let M (e : E) := if e ∈ U then (L e).image p.symm else L e
  have same (e : E) (he : e ∈ S) : (M e).card = k := by
    by_cases h : e ∈ U
    · simp only [M, if_pos h, card_image_of_injective _ p.symm.injective, size e he]
    · simpa [M, h] using size e he
  have cheaper : (∑ e ∈ S, ∑ i ∈ M e, i) < ∑ e ∈ S, ∑ i ∈ L e, i := by
    rw [← sum_sdiff sub, ← sum_sdiff (f := fun e => ∑ i ∈ L e, i) sub]
    refine add_lt_add_of_le_of_lt (sum_le_sum ?_) ?_
    · intro e he
      simp [M, (mem_sdiff.mp he).2]
    · have inside (e : E) (he : e ∈ U) : (∑ i ∈ M e, i) = ∑ i ∈ L e, p.symm i := by
        simp only [M, if_pos he, sum_image p.symm.injective.injOn]
      rw [sum_congr rfl inside]
      exact discount
  obtain ⟨c, hc, hp⟩ := lower M same cheaper
  have ok (e : E) (he : e ∈ S) : (if e ∈ U then p (c e) else c e) ∈ L e := by
    by_cases h : e ∈ U
    · rw [if_pos h]
      obtain ⟨i, hi, eq⟩ := mem_image.mp (show c e ∈ (L e).image p.symm by simpa [M, h] using hc e he)
      rw [← eq, p.apply_symm_apply]
      exact hi
    · simpa [M, h] using hc e he
  have cover (e : E) (he : e ∈ S) : c e ∈ L e ∨ p (c e) ∈ L e := by
    have h := ok e he
    split at h
    · exact .inr h
    · exact .inl h
  obtain ⟨x, hx, mx, y, hy, my, path⟩ := rotation_barrier p c hp cover bad
  refine ⟨c, hp, ok, x, ?_, mx, y, mem_sdiff.mpr ⟨hy, ?_⟩, my, path⟩
  · by_contra h
    exact mx (by simpa [h] using ok x hx)
  · intro h
    exact my (by simpa [h] using ok y hy)

/-- More occurrences of b than a anywhere in U make swapping a and b
a strict improvement. Lists containing both cause no net change. -/
lemma swap_discount (U : Finset E) (L : E → Finset ℕ) (a b : ℕ) (lt : a < b)
    (imb : (U.filter fun e => a ∈ L e).card < (U.filter fun e => b ∈ L e).card) :
    (∑ e ∈ U, ∑ i ∈ L e, (Equiv.swap a b).symm i) < ∑ e ∈ U, ∑ i ∈ L e, i := by
  let A := (U.filter fun e => a ∈ L e).card
  let B := (U.filter fun e => b ∈ L e).card
  have point (i : ℕ) :
      (Equiv.swap a b).symm i + (if i = a then a else 0) + (if i = b then b else 0) =
      i + (if i = a then b else 0) + (if i = b then a else 0) := by
    rw [Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs <;> omega
  have row (e : E) :
      (∑ i ∈ L e, (Equiv.swap a b).symm i) + (if a ∈ L e then a else 0) +
        (if b ∈ L e then b else 0) =
      (∑ i ∈ L e, i) + (if a ∈ L e then b else 0) + (if b ∈ L e then a else 0) := by
    simpa only [sum_add_distrib, sum_ite_eq'] using
      sum_congr (s₁ := L e) rfl (fun i _ => point i)
  have total :
      (∑ e ∈ U, ∑ i ∈ L e, (Equiv.swap a b).symm i) + A * a + B * b =
      (∑ e ∈ U, ∑ i ∈ L e, i) + A * b + B * a := by
    have h := sum_congr (s₁ := U) rfl (fun e _ => row e)
    simp only [sum_add_distrib] at h
    simpa only [A, B, ← sum_filter, sum_const, smul_eq_mul] using h
  change A < B at imb
  have cross : A * b + B * a < A * a + B * b := by
    have h := Nat.mul_lt_mul_of_pos_right imb (Nat.sub_pos_of_lt lt)
    have ha : A * b = A * a + A * (b - a) := by
      rw [← Nat.left_distrib, Nat.add_sub_of_le lt.le]
    have hb : B * b = B * a + B * (b - a) := by
      rw [← Nat.left_distrib, Nat.add_sub_of_le lt.le]
    omega
  omega

/-- The absence of cheaper global swaps makes colour frequency nonincreasing.
In particular the palette has no gaps. -/
lemma normalize_palette
    (freq : ∀ a b : ℕ, a < b →
      (S.filter fun e => b ∈ L e).card ≤ (S.filter fun e => a ∈ L e).card) :
    S.biUnion L = range (S.biUnion L).card := by
  have initial (b : ℕ) (hb : b ∈ S.biUnion L) : range (b+1) ⊆ S.biUnion L := by
    intro a ha
    have ab : a ≤ b := Nat.le_of_lt_succ (mem_range.mp ha)
    rcases ab.eq_or_lt with eq | lt
    · exact eq.symm ▸ hb
    obtain ⟨e, he, be⟩ := mem_biUnion.mp hb
    have ne : (S.filter (fun x => b ∈ L x)).Nonempty := ⟨e, mem_filter.mpr ⟨he, be⟩⟩
    obtain ⟨f, hf⟩ := card_pos.mp ((card_pos.mpr ne).trans_le (freq a b lt))
    exact mem_biUnion.mpr ⟨f, (mem_filter.mp hf).1, (mem_filter.mp hf).2⟩
  apply eq_of_subset_of_card_le _ (card_range _).le
  intro b hb
  apply mem_range.mpr
  simpa using card_le_card (initial b hb)

/-- A stronger version of component saturation. If a closed region of the
b-support has a b-only edge (relative to a), then it has an adjacent pair
of a b-only and a common edge, and there is an a-only edge outside the
region that can take the same colour as the first edge in the changed
colouring. -/
lemma component_boundary [DecidableEq E] (a b : ℕ)
    (U : Finset E) (sub : U ⊆ S) (has : ∀ e ∈ U, b ∈ L e)
    (closed : ∀ e ∈ U, ∀ f ∈ S, Adj ends e f → b ∈ L f → f ∈ U)
    (cert : ∃ c : E → ℕ, (∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y) ∧
      (∀ e ∈ S, (if e ∈ U then Equiv.swap a b (c e) else c e) ∈ L e) ∧
      ∃ x ∈ U, c x ∉ L x ∧ ∃ y ∈ S \ U, Equiv.swap a b (c y) ∉ L y ∧
        Relation.TransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj ends u v ∧ Equiv.swap a b (c u) = c v ∧
          (v = y ∨ (c v ∈ L v ∧ Equiv.swap a b (c v) ∈ L v))) x y) :
    ∃ x ∈ U, a ∉ L x ∧ ∃ z ∈ U, a ∈ L z ∧ Adj ends x z ∧
      ∃ y ∈ S \ U, a ∈ L y ∧ b ∉ L y ∧ ¬ Adj ends x y := by
  obtain ⟨c, prop, ok, x, hx, mx, y, hy, my, chain⟩ := cert
  have inU (u : E) (hu : u ∈ U) : Equiv.swap a b (c u) ∈ L u := by
    simpa only [if_pos hu] using ok u (sub hu)
  have out (v : E) (hv : v ∈ S) (no : v ∉ U) : c v ∈ L v := by
    simpa only [if_neg no] using ok v hv
  have cx : c x = a := by
    by_contra na
    have nb : c x ≠ b := fun eq => mx (eq.symm ▸ has x hx)
    exact mx (by simpa only [Equiv.swap_apply_of_ne_of_ne na nb] using inU x hx)
  obtain ⟨z, hz, _⟩ := Relation.TransGen.head'_iff.mp chain
  obtain ⟨_, zs, xz, hit, _⟩ := hz
  have cz : c z = b := by simpa only [cx, Equiv.swap_apply_left] using hit.symm
  have zu : z ∈ U := by
    by_contra no
    exact no (closed x hx z zs xz (cz ▸ out z zs no))
  have az : a ∈ L z := by simpa only [cz, Equiv.swap_apply_right] using inU z zu
  have ys := (mem_sdiff.mp hy).1
  have yo := (mem_sdiff.mp hy).2
  have cy : c y = a := by
    by_contra na
    have nb : c y ≠ b := by
      intro eq
      have path_in : ∀ u : E, Relation.ReflTransGen
          (fun u v => u ∈ S ∧ v ∈ S ∧ Adj ends u v ∧ Equiv.swap a b (c u) = c v ∧
            (v = y ∨ (c v ∈ L v ∧ Equiv.swap a b (c v) ∈ L v))) x u →
          u ∈ U ∧ (c u = a ∨ c u = b) := by
        intro u path
        induction path with
        | refl => exact ⟨hx, Or.inl cx⟩
        | @tail u v _ last ih =>
          obtain ⟨_, vs, uv, step, tail⟩ := last
          have cv : c v = a ∨ c v = b := by
            rcases ih.2 with h | h
            · exact .inr (by simpa only [h, Equiv.swap_apply_left] using step.symm)
            · exact .inl (by simpa only [h, Equiv.swap_apply_right] using step.symm)
          refine ⟨closed u ih.1 v vs uv ?_, cv⟩
          rcases tail with rfl | both
          · exact eq ▸ out _ ys yo
          rcases cv with h | h
          · simpa only [h, Equiv.swap_apply_left] using both.2
          · exact h ▸ both.1
      exact yo (path_in y chain.to_reflTransGen).1
    exact my (by simpa only [Equiv.swap_apply_of_ne_of_ne na nb] using out y ys yo)
  refine ⟨x, hx, fun h => mx (cx.symm ▸ h), z, zu, az, xz, y, hy, cy ▸ out y ys yo, ?_, ?_⟩
  · simpa only [cy, Equiv.swap_apply_left] using my
  · exact fun adj => prop x (sub hx) y ys adj (cx.trans cy.symm)

/-- Combine a precolouring with a colouring of the remaining edges. -/
lemma glue [DecidableEq E] (T : Finset E) (d c : E → ℕ)
    (hd : ∀ e ∈ T, d e ∈ L e)
    (pd : ∀ e ∈ T, ∀ f ∈ T, Adj ends e f → d e ≠ d f)
    (hc : ∀ e ∈ S \ T, c e ∈ L e)
    (pc : ∀ e ∈ S \ T, ∀ f ∈ S \ T, Adj ends e f → c e ≠ c f)
    (sep : ∀ e ∈ T, ∀ f ∈ S \ T, Adj ends e f → d e ≠ c f) :
    ∃ a : E → ℕ, (∀ e ∈ S, a e ∈ L e) ∧
      ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → a e ≠ a f := by
  refine ⟨fun e => if e ∈ T then d e else c e, ?_, ?_⟩
  · intro e he
    dsimp only
    split
    · exact hd e ‹_›
    · exact hc e (mem_sdiff.mpr ⟨he, ‹_›⟩)
  intro e he f hf adj
  dsimp only
  split <;> split
  · exact pd e ‹_› f ‹_› adj
  · exact sep e ‹_› f (mem_sdiff.mpr ⟨hf, ‹_›⟩) adj
  · exact (sep f ‹_› e (mem_sdiff.mpr ⟨he, ‹_›⟩) (adj_symm adj)).symm
  · exact pc e (mem_sdiff.mpr ⟨he, ‹_›⟩) f (mem_sdiff.mpr ⟨hf, ‹_›⟩) adj

/-- If the remaining graph is list-colourable with one fewer colour then *every* proper list
precolouring of T must cost some remaining edge at least two different
entries. No requirement that T be monochromatic or even a matching. -/
lemma two_losses [DecidableEq E]
    (size : ∀ e ∈ S, (L e).card = k)
    (bad : ¬ ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y)
    (T : Finset E)
    (residual : ∀ M : E → Finset ℕ, (∀ e ∈ S \ T, k - 1 ≤ (M e).card) →
      ∃ c : E → ℕ, (∀ e ∈ S \ T, c e ∈ M e) ∧
        ∀ x ∈ S \ T, ∀ y ∈ S \ T, Adj ends x y → c x ≠ c y)
    (d : E → ℕ) (hd : ∀ e ∈ T, d e ∈ L e)
    (pd : ∀ e ∈ T, ∀ f ∈ T, Adj ends e f → d e ≠ d f) :
    ∃ f ∈ S \ T, ∃ x ∈ T, ∃ y ∈ T, Adj ends x f ∧ Adj ends y f ∧
      d x ∈ L f ∧ d y ∈ L f ∧ d x ≠ d y := by
  classical
  by_contra no
  have one (f : E) : ∃ a : ℕ, f ∈ S \ T →
      ∀ x ∈ T, Adj ends x f → d x ∈ L f → d x = a := by
    by_cases h : ∃ y ∈ T, Adj ends y f ∧ d y ∈ L f
    · obtain ⟨y, hy, ay, cy⟩ := h
      refine ⟨d y, fun hf x hx ax cx => ?_⟩
      by_contra diff
      exact no ⟨f, hf, x, hx, y, hy, ax, ay, cx, cy, diff⟩
    · exact ⟨0, fun _ x hx ax cx => (h ⟨x, hx, ax, cx⟩).elim⟩
  choose a ha using one
  have enough (f : E) (hf : f ∈ S \ T) : k - 1 ≤ ((L f).erase (a f)).card := by
    apply le_trans _ pred_card_le_card_erase
    rw [size f (mem_sdiff.mp hf).1]
  obtain ⟨c, hc, pc⟩ := residual (fun f => (L f).erase (a f)) enough
  apply bad
  refine glue T d c hd pd (fun f hf => (mem_erase.mp (hc f hf)).2) pc ?_
  intro x hx f hf adj eq
  obtain ⟨diff, mem⟩ := mem_erase.mp (hc f hf)
  exact diff (eq.symm.trans (ha f hf x hx adj (eq.symm ▸ mem)))

/-- If deleting T saves an ordinary colour then *every* proper list
precolouring of T must cost some remaining edge at least two different
entries. No requirement that T be monochromatic or even a matching. -/
lemma deletion_test [DecidableEq E]
    (size : ∀ e ∈ S, (L e).card = k)
    (bad : ¬ ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y)
    (smaller : ∀ W : Finset E, W ⊂ S → ∀ r : E → ℕ,
      (∀ e ∈ W, ∀ f ∈ W, Adj ends e f → r e ≠ r f) →
      ∀ M : E → Finset ℕ, (∀ e ∈ W, (W.image r).card ≤ (M e).card) →
      ∃ c : E → ℕ, (∀ e ∈ W, c e ∈ M e) ∧
        ∀ x ∈ W, ∀ y ∈ W, Adj ends x y → c x ≠ c y)
    (T : Finset E) (ne : T.Nonempty) (sub : T ⊆ S)
    (r : E → ℕ) (bound : ((S \ T).image r).card < k)
    (pr : ∀ e ∈ S \ T, ∀ f ∈ S \ T, Adj ends e f → r e ≠ r f)
    (d : E → ℕ) (hd : ∀ e ∈ T, d e ∈ L e)
    (pd : ∀ e ∈ T, ∀ f ∈ T, Adj ends e f → d e ≠ d f) :
    ∃ f ∈ S \ T, ∃ x ∈ T, ∃ y ∈ T, Adj ends x f ∧ Adj ends y f ∧
      d x ∈ L f ∧ d y ∈ L f ∧ d x ≠ d y := by
  refine two_losses size bad T ?_ d hd pd
  intro M enough
  exact smaller _ (sdiff_ssubset sub ne) r pr M (fun f hf =>
    le_trans (by omega) (enough f hf))

/-- Each reference class must cover the palette by its *omissions*.
The inequality counts the incidences between edges and omitted colours. -/
lemma count_omissions (r : E → ℕ) (size : ∀ e ∈ S, (L e).card = k)
    (miss : ∀ i ∈ S.image r, ∀ a ∈ S.biUnion L, ∃ e ∈ S, r e = i ∧ a ∉ L e) :
    (S.image r).card * (S.biUnion L).card ≤ S.card * ((S.biUnion L).card - k) := by
  let P := S.biUnion L
  let T := fun i => S.filter (fun e => r e = i)
  have each (i : ℕ) (hi : i ∈ S.image r) : P.card ≤ (T i).card * (P.card - k) := by
    have cov : P ⊆ (T i).biUnion (fun e => P \ L e) := by
      intro a ha
      obtain ⟨e, he, eq, no⟩ := miss i hi a ha
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, eq⟩, mem_sdiff.mpr ⟨ha, no⟩⟩
    refine (card_le_card cov).trans (card_biUnion_le.trans ?_)
    apply le_of_eq
    apply sum_const_nat
    intro e he
    have hs := (mem_filter.mp he).1
    have sub : L e ⊆ P := fun a ha => mem_biUnion.mpr ⟨e, hs, ha⟩
    rw [card_sdiff_of_subset sub, size e hs]
  calc
    (S.image r).card * P.card = ∑ _i ∈ S.image r, P.card := by simp
    _ ≤ ∑ i ∈ S.image r, (T i).card * (P.card - k) := sum_le_sum each
    _ = S.card * (P.card - k) := by
      rw [← sum_mul]
      exact congrArg (fun n => n * (P.card - k)) (card_eq_sum_card_image r S).symm

/-- Counting used colours after restricting a reference colouring. -/
lemma drop_class [DecidableEq E] (r : E → ℕ) (hk : (S.image r).card ≤ k)
    (i : ℕ) (hi : i ∈ S.image r) :
    ((S \ S.filter (fun e => r e = i)).image r).card < k := by
  have sub : (S \ S.filter (fun e => r e = i)).image r ⊆ (S.image r).erase i := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain ⟨hs, hn⟩ := mem_sdiff.mp he
    exact mem_erase.mpr ⟨fun eq => hn (mem_filter.mpr ⟨hs, eq⟩), mem_image_of_mem _ hs⟩
  exact (card_le_card sub).trans_lt ((card_erase_lt_of_mem hi).trans_le hk)

-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wpc-list-edge-colouring-conjecture.R3.H1.lean (via LTS Wiki)
/-- The accepted Hall peeling argument for the other branch of R3. -/
lemma peel : OMA.R_wpc_list_edge_colouring_conjecture_R3.H1 := by
  classical
  intro E S L D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro hne hsup hle
    let T := S.filter (fun e => (L e ∩ D).Nonempty)
    have hT : T.Nonempty := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨e, he, hea⟩ := mem_biUnion.mp (hsup ha)
      exact ⟨e, mem_filter.mpr ⟨he, a, mem_inter.mpr ⟨hea, ha⟩⟩⟩
    let M : T → Finset ℕ := fun e => L e.val ∩ D
    by_cases hall : ∀ X : Finset T, X.card ≤ (X.biUnion M).card
    · obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective M).mp hall
      let c : E → ℕ := fun e => if h : e ∈ T then g ⟨e, h⟩ else 0
      have hc (e : E) (he : e ∈ T) : c e = g ⟨e, he⟩ := dif_pos he
      refine ⟨T, hT, filter_subset _ _, c, ?_, ?_⟩
      · intro a ha b hb heq
        rw [hc a ha, hc b hb] at heq
        exact congrArg Subtype.val (hg heq)
      · intro e he
        rw [hc e he]
        obtain ⟨ha, hb⟩ := mem_inter.mp (hmem ⟨e, he⟩)
        refine ⟨ha, fun f hf hf' hc' => hf' ?_⟩
        exact mem_filter.mpr ⟨hf, _, mem_inter.mpr ⟨hc', hb⟩⟩
    · push Not at hall
      obtain ⟨X, hX⟩ := hall
      let C := X.biUnion M
      let U := X.image Subtype.val
      have hUT : U ⊆ T := by
        intro e he
        obtain ⟨u, _, rfl⟩ := mem_image.mp he
        exact u.property
      have hU : U.card = X.card := card_image_of_injective _ Subtype.val_injective
      have hUX : X.card ≤ T.card := hU ▸ card_le_card hUT
      change C.card < X.card at hX
      change T.card ≤ D.card at hle
      have hne' := sdiff_nonempty_of_card_lt_card (show C.card < D.card by omega)
      have hlt : D \ C ⊂ D := by
        obtain ⟨u, hu⟩ := card_pos.mp (show 0 < X.card by omega)
        obtain ⟨a, ha⟩ := (mem_filter.mp u.property).2
        refine ⟨sdiff_subset, fun h => ?_⟩
        exact (mem_sdiff.mp (h (mem_inter.mp ha).2)).2 (mem_biUnion.mpr ⟨u, hu, ha⟩)
      refine ih (D \ C) hlt hne' (Subset.trans sdiff_subset hsup) ?_
      have hsub : S.filter (fun e => (L e ∩ (D \ C)).Nonempty) ⊆ T \ U := by
        intro e he
        obtain ⟨hs, a, ha⟩ := mem_filter.mp he
        obtain ⟨haL, haD⟩ := mem_inter.mp ha
        obtain ⟨had, hac⟩ := mem_sdiff.mp haD
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs, a, mem_inter.mpr ⟨haL, had⟩⟩, ?_⟩
        intro heU
        obtain ⟨u, hu, rfl⟩ := mem_image.mp heU
        exact hac (mem_biUnion.mpr ⟨u, hu, mem_inter.mpr ⟨haL, had⟩⟩)
      have hCD : C ⊆ D := by
        intro a ha
        obtain ⟨u, _, hu⟩ := mem_biUnion.mp ha
        exact (mem_inter.mp hu).2
      apply (card_le_card hsub).trans
      rw [card_sdiff_of_subset hUT, card_sdiff_of_subset hCD]
      omega

/-- Any colouring after deleting one edge blocks the entire list of the
deleted edge on distinct neighbours. -/
lemma distinct_blockers [DecidableEq E]
    (bad : ¬ ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y)
    (e : E) (c : E → ℕ)
    (hc : ∀ x ∈ S \ {e}, c x ∈ L x)
    (pc : ∀ x ∈ S \ {e}, ∀ y ∈ S \ {e}, Adj ends x y → c x ≠ c y) :
    ∃ d : ℕ → E, Set.InjOn d (L e) ∧ ∀ a ∈ L e, d a ∈ S ∧ Adj ends e (d a) ∧ a ∈ L (d a) := by
  classical
  have one (a : ℕ) : ∃ f : E, a ∈ L e → f ∈ S \ {e} ∧ Adj ends e f ∧ c f = a := by
    by_cases ha : a ∈ L e
    · by_contra none
      apply bad
      refine glue {e} (fun _ => a) c ?_ ?_ hc pc ?_
      · intro x hx
        obtain rfl := mem_singleton.mp hx
        exact ha
      · intro x hx y hy adj
        exact (adj.1 ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
      intro x hx f hf adj eq
      obtain rfl := mem_singleton.mp hx
      exact none ⟨f, fun _ => ⟨hf, adj, eq.symm⟩⟩
    · exact ⟨e, fun h => (ha h).elim⟩
  choose d hd using one
  refine ⟨d, ?_, ?_⟩
  · intro a ha b hb eq
    exact (hd a ha).2.2.symm.trans ((congrArg c eq).trans (hd b hb).2.2)
  · intro a ha
    obtain ⟨hf, adj, eq⟩ := hd a ha
    have h := hc _ hf
    rw [eq] at h
    exact ⟨(mem_sdiff.mp hf).1, adj, h⟩

/-- An edge can meet at most two members of a matching, also with parallel
edges present. At either endpoint there is at most one such member. -/
lemma at_most_two [DecidableRel (Adj ends)] (T : Finset E)
    (ind : ∀ e ∈ T, ∀ f ∈ T, ¬ Adj ends e f) (g : E) :
    (T.bipartiteBelow (Adj ends) g).card ≤ 2 := by
  classical
  obtain ⟨⟨u, v⟩, huv⟩ := Sym2.mk_surjective (ends g)
  change s(u, v) = ends g at huv
  let atV := fun w : V => T.filter (fun e => w ∈ ends e)
  have one (w : V) : (atV w).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt, wx⟩ := mem_filter.mp hx
    obtain ⟨yt, wy⟩ := mem_filter.mp hy
    by_contra diff
    exact ind x xt y yt ⟨diff, w, wx, wy⟩
  have sub : T.bipartiteBelow (Adj ends) g ⊆ atV u ∪ atV v := by
    intro x hx
    obtain ⟨xt, _, w, wx, wg⟩ := (mem_bipartiteBelow _).mp hx
    rw [← huv] at wg
    rcases Sym2.mem_iff.mp wg with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨xt, wx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨xt, wx⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (one u) (one v)))

/-- In a minimal unsatisfiable subsystem of the matching constraints,
every variable has a link. It has at least two if its list is as large
as the links' lists. This second conclusion can fail at a pinned variable. -/
lemma critical_degree [DecidableEq E] (A : E → E → Prop) [DecidableRel A]
    (X F : Finset E) (D P : E → Finset ℕ)
    (bad : ∀ d : E → ℕ, (∀ e ∈ X, d e ∈ D e) →
      ∃ f ∈ F, ∃ u ∈ X, ∃ v ∈ X, A u f ∧ A v f ∧ d u ∈ P f ∧ d v ∈ P f ∧ d u ≠ d v)
    (x : E) (nonempty : (D x).Nonempty)
    (ok : ∃ d : E → ℕ, (∀ e ∈ X.erase x, d e ∈ D e) ∧
      ∀ f ∈ F, ∀ u ∈ X.erase x, ∀ v ∈ X.erase x, A u f → A v f →
        d u ∈ P f → d v ∈ P f → d u = d v) :
    let G := F.filter (fun f => 2 ≤ (X.bipartiteBelow A f).card)
    1 ≤ (G.bipartiteAbove A x).card ∧
      ((∀ f ∈ F, (P f).card ≤ (D x).card) → 2 ≤ (G.bipartiteAbove A x).card) := by
  intro G
  obtain ⟨d, hd, safe⟩ := ok
  have forced (a : ℕ) (ha : a ∈ D x) :
      ∃ f ∈ G.bipartiteAbove A x, ∃ y ∈ X.erase x, A y f ∧
        a ∈ P f ∧ d y ∈ P f ∧ a ≠ d y := by
    let c (z : E) := if z = x then a else d z
    have hc (z : E) (hz : z ∈ X) : c z ∈ D z := by
      by_cases eq : z = x
      · simpa [c, eq] using ha
      · simpa [c, eq] using hd z (mem_erase.mpr ⟨eq, hz⟩)
    obtain ⟨f, hf, u, hu, v, hv, uf, vf, cu, cv, diff⟩ := bad c hc
    have many : 2 ≤ (X.bipartiteBelow A f).card :=
      one_lt_card.mpr ⟨u, (mem_bipartiteBelow _).mpr ⟨hu, uf⟩, v,
        (mem_bipartiteBelow _).mpr ⟨hv, vf⟩, fun eq => diff (congrArg c eq)⟩
    have gf : f ∈ G := mem_filter.mpr ⟨hf, many⟩
    by_cases ux : u = x
    · subst u
      have vx : v ≠ x := fun eq => diff (congrArg c eq.symm)
      refine ⟨f, (mem_bipartiteAbove _).mpr ⟨gf, uf⟩, v, mem_erase.mpr ⟨vx, hv⟩, vf, ?_⟩
      simpa [c, vx] using And.intro cu (And.intro cv diff)
    by_cases vx : v = x
    · subst v
      refine ⟨f, (mem_bipartiteAbove _).mpr ⟨gf, vf⟩, u, mem_erase.mpr ⟨ux, hu⟩, uf, ?_⟩
      simpa [c, ux] using And.intro cv (And.intro cu diff.symm)
    simp only [c, if_neg ux, if_neg vx] at cu cv diff
    exact (diff (safe f hf u (mem_erase.mpr ⟨ux, hu⟩) v (mem_erase.mpr ⟨vx, hv⟩)
      uf vf cu cv)).elim
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨f, hf, y, hy, yf, _, dy, _⟩ := forced a ha
  refine ⟨card_pos.mpr ⟨f, hf⟩, ?_⟩
  intro big
  have ff : f ∈ F := (mem_filter.mp ((mem_bipartiteAbove _).mp hf).1).1
  obtain ⟨b, hb, outside⟩ := exists_mem_notMem_of_card_lt_card
    ((card_erase_lt_of_mem dy).trans_le (big f ff))
  obtain ⟨g, hg, z, hz, zg, bg, dz, ne⟩ := forced b hb
  refine one_lt_card.mpr ⟨f, hf, g, hg, ?_⟩
  intro eq
  subst g
  have same := safe f ff y hy z hz yf zg dy dz
  exact outside (mem_erase.mpr ⟨fun e => ne (e.trans same), bg⟩)

/-- Pass to the smallest obstructed set of variables. The incidence counts
use only those links which still touch two variables. -/
lemma critical_set [DecidableEq E] (A : E → E → Prop) [DecidableRel A]
    (T F : Finset E) (D P : E → Finset ℕ) (ne : ∀ x ∈ T, (D x).Nonempty)
    (bad : ∀ d : E → ℕ, (∀ e ∈ T, d e ∈ D e) →
      ∃ f ∈ F, ∃ u ∈ T, ∃ v ∈ T, A u f ∧ A v f ∧ d u ∈ P f ∧ d v ∈ P f ∧ d u ≠ d v) :
    ∃ X ⊆ T,
      (∀ d : E → ℕ, (∀ e ∈ X, d e ∈ D e) →
        ∃ f ∈ F, ∃ u ∈ X, ∃ v ∈ X, A u f ∧ A v f ∧ d u ∈ P f ∧ d v ∈ P f ∧ d u ≠ d v) ∧
      (∀ x ∈ X, ∃ d : E → ℕ, (∀ e ∈ X.erase x, d e ∈ D e) ∧
        ∀ f ∈ F, ∀ u ∈ X.erase x, ∀ v ∈ X.erase x, A u f → A v f →
          d u ∈ P f → d v ∈ P f → d u = d v) ∧
      let G := F.filter (fun f => 2 ≤ (X.bipartiteBelow A f).card)
      ∀ x ∈ X, 1 ≤ (G.bipartiteAbove A x).card ∧
        ((∀ f ∈ F, (P f).card ≤ (D x).card) → 2 ≤ (G.bipartiteAbove A x).card) := by
  classical
  let fails := fun X : Finset E => X ⊆ T ∧ ∀ d : E → ℕ, (∀ e ∈ X, d e ∈ D e) →
    ∃ f ∈ F, ∃ u ∈ X, ∃ v ∈ X, A u f ∧ A v f ∧ d u ∈ P f ∧ d v ∈ P f ∧ d u ≠ d v
  obtain ⟨X, ⟨sub, bx⟩, mn⟩ := exists_minimalFor_of_wellFoundedLT fails card
    ⟨T, Subset.refl _, bad⟩
  have ok (x : E) (hx : x ∈ X) : ∃ d : E → ℕ, (∀ e ∈ X.erase x, d e ∈ D e) ∧
      ∀ f ∈ F, ∀ u ∈ X.erase x, ∀ v ∈ X.erase x, A u f → A v f →
        d u ∈ P f → d v ∈ P f → d u = d v := by
    by_contra! no
    have fail : fails (X.erase x) := ⟨(erase_subset _ _).trans sub, no⟩
    exact (not_le_of_gt (card_erase_lt_of_mem hx)) (mn fail card_erase_le)
  exact ⟨X, sub, bx, ok, fun x hx => critical_degree A X F D P bx x (ne x (sub hx)) (ok x hx)⟩

/-- In a bipartite incidence table with two endpoints per link and at
least two links per point, equality of the side sizes forces degree two. -/
lemma tight_degrees (A : E → E → Prop) [DecidableRel A]
    (X G : Finset E)
    (lower : ∀ x ∈ X, 2 ≤ (G.bipartiteAbove A x).card)
    (upper : ∀ f ∈ G, (X.bipartiteBelow A f).card ≤ 2)
    (thin : G.card ≤ X.card) :
    ∀ x ∈ X, (G.bipartiteAbove A x).card = 2 := by
  intro x hx
  refine le_antisymm ?_ (lower x hx)
  by_contra! big
  have h : X.card * 2 < G.card * 2 := by
    calc
      X.card * 2 = ∑ _x ∈ X, 2 := by simp
      _ < ∑ z ∈ X, (G.bipartiteAbove A z).card := sum_lt_sum lower ⟨x, hx, big⟩
      _ = ∑ f ∈ G, (X.bipartiteBelow A f).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow A
      _ ≤ ∑ _f ∈ G, 2 := sum_le_sum upper
      _ = G.card * 2 := by simp
  omega

/-- A finite graph cannot have exactly one vertex of degree one and
all other vertices of degree two. -/
lemma pinned_parity [DecidableEq E] (A : E → E → Prop) [DecidableRel A]
    (Y H : Finset E) (x : E) (hx : x ∈ Y)
    (one : (H.bipartiteAbove A x).card = 1)
    (two : ∀ y ∈ Y.erase x, (H.bipartiteAbove A y).card = 2)
    (ends2 : ∀ f ∈ H, (Y.bipartiteBelow A f).card = 2) : False := by
  have odd : (Y.erase x).card * 2 + 1 = H.card * 2 := by
    calc
      (Y.erase x).card * 2 + 1 = (∑ y ∈ Y.erase x, (H.bipartiteAbove A y).card) +
          (H.bipartiteAbove A x).card := by rw [sum_const_nat two, one]
      _ = ∑ y ∈ Y, (H.bipartiteAbove A y).card := sum_erase_add _ _ hx
      _ = ∑ f ∈ H, (Y.bipartiteBelow A f).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow A
      _ = H.card * 2 := sum_const_nat ends2
  omega

/-- For the constraints of a matching, a minimal obstruction has strictly
more internal links than variables. In the equality case all degrees are
two. Some incidence must have unequal lists, so one variable can be fixed
outside the corresponding link list. Remove that link and minimise again.
Only the fixed variable could now have degree one, contradicting parity. -/
lemma dense_matching [DecidableEq E] (A : E → E → Prop) [DecidableRel A]
    (T F : Finset E) (L : E → Finset ℕ) (k : ℕ) (pos : 0 < k)
    (tSize : ∀ e ∈ T, (L e).card = k) (fSize : ∀ f ∈ F, (L f).card = k)
    (cap : ∀ f : E, (T.bipartiteBelow A f).card ≤ 2)
    (bad : ∀ d : E → ℕ, (∀ e ∈ T, d e ∈ L e) →
      ∃ f ∈ F, ∃ u ∈ T, ∃ v ∈ T, A u f ∧ A v f ∧ d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v) :
    ∃ X ⊆ T, ∃ G ⊆ F, X.card < G.card ∧
      (∀ f ∈ G, ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ A u f ∧ A v f) ∧
      ∀ c : E → ℕ, (∀ e ∈ X, c e ∈ L e) →
        ∃ f ∈ G, ∃ u ∈ X, ∃ v ∈ X, A u f ∧ A v f ∧ c u ∈ L f ∧ c v ∈ L f ∧ c u ≠ c v := by
  classical
  have ne (e : E) (he : e ∈ T) : (L e).Nonempty :=
    card_pos.mp (by rw [tSize e he]; exact pos)
  obtain ⟨X, sub, bx, ok, deg⟩ := critical_set A T F L L ne bad
  let G := F.filter fun f => 2 ≤ (X.bipartiteBelow A f).card
  have below (Y W : Finset E) (ss : Y ⊆ W) (f : E) :
      Y.bipartiteBelow A f ⊆ W.bipartiteBelow A f := by
    intro e he
    exact mem_filter.mpr ⟨ss (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have capX (f : E) : (X.bipartiteBelow A f).card ≤ 2 :=
    (card_le_card (below X T sub f)).trans (cap f)
  refine ⟨X, sub, G, filter_subset _ _, ?_, ?_, ?_⟩
  case refine_3 =>
    intro c hc
    obtain ⟨f, hf, u, hu, v, hv, uf, vf, cu, cv, diff⟩ := bx c hc
    refine ⟨f, mem_filter.mpr ⟨hf, ?_⟩, u, hu, v, hv, uf, vf, cu, cv, diff⟩
    exact one_lt_card.mpr ⟨u, mem_filter.mpr ⟨hu, uf⟩, v, mem_filter.mpr ⟨hv, vf⟩,
      fun eq => diff (congrArg c eq)⟩
  case refine_2 =>
    intro f hf
    obtain ⟨u, hu, v, hv, diff⟩ := one_lt_card.mp (mem_filter.mp hf).2
    exact ⟨u, (mem_filter.mp hu).1, v, (mem_filter.mp hv).1, diff,
      (mem_filter.mp hu).2, (mem_filter.mp hv).2⟩
  by_contra! thin
  have two : ∀ x ∈ X, (G.bipartiteAbove A x).card = 2 := by
    refine tight_degrees A X G ?_ (fun f _ => capX f) thin
    intro x hx
    exact (deg x hx).2 (fun f hf => (fSize f hf).trans_le (tSize x (sub hx)).ge)
  let d (e : E) := sInf (L e : Set ℕ)
  have hd (e : E) (he : e ∈ X) : d e ∈ L e := Nat.sInf_mem (ne e (sub he))
  obtain ⟨f, hf, u, hu, v, hv, uf, vf, _, _, diff⟩ := bx d hd
  have fg : f ∈ G := mem_filter.mpr ⟨hf, one_lt_card.mpr
    ⟨u, mem_filter.mpr ⟨hu, uf⟩, v, mem_filter.mpr ⟨hv, vf⟩, fun eq => diff (congrArg d eq)⟩⟩
  have witness : ∃ x ∈ X, A x f ∧ ∃ a ∈ L x, a ∉ L f := by
    by_contra no
    have agree (e : E) (he : e ∈ X) (ef : A e f) : d e = d f := by
      have eq : L e = L f := by
        refine eq_of_subset_of_card_le ?_ ((fSize f hf).trans_le (tSize e (sub he)).ge)
        intro a ha
        by_contra miss
        exact no ⟨e, he, ef, a, ha, miss⟩
      simp only [d, eq]
    exact diff ((agree u hu uf).trans (agree v hv vf).symm)
  obtain ⟨x, hx, xf, a, ax, outside⟩ := witness
  let D := fun e => if e = x then ({a} : Finset ℕ) else L e
  have nd (e : E) (he : e ∈ X) : (D e).Nonempty := by
    by_cases eq : e = x
    · simp [D, eq]
    · simpa [D, eq] using ne e (sub he)
  have pinned (c : E → ℕ) (hc : ∀ e ∈ X, c e ∈ D e) :
      ∃ g ∈ F.erase f, ∃ y ∈ X, ∃ z ∈ X, A y g ∧ A z g ∧
        c y ∈ L g ∧ c z ∈ L g ∧ c y ≠ c z := by
    have cx : c x = a := by simpa [D] using hc x hx
    have orig (e : E) (he : e ∈ X) : c e ∈ L e := by
      by_cases eq : e = x
      · simpa [eq, cx] using ax
      · simpa [D, eq] using hc e he
    obtain ⟨g, hg, y, hy, z, hz, yg, zg, cy, cz, yz⟩ := bx c orig
    refine ⟨g, mem_erase.mpr ⟨?_, hg⟩, y, hy, z, hz, yg, zg, cy, cz, yz⟩
    intro eq
    subst g
    have xy : x ≠ y := fun h => outside (by rw [← h, cx] at cy; exact cy)
    have xz : x ≠ z := fun h => outside (by rw [← h, cx] at cz; exact cz)
    exact (not_lt_of_ge (capX f)) (two_lt_card_iff.mpr
      ⟨x, y, z, mem_filter.mpr ⟨hx, xf⟩, mem_filter.mpr ⟨hy, yg⟩, mem_filter.mpr ⟨hz, zg⟩,
        xy, xz, fun h => yz (congrArg c h)⟩)
  obtain ⟨Y, sy, byFail, _, dY⟩ := critical_set A X (F.erase f) D L nd pinned
  have xy : x ∈ Y := by
    by_contra no
    obtain ⟨c, hc, safe⟩ := ok x hx
    have inc : Y ⊆ X.erase x := fun e he =>
      mem_erase.mpr ⟨fun h => no (h ▸ he), sy he⟩
    have good (e : E) (he : e ∈ Y) : c e ∈ D e := by
      simpa [D, (mem_erase.mp (inc he)).1] using hc e (inc he)
    obtain ⟨g, hg, j, hj, l, hl, jg, lg, cj, cl, ne'⟩ := byFail c good
    exact ne' (safe g (mem_erase.mp hg).2 j (inc hj) l (inc hl) jg lg cj cl)
  let H := (F.erase f).filter fun g => 2 ≤ (Y.bipartiteBelow A g).card
  have inc (e : E) : H.bipartiteAbove A e ⊆ G.bipartiteAbove A e := by
    intro g hg
    obtain ⟨gh, eg⟩ := (mem_bipartiteAbove _).mp hg
    obtain ⟨gf, ge⟩ := mem_filter.mp gh
    exact (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr
      ⟨(mem_erase.mp gf).2, ge.trans (card_le_card (below Y X sy g))⟩, eg⟩
  refine pinned_parity A Y H x xy ?_ ?_ ?_
  · have strict : H.bipartiteAbove A x ⊂ G.bipartiteAbove A x := by
      refine ⟨inc x, fun he => ?_⟩
      have hf' := he ((mem_bipartiteAbove _).mpr ⟨fg, xf⟩)
      exact (mem_erase.mp (mem_filter.mp ((mem_bipartiteAbove _).mp hf').1).1).1 rfl
    exact le_antisymm (Nat.le_of_lt_succ ((card_lt_card strict).trans_eq (two x hx))) (dY x xy).1
  · intro y hy
    obtain ⟨no, mem⟩ := mem_erase.mp hy
    refine le_antisymm ((card_le_card (inc y)).trans (two y (sy mem)).le) ((dY y mem).2 ?_)
    intro g hg
    simp only [D, if_neg no, fSize g (mem_erase.mp hg).2, tSize y (sub (sy mem)), le_refl]
  · intro g hg
    exact le_antisymm ((card_le_card (below Y X sy g)).trans (capX g)) (mem_filter.mp hg).2

/-- A sufficient extension condition independent of the open steps. Make
the members of a matching into vertices, with each edge outside the
matching joining two of them counted as a link. If every subset spans at
most as many links as vertices (a pseudoforest), one extra list entry
per edge suffices to put the matching back. -/
theorem add_sparse_matching [DecidableEq E]
    (T : Finset E) (sub : T ⊆ S) (ind : ∀ e ∈ T, ∀ f ∈ T, ¬ Adj ends e f)
    (sparse : ∀ X ⊆ T, ∀ G ⊆ S \ T,
      (∀ f ∈ G, ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ Adj ends u f ∧ Adj ends v f) → G.card ≤ X.card)
    (pos : 0 < k)
    (residual : ∀ M : E → Finset ℕ, (∀ e ∈ S \ T, k - 1 ≤ (M e).card) →
      ∃ c : E → ℕ, (∀ e ∈ S \ T, c e ∈ M e) ∧
        ∀ x ∈ S \ T, ∀ y ∈ S \ T, Adj ends x y → c x ≠ c y)
    (size : ∀ e ∈ S, (L e).card = k) :
    ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y := by
  classical
  by_contra bad
  obtain ⟨X, xt, G, gs, gt, links, _⟩ :=
    dense_matching (Adj ends) T (S \ T) L k pos
      (fun e he => size e (sub he)) (fun f hf => size f (mem_sdiff.mp hf).1)
      (at_most_two T ind) (fun d hd => two_losses size bad T residual d hd
        (fun e he f hf adj => (ind e he f hf adj).elim))
  exact (not_le_of_gt gt) (sparse X xt G gs links)

/-- A matching of links cannot witness the strict excess. -/
lemma links_not_independent (X G : Finset E) (gt : X.card < G.card)
    (links : ∀ f ∈ G, ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ Adj ends u f ∧ Adj ends v f)
    (ind : ∀ e ∈ G, ∀ f ∈ G, ¬ Adj ends e f) : False := by
  classical
  have upper (e : E) : (G.bipartiteAbove (Adj ends) e).card ≤ 2 := by
    refine (card_le_card ?_).trans (at_most_two G ind e)
    intro f hf
    obtain ⟨fg, adj⟩ := (mem_bipartiteAbove _).mp hf
    exact (mem_bipartiteBelow _).mpr ⟨fg, adj_symm adj⟩
  have lower (f : E) (hf : f ∈ G) : 2 ≤ (X.bipartiteBelow (Adj ends) f).card := by
    obtain ⟨u, hu, v, hv, diff, uf, vf⟩ := links f hf
    exact one_lt_card.mpr ⟨u, mem_filter.mpr ⟨hu, uf⟩, v, mem_filter.mpr ⟨hv, vf⟩, diff⟩
  have h : G.card * 2 ≤ X.card * 2 := by
    calc
      G.card * 2 = ∑ _f ∈ G, 2 := by simp
      _ ≤ ∑ f ∈ G, (X.bipartiteBelow (Adj ends) f).card := sum_le_sum lower
      _ = ∑ e ∈ X, (G.bipartiteAbove (Adj ends) e).card :=
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Adj ends)).symm
      _ ≤ ∑ _e ∈ X, 2 := sum_le_sum (fun e _ => upper e)
      _ = X.card * 2 := by simp
  omega

/-- An unconditional family for arbitrary k. Start with any ordinary
colouring whose classes can be ordered so that each class, with just
the earlier edges as links, satisfies the pseudoforest bound.
Then lists of size at least k suffice, with no restriction on their union. -/
theorem ordered_matchings [DecidableEq E] (r : E → ℕ)
    (bounded : ∀ e ∈ S, r e < k)
    (proper : ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → r e ≠ r f)
    (sparse : ∀ i < k, ∀ X ⊆ S.filter (fun e => r e = i),
      ∀ G ⊆ S.filter (fun e => r e < i),
      (∀ f ∈ G, ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ Adj ends u f ∧ Adj ends v f) → G.card ≤ X.card)
    (size : ∀ e ∈ S, k ≤ (L e).card) :
    ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ x ∈ S, ∀ y ∈ S, Adj ends x y → c x ≠ c y := by
  classical
  induction k generalizing S L with
  | zero =>
    exact ⟨r, fun e he => (Nat.not_lt_zero _ (bounded e he)).elim, proper⟩
  | succ k ih =>
    let T := S.filter fun e => r e = k
    have sub : T ⊆ S := filter_subset _ _
    have left : S \ T ⊆ S.filter (fun e => r e < k) := by
      intro e he
      obtain ⟨hs, no⟩ := mem_sdiff.mp he
      have ne : r e ≠ k := fun eq => no (mem_filter.mpr ⟨hs, eq⟩)
      exact mem_filter.mpr ⟨hs, lt_of_le_of_ne (Nat.le_of_lt_succ (bounded e hs)) ne⟩
    have ind (e : E) (he : e ∈ T) (f : E) (hf : f ∈ T) : ¬ Adj ends e f := by
      intro adj
      exact proper e (sub he) f (sub hf) adj
        ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
    have chooseLists (e : E) : ∃ A : Finset ℕ, e ∈ S → A ⊆ L e ∧ A.card = k+1 := by
      by_cases he : e ∈ S
      · obtain ⟨A, st, eq⟩ := exists_subset_card_eq (size e he)
        exact ⟨A, fun _ => ⟨st, eq⟩⟩
      exact ⟨∅, fun h => (he h).elim⟩
    choose M hM using chooseLists
    have prior (N : E → Finset ℕ) (hn : ∀ e ∈ S \ T, k+1-1 ≤ (N e).card) :
        ∃ c : E → ℕ, (∀ e ∈ S \ T, c e ∈ N e) ∧
          ∀ x ∈ S \ T, ∀ y ∈ S \ T, Adj ends x y → c x ≠ c y := by
      refine ih (fun e he => (mem_filter.mp (left he)).2)
        (fun e he f hf => proper e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1) ?_ hn
      intro i hi X hx G hg
      exact sparse i (Nat.lt_succ_of_lt hi) X (hx.trans (filter_subset_filter _ sdiff_subset))
        G (hg.trans (filter_subset_filter _ sdiff_subset))
    obtain ⟨c, hc, pc⟩ := add_sparse_matching T sub ind
      (fun X xt G gs => sparse k (Nat.lt_succ_self _) X xt G (gs.trans left))
      (Nat.succ_pos k) prior (L := M) (fun e he => (hM e he).2)
    exact ⟨c, fun e he => (hM e he).1 (hc e he), pc⟩

/-- First minimise the set of links, then run the degree argument.
On the resulting subset X every link has a witness for which it alone
causes a double loss. -/
lemma indispensable_links [DecidableEq E]
    (T : Finset E) (sub : T ⊆ S) (ind : ∀ e ∈ T, ∀ f ∈ T, ¬ Adj ends e f)
    (pos : 0 < k) (size : ∀ e ∈ S, (L e).card = k)
    (block : ∀ d : E → ℕ, (∀ e ∈ T, d e ∈ L e) →
      ∃ f ∈ S \ T, ∃ u ∈ T, ∃ v ∈ T, Adj ends u f ∧ Adj ends v f ∧
        d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v) :
    ∃ X ⊆ T, ∃ G ⊆ S \ T, X.card < G.card ∧
      (∀ f ∈ G, ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ Adj ends u f ∧ Adj ends v f) ∧
      let clash := fun (d : E → ℕ) f => ∃ u ∈ X, ∃ v ∈ X, Adj ends u f ∧ Adj ends v f ∧
        d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v
      (∀ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) → ∃ f ∈ G, clash d f) ∧
      ∀ f ∈ G, ∃ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) ∧ ∀ g ∈ G, clash d g ↔ g = f := by
  classical
  let fails (F : Finset E) := F ⊆ S \ T ∧ ∀ d : E → ℕ, (∀ e ∈ T, d e ∈ L e) →
    ∃ f ∈ F, ∃ u ∈ T, ∃ v ∈ T, Adj ends u f ∧ Adj ends v f ∧
      d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v
  obtain ⟨F, ⟨fs, bf⟩, small⟩ := exists_minimalFor_of_wellFoundedLT fails card
    ⟨S \ T, Subset.refl _, block⟩
  obtain ⟨X, xt, G, gf, gt, links, bx⟩ :=
    dense_matching (Adj ends) T F L k pos (fun e he => size e (sub he))
      (fun f hf => size f (mem_sdiff.mp (fs hf)).1) (at_most_two T ind) bf
  refine ⟨X, xt, G, gf.trans fs, gt, links, bx, ?_⟩
  intro f hf
  have avoid : ∃ d : E → ℕ, (∀ e ∈ T, d e ∈ L e) ∧
      ∀ g ∈ F.erase f, ∀ u ∈ T, ∀ v ∈ T, Adj ends u g → Adj ends v g →
        d u ∈ L g → d v ∈ L g → d u = d v := by
    by_contra! no
    have be : fails (F.erase f) := ⟨(erase_subset _ _).trans fs, no⟩
    exact (not_le_of_gt (card_erase_lt_of_mem (gf hf))) (small be card_erase_le)
  obtain ⟨d, hd, safe⟩ := avoid
  have dx : ∀ e ∈ X, d e ∈ L e := fun e he => hd e (xt he)
  have unique (g : E) (hg : g ∈ G)
      (clash : ∃ u ∈ X, ∃ v ∈ X, Adj ends u g ∧ Adj ends v g ∧
        d u ∈ L g ∧ d v ∈ L g ∧ d u ≠ d v) : g = f := by
    by_contra ne
    obtain ⟨u, hu, v, hv, ug, vg, du, dv, diff⟩ := clash
    exact diff (safe g (mem_erase.mpr ⟨ne, gf hg⟩) u (xt hu) v (xt hv) ug vg du dv)
  obtain ⟨g, hg, clash⟩ := bx d dx
  have eq := unique g hg clash
  subst g
  refine ⟨d, dx, fun h hh => ⟨unique h hh, ?_⟩⟩
  rintro rfl
  exact clash

/-- Each ordinary class in a minimal obstruction at k = 3 has at least
three edges. In a class of size two the lists would be disjoint. An edge
touching the first member can then block at most two of the nine ordered
pairs, and there are at most four such edges outside the class. -/
lemma three_class_large [DecidableEq E]
    (T : Finset E) (sub : T ⊆ S) (size : ∀ e ∈ S, (L e).card = 3)
    (s : E → ℕ) (pr : ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → s e ≠ s f)
    (bound : ((S \ T).image s).card < 3)
    (block : ∀ d : E → ℕ, (∀ e ∈ T, d e ∈ L e) →
      ∃ f ∈ S \ T, ∃ u ∈ T, ∃ v ∈ T, Adj ends u f ∧ Adj ends v f ∧
        d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v) :
    3 ≤ T.card := by
  classical
  have ne (e : E) (he : e ∈ T) : (L e).Nonempty :=
    card_pos.mp (by rw [size e (sub he)]; decide)
  obtain ⟨_, _, u, hu, v, hv, _, _, _, _, diff⟩ :=
    block (fun e => sInf (L e : Set ℕ)) (fun e he => Nat.sInf_mem (ne e he))
  have two : 1 < T.card := one_lt_card.mpr ⟨u, hu, v, hv, fun h => diff (by rw [h])⟩
  by_contra! small
  obtain ⟨x, y, xy, pair⟩ := card_eq_two.mp (show T.card = 2 by omega)
  have members (e : E) (he : e ∈ T) : e = x ∨ e = y := by simpa [pair] using he
  have dis : Disjoint (L x) (L y) := by
    refine disjoint_left.mpr ?_
    intro a ax ay
    have constant (e : E) (he : e ∈ T) : a ∈ L e := by
      rcases members e he with rfl | rfl
      · exact ax
      · exact ay
    obtain ⟨_, _, _, _, _, _, _, _, _, _, neq⟩ := block (fun _ => a) constant
    exact neq rfl
  let F := (S \ T).filter fun f => Adj ends x f
  have fs : F ⊆ S \ T := filter_subset _ _
  have four : F.card ≤ 4 := by
    have cap (i : ℕ) (_hi : i ∈ (S \ T).image s) :
        (F.filter fun z => s z = i).card ≤ 2 := by
      let U := F.filter fun z => s z = i
      have ind (e : E) (he : e ∈ U) (f : E) (hf : f ∈ U) : ¬ Adj ends e f := by
        obtain ⟨ef, ei⟩ := mem_filter.mp he
        obtain ⟨ff, fi⟩ := mem_filter.mp hf
        exact fun a => pr e (mem_sdiff.mp (fs ef)).1 f (mem_sdiff.mp (fs ff)).1 a (ei.trans fi.symm)
      refine (card_le_card ?_).trans (at_most_two U ind x)
      intro z hz
      exact (mem_bipartiteBelow _).mpr ⟨hz, adj_symm (mem_filter.mp (mem_filter.mp hz).1).2⟩
    have maps : Set.MapsTo s F ((S \ T).image s) := fun _ hf => mem_image_of_mem _ (fs hf)
    calc
      F.card = ∑ i ∈ (S \ T).image s, (F.filter fun z => s z = i).card :=
        card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _i ∈ (S \ T).image s, 2 := sum_le_sum cap
      _ = ((S \ T).image s).card * 2 := by simp
      _ ≤ 4 := by omega
  let box := fun f => (L x ∩ L f) ×ˢ (L y ∩ L f)
  have each (f : E) (hf : f ∈ F) : (box f).card ≤ 2 := by
    have sep : Disjoint (L x ∩ L f) (L y ∩ L f) :=
      dis.mono (inter_subset_left) (inter_subset_left)
    have sum : (L x ∩ L f).card + (L y ∩ L f).card ≤ 3 := by
      rw [← card_union_of_disjoint sep, ← size f (mem_sdiff.mp (fs hf)).1]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    dsimp only [box]
    rw [card_product]
    generalize (L x ∩ L f).card = m at *
    generalize (L y ∩ L f).card = n at *
    have hm : m ≤ 3 := by omega
    interval_cases m <;> omega
  have cover : L x ×ˢ L y ⊆ F.biUnion box := by
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    let c := fun e : E => if e = x then a else b
    have cx : c x = a := if_pos rfl
    have cy : c y = b := if_neg xy.symm
    have good (e : E) (he : e ∈ T) : c e ∈ L e := by
      rcases members e he with h | h
      · rwa [h, cx]
      · rwa [h, cy]
    obtain ⟨f, hf, z, hz, w, hw, zf, wf, cz, cw, ne'⟩ := block c good
    have all : Adj ends x f ∧ a ∈ L f ∧ b ∈ L f := by
      rcases members z hz with rfl | rfl <;> rcases members w hw with rfl | rfl
      · exact (ne' rfl).elim
      · exact ⟨zf, cx ▸ cz, cy ▸ cw⟩
      · exact ⟨wf, cx ▸ cw, cy ▸ cz⟩
      · exact (ne' rfl).elim
    exact mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨hf, all.1⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨ha, all.2.1⟩, mem_inter.mpr ⟨hb, all.2.2⟩⟩⟩
  have nine : (L x ×ˢ L y).card = 9 := by
    rw [card_product, size x (sub (by simp [pair])), size y (sub (by simp [pair]))]
  have le : (L x ×ˢ L y).card ≤ F.card * 2 := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    simpa using sum_le_sum each
  omega

/-- One extra colour. Each edge forbids just one label and each ordinary
class must see all the forbidden labels. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ (S : Finset E) (k q : ℕ) (L : E → Finset ℕ),
    let proper := fun c : E → ℕ => ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f
    3 ≤ k → 2 * k < S.card → 9 ≤ S.card → (∃ r, proper r ∧ (S.image r).card = k) →
    (∀ r, proper r → k ≤ (S.image r).card) →
    (∀ e ∈ S, (L e).card = k) → S.biUnion L = range q →
    q = k + 1 → k * (k + 1) ≤ S.card →
    (∀ W : Finset E, W.Nonempty → W ⊂ S →
      ∃ e ∈ W, ∃ f ∈ S \ W, Adj ends e f ∧ (L e ∩ L f).Nonempty) →
    (∀ D : Finset ℕ, D.Nonempty → D ⊆ range q →
      D.card < (S.filter fun e => (L e ∩ D).Nonempty).card) →
    (∀ e ∈ S, ∃ d : ℕ → E, Set.InjOn d (L e) ∧
      ∀ a ∈ L e, d a ∈ S ∧ Adj ends e (d a) ∧ a ∈ L (d a)) →
    (∀ r, proper r → (S.image r).card = k → ∀ i ∈ S.image r,
      let T := S.filter fun e => r e = i
      ∃ X ⊆ T, ∃ G ⊆ S \ T, X.card < G.card ∧ (k = 3 → 3 ≤ X.card) ∧
      let clash := fun (d : E → ℕ) f => ∃ u ∈ X, ∃ v ∈ X, Adj ends u f ∧ Adj ends v f ∧
        d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v
      (∀ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) → ∃ f ∈ G, clash d f) ∧
      ∀ f ∈ G, ∃ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) ∧ ∀ g ∈ G, clash d g ↔ g = f) →
    (∀ a b : ℕ, a < b → ∀ U : Finset E, U ⊆ S →
      (∀ e ∈ U, b ∈ L e) →
      (∀ e ∈ U, ∀ f ∈ S, Adj ends e f → b ∈ L f → f ∈ U) →
      (∃ e ∈ U, a ∉ L e) →
      ∃ x ∈ U, a ∉ L x ∧ ∃ z ∈ U, a ∈ L z ∧ Adj ends x z ∧
        ∃ y ∈ S \ U, a ∈ L y ∧ b ∉ L y ∧ ¬ Adj ends x y) →
    (∀ (p : Equiv.Perm ℕ) (U : Finset E), U ⊆ S →
      (∑ e ∈ U, ∑ i ∈ L e, p.symm i) < (∑ e ∈ U, ∑ i ∈ L e, i) →
      ∃ c, proper c ∧ (∀ e ∈ S, (if e ∈ U then p (c e) else c e) ∈ L e) ∧
        ∃ x ∈ U, c x ∉ L x ∧ ∃ y ∈ S \ U, p (c y) ∉ L y ∧
          Relation.TransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj ends u v ∧ p (c u) = c v ∧
            (v = y ∨ (c v ∈ L v ∧ p (c v) ∈ L v))) x y) →
    ∃ c, (∀ e ∈ S, c e ∈ L e) ∧ proper c

/-- At least two extra colours. The size bound counts omissions
across all ordinary classes. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ (S : Finset E) (k q : ℕ) (L : E → Finset ℕ),
    let proper := fun c : E → ℕ => ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f
    3 ≤ k → 2 * k < S.card → 9 ≤ S.card → (∃ r, proper r ∧ (S.image r).card = k) →
    (∀ r, proper r → k ≤ (S.image r).card) →
    (∀ e ∈ S, (L e).card = k) → S.biUnion L = range q →
    k + 2 ≤ q → k * q ≤ S.card * (q - k) →
    (∀ W : Finset E, W.Nonempty → W ⊂ S →
      ∃ e ∈ W, ∃ f ∈ S \ W, Adj ends e f ∧ (L e ∩ L f).Nonempty) →
    (∀ D : Finset ℕ, D.Nonempty → D ⊆ range q →
      D.card < (S.filter fun e => (L e ∩ D).Nonempty).card) →
    (∀ e ∈ S, ∃ d : ℕ → E, Set.InjOn d (L e) ∧
      ∀ a ∈ L e, d a ∈ S ∧ Adj ends e (d a) ∧ a ∈ L (d a)) →
    (∀ r, proper r → (S.image r).card = k → ∀ i ∈ S.image r,
      let T := S.filter fun e => r e = i
      ∃ X ⊆ T, ∃ G ⊆ S \ T, X.card < G.card ∧ (k = 3 → 3 ≤ X.card) ∧
      let clash := fun (d : E → ℕ) f => ∃ u ∈ X, ∃ v ∈ X, Adj ends u f ∧ Adj ends v f ∧
        d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v
      (∀ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) → ∃ f ∈ G, clash d f) ∧
      ∀ f ∈ G, ∃ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) ∧ ∀ g ∈ G, clash d g ↔ g = f) →
    (∀ a b : ℕ, a < b → ∀ U : Finset E, U ⊆ S →
      (∀ e ∈ U, b ∈ L e) →
      (∀ e ∈ U, ∀ f ∈ S, Adj ends e f → b ∈ L f → f ∈ U) →
      (∃ e ∈ U, a ∉ L e) →
      ∃ x ∈ U, a ∉ L x ∧ ∃ z ∈ U, a ∈ L z ∧ Adj ends x z ∧
        ∃ y ∈ S \ U, a ∈ L y ∧ b ∉ L y ∧ ¬ Adj ends x y) →
    (∀ (p : Equiv.Perm ℕ) (U : Finset E), U ⊆ S →
      (∑ e ∈ U, ∑ i ∈ L e, p.symm i) < (∑ e ∈ U, ∑ i ∈ L e, i) →
      ∃ c, proper c ∧ (∀ e ∈ S, (if e ∈ U then p (c e) else c e) ∈ L e) ∧
        ∃ x ∈ U, c x ∉ L x ∧ ∃ y ∈ S \ U, p (c y) ∉ L y ∧
          Relation.TransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj ends u v ∧ p (c u) = c v ∧
            (v = y ∨ (c v ∈ L v ∧ p (c v) ∈ L v))) x y) →
    ∃ c, (∀ e ∈ S, c e ∈ L e) ∧ proper c

/-- Work in a fixed ambient edge type, allowing both the reference
colouring and the list size to change when passing to fewer edges. -/
theorem reduce_on
    (V E : Type) [Fintype E] [DecidableEq E] (ends : E → Sym2 V)
    (loop : ∀ e, ¬ (ends e).IsDiag)
    (casesAbove : 9 ≤ Fintype.card E → H1 ∧ H2)
    (S₀ : Finset E) (L₀ : E → Finset ℕ) (k₀ : ℕ)
    (size₀ : ∀ e ∈ S₀, (L₀ e).card = k₀)
    (r₀ : E → ℕ) (bound₀ : (S₀.image r₀).card ≤ k₀)
    (prop₀ : ∀ e ∈ S₀, ∀ f ∈ S₀, Adj ends e f → r₀ e ≠ r₀ f) :
    ∃ c : E → ℕ, (∀ e ∈ S₀, c e ∈ L₀ e) ∧
      ∀ x ∈ S₀, ∀ y ∈ S₀, Adj ends x y → c x ≠ c y := by
  classical
  let Proper := fun (W : Finset E) (c : E → ℕ) =>
    ∀ e ∈ W, ∀ f ∈ W, Adj ends e f → c e ≠ c f
  let Good := fun (W : Finset E) (M : E → Finset ℕ) =>
    ∃ c, (∀ e ∈ W, c e ∈ M e) ∧ Proper W c
  let Bad := fun (W : Finset E) (t : ℕ) (M : E → Finset ℕ) =>
    (∃ r, Proper W r ∧ (W.image r).card ≤ t) ∧ (∀ e ∈ W, (M e).card = t) ∧ ¬ Good W M
  by_contra fail
  have ex : ∃ W t M, Bad W t M := ⟨S₀, k₀, L₀, ⟨r₀, prop₀, bound₀⟩, size₀, fail⟩
  obtain ⟨S, ⟨k, M, bM⟩, ms⟩ := exists_minimalFor_of_wellFoundedLT
    (fun W => ∃ t M, Bad W t M) card ex
  obtain ⟨L, ⟨⟨r, pr, bound⟩, size, bad⟩, ml⟩ := exists_minimalFor_of_wellFoundedLT
    (Bad S k) (fun L => ∑ e ∈ S, ∑ i ∈ L e, i) ⟨M, bM⟩
  have ne : S.Nonempty := by
    by_contra no
    apply bad
    exact ⟨r, fun e he => (no ⟨e, he⟩).elim, pr⟩
  obtain ⟨e₀, he₀⟩ := ne
  have pos : 0 < k := (card_pos.mpr (show (S.image r).Nonempty from ⟨r e₀, mem_image_of_mem r he₀⟩)).trans_le bound
  have smaller (W : Finset E) (hw : W ⊂ S) (s : E → ℕ) (ps : Proper W s)
      (N : E → Finset ℕ) (enough : ∀ e ∈ W, (W.image s).card ≤ (N e).card) : Good W N := by
    by_contra no
    let t := (W.image s).card
    have chooseLists (e : E) : ∃ A : Finset ℕ, e ∈ W → A ⊆ N e ∧ A.card = t := by
      by_cases he : e ∈ W
      · obtain ⟨A, sub, eq⟩ := exists_subset_card_eq (enough e he)
        exact ⟨A, fun _ => ⟨sub, eq⟩⟩
      exact ⟨∅, fun h => (he h).elim⟩
    choose A ha using chooseLists
    have b : Bad W t A := by
      refine ⟨⟨s, ps, le_rfl⟩, fun e he => (ha e he).2, ?_⟩
      rintro ⟨c, hc, pc⟩
      exact no ⟨c, fun e he => (ha e he).1 (hc e he), pc⟩
    exact (not_le_of_gt (card_lt_card hw)) (ms ⟨t, A, b⟩ (card_lt_card hw).le)
  have lower (N : E → Finset ℕ) (same : ∀ e ∈ S, (N e).card = k)
      (lt : (∑ e ∈ S, ∑ i ∈ N e, i) < ∑ e ∈ S, ∑ i ∈ L e, i) : Good S N := by
    by_contra no
    exact (not_le_of_gt lt) (ml ⟨⟨r, pr, bound⟩, same, no⟩ lt.le)
  have rest (T : Finset E) (nt : T.Nonempty) (st : T ⊆ S) : Good (S \ T) L := by
    refine smaller _ (sdiff_ssubset st nt) r
      (fun e he f hf => pr e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1) L ?_
    intro e he
    rw [size e (mem_sdiff.mp he).1]
    exact (card_le_card (image_mono r sdiff_subset)).trans bound
  have connected (W : Finset E) (nw : W.Nonempty) (ws : W ⊂ S) :
      ∃ e ∈ W, ∃ f ∈ S \ W, Adj ends e f ∧ (L e ∩ L f).Nonempty := by
    by_contra no
    obtain ⟨d, hd, pd⟩ := smaller W ws r (fun e he f hf => pr e (ws.1 he) f (ws.1 hf)) L
      (fun e he => (card_le_card (image_mono r ws.1)).trans (bound.trans (size e (ws.1 he)).ge))
    obtain ⟨c, hc, pc⟩ := rest W nw ws.1
    apply bad
    refine glue W d c hd pd hc pc ?_
    intro e he f hf adj eq
    exact no ⟨e, he, f, hf, adj, d e, mem_inter.mpr ⟨hd e he, eq.symm ▸ hc f hf⟩⟩
  have hall (D : Finset ℕ) (nd : D.Nonempty) (sd : D ⊆ S.biUnion L) :
      D.card < (S.filter fun e => (L e ∩ D).Nonempty).card := by
    by_contra! le
    obtain ⟨T, nt, st, d, inj, ok⟩ := peel E S L D nd sd le
    obtain ⟨c, hc, pc⟩ := rest T nt st
    apply bad
    refine glue T d c (fun e he => (ok e he).1) ?_ hc pc ?_
    · exact fun e he f hf adj eq => adj.1 (inj he hf eq)
    · intro e he f hf _ eq
      exact (ok e he).2 f (mem_sdiff.mp hf).1 (mem_sdiff.mp hf).2 (eq.symm ▸ hc f hf)
  have block (e : E) (he : e ∈ S) : ∃ d : ℕ → E, Set.InjOn d (L e) ∧
      ∀ a ∈ L e, d a ∈ S ∧ Adj ends e (d a) ∧ a ∈ L (d a) := by
    obtain ⟨c, hc, pc⟩ := rest {e} (singleton_nonempty _) (singleton_subset_iff.mpr he)
    exact distinct_blockers bad e c hc pc
  have optimal (s : E → ℕ) (ps : Proper S s) : k ≤ (S.image s).card := by
    by_contra! small
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (L e₀).card by rw [size e₀ he₀]; exact pos)
    have drop : ((S \ {e₀}).image s).card < k :=
      (card_le_card (image_mono s sdiff_subset)).trans_lt small
    obtain ⟨_, _, _, _, _, _, _, _, _, _, diff⟩ :=
      deletion_test size bad smaller {e₀} (singleton_nonempty _) (singleton_subset_iff.mpr he₀)
        s drop (fun e he f hf => ps e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1)
        (fun _ => a) (by simpa using ha)
        (fun e he f hf adj => (adj.1 ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim)
    exact diff rfl
  have exactK : (S.image r).card = k := le_antisymm bound (optimal r pr)
  have matching (s : E → ℕ) (ps : Proper S s) (eq : (S.image s).card = k)
      (i : ℕ) (hi : i ∈ S.image s) :
      let T := S.filter fun e => s e = i
      ∀ d : E → ℕ, (∀ e ∈ T, d e ∈ L e) →
      ∃ f ∈ S \ T, ∃ x ∈ T, ∃ y ∈ T, Adj ends x f ∧ Adj ends y f ∧
        d x ∈ L f ∧ d y ∈ L f ∧ d x ≠ d y := by
    intro T d hd
    have nt : T.Nonempty := by
      obtain ⟨x, hx, xi⟩ := mem_image.mp hi
      exact ⟨x, mem_filter.mpr ⟨hx, xi⟩⟩
    refine deletion_test size bad smaller T nt (filter_subset _ _) s (drop_class s eq.le i hi)
      (fun e he f hf => ps e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1) d hd ?_
    intro e he f hf adj
    obtain ⟨es, ei⟩ := mem_filter.mp he
    obtain ⟨fs, fi⟩ := mem_filter.mp hf
    exact (ps e es f fs adj (ei.trans fi.symm)).elim
  have excess (s : E → ℕ) (ps : Proper S s) (eq : (S.image s).card = k)
      (i : ℕ) (hi : i ∈ S.image s) :
      let T := S.filter fun e => s e = i
      ∃ X ⊆ T, ∃ G ⊆ S \ T, X.card < G.card ∧
        (∀ f ∈ G, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Adj ends x f ∧ Adj ends y f) ∧
        let clash := fun (d : E → ℕ) f => ∃ u ∈ X, ∃ v ∈ X, Adj ends u f ∧ Adj ends v f ∧
          d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v
        (∀ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) → ∃ f ∈ G, clash d f) ∧
        ∀ f ∈ G, ∃ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) ∧ ∀ g ∈ G, clash d g ↔ g = f := by
    intro T
    have ind (e : E) (he : e ∈ T) (f : E) (hf : f ∈ T) : ¬ Adj ends e f := by
      obtain ⟨es, ei⟩ := mem_filter.mp he
      obtain ⟨fs, fi⟩ := mem_filter.mp hf
      exact fun adj => ps e es f fs adj (ei.trans fi.symm)
    exact indispensable_links T (filter_subset _ _) ind pos size (matching s ps eq i hi)
  have three : 3 ≤ k := by
    by_contra! small
    have image : r e₀ ∈ S.image r := mem_image_of_mem _ he₀
    obtain ⟨X, _, G, gs, gt, links, _⟩ := excess r pr exactK (r e₀) image
    have drop := drop_class r bound (r e₀) image
    apply links_not_independent X G gt links
    intro e he f hf adj
    exact pr e (mem_sdiff.mp (gs he)).1 f (mem_sdiff.mp (gs hf)).1 adj
      (card_le_one.mp (show ((S \ S.filter fun e => r e = r e₀).image r).card ≤ 1 by omega)
        _ (mem_image_of_mem r (gs he)) _ (mem_image_of_mem r (gs hf)))
  have large (s : E → ℕ) (ps : Proper S s) (eq : (S.image s).card = k)
      (i : ℕ) (hi : i ∈ S.image s) (hk : k = 3) :
      3 ≤ (S.filter fun e => s e = i).card :=
    three_class_large _ (filter_subset _ _) (fun e he => (size e he).trans hk)
      s ps ((drop_class s eq.le i hi).trans_eq hk) (matching s ps eq i hi)
  have core (s : E → ℕ) (ps : Proper S s) (eq : (S.image s).card = k)
      (i : ℕ) (hi : i ∈ S.image s) :
      let T := S.filter fun e => s e = i
      ∃ X ⊆ T, ∃ G ⊆ S \ T, X.card < G.card ∧ (k = 3 → 3 ≤ X.card) ∧
      let clash := fun (d : E → ℕ) f => ∃ u ∈ X, ∃ v ∈ X, Adj ends u f ∧ Adj ends v f ∧
        d u ∈ L f ∧ d v ∈ L f ∧ d u ≠ d v
      (∀ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) → ∃ f ∈ G, clash d f) ∧
      ∀ f ∈ G, ∃ d : E → ℕ, (∀ e ∈ X, d e ∈ L e) ∧ ∀ g ∈ G, clash d g ↔ g = f := by
    intro T
    obtain ⟨X, xt, G, gs, gt, _, bx, unique⟩ := excess s ps eq i hi
    refine ⟨X, xt, G, gs, gt, ?_, bx, unique⟩
    intro hk
    have inc : X ∪ G ⊆ S :=
      union_subset (xt.trans (filter_subset _ _)) (gs.trans sdiff_subset)
    have below : (X ∪ G) \ X ⊆ S \ T := by
      intro e he
      obtain ⟨hm, no⟩ := mem_sdiff.mp he
      exact gs ((mem_union.mp hm).resolve_left no)
    refine three_class_large X (subset_union_left (s₁ := X) (s₂ := G))
      (fun e he => (size e (inc he)).trans hk)
      s (fun e he f hf => ps e (inc he) f (inc hf))
      ((card_le_card (image_mono s below)).trans_lt ((drop_class s eq.le i hi).trans_eq hk)) ?_
    intro d hd
    obtain ⟨f, hf, clash⟩ := bx d hd
    have no : f ∉ X := fun h => (mem_sdiff.mp (gs hf)).2 (xt h)
    exact ⟨f, mem_sdiff.mpr ⟨mem_union_right X hf, no⟩, clash⟩
  have miss (i : ℕ) (hi : i ∈ S.image r) (a : ℕ) (_ha : a ∈ S.biUnion L) :
      ∃ e ∈ S, r e = i ∧ a ∉ L e := by
    by_contra no
    have full (e : E) (he : e ∈ S.filter (fun e => r e = i)) : a ∈ L e := by
      obtain ⟨es, ei⟩ := mem_filter.mp he
      by_contra ha
      exact no ⟨e, es, ei, ha⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, diff⟩ :=
      matching r pr exactK i hi (fun _ => a) full
    exact diff rfl
  let q := (S.biUnion L).card
  have count : k * q ≤ S.card * (q - k) := by
    simpa only [exactK] using count_omissions r size miss
  have more : k < q := by
    have ge : k ≤ q := by
      rw [← size e₀ he₀]
      exact card_le_card (show L e₀ ⊆ S.biUnion L from fun i hi => mem_biUnion.mpr ⟨e₀, he₀, hi⟩)
    by_contra! le
    have prod := Nat.mul_pos pos (pos.trans_le ge)
    rw [Nat.sub_eq_zero_of_le le, Nat.mul_zero] at count
    exact (not_le_of_gt prod) count
  have pot : q < S.card := by
    have np : (S.biUnion L).Nonempty := card_pos.mp (pos.trans more)
    exact (hall _ np (Subset.refl _)).trans_le (card_filter_le _ _)
  have twice : 2 * k < S.card := by
    by_contra! boundS
    have step : k * q ≤ k * (2 * (q - k)) := by
      calc
        k * q ≤ S.card * (q - k) := count
        _ ≤ 2 * k * (q - k) := Nat.mul_le_mul_right _ boundS
        _ = k * (2 * (q - k)) := by ring
    exact (not_lt_of_ge step) (Nat.mul_lt_mul_of_pos_left (by omega) pos)
  have nine : 9 ≤ S.card := by
    by_cases hk : k = 3
    · calc
        9 = ∑ _i ∈ S.image r, 3 := by simp [exactK, hk]
        _ ≤ ∑ i ∈ S.image r, (S.filter fun e => r e = i).card :=
          sum_le_sum (fun i hi => large r pr exactK i hi hk)
        _ = S.card := (card_eq_sum_card_image r S).symm
    · omega
  obtain ⟨one, many⟩ := casesAbove (nine.trans (card_le_univ S))
  have rotate := exchange_cut size bad lower
  have freq (a b : ℕ) (lt : a < b) :
      (S.filter fun e => b ∈ L e).card ≤ (S.filter fun e => a ∈ L e).card := by
    by_contra! imb
    obtain ⟨_, _, _, _, _, _, y, hy, _⟩ :=
      rotate (Equiv.swap a b) S (Subset.refl _) (swap_discount S L a b lt imb)
    exact (mem_sdiff.mp hy).2 (mem_sdiff.mp hy).1
  have norm : S.biUnion L = range q := normalize_palette freq
  have boundary (a b : ℕ) (lt : a < b) (U : Finset E) (sub : U ⊆ S)
      (has : ∀ e ∈ U, b ∈ L e)
      (closed : ∀ e ∈ U, ∀ f ∈ S, Adj ends e f → b ∈ L f → f ∈ U)
      (missing : ∃ e ∈ U, a ∉ L e) :
      ∃ x ∈ U, a ∉ L x ∧ ∃ z ∈ U, a ∈ L z ∧ Adj ends x z ∧
        ∃ y ∈ S \ U, a ∈ L y ∧ b ∉ L y ∧ ¬ Adj ends x y := by
    obtain ⟨e, he, na⟩ := missing
    have imb : (U.filter fun e => a ∈ L e).card < (U.filter fun e => b ∈ L e).card := by
      rw [filter_true_of_mem has]
      exact card_lt_card ⟨filter_subset _ _, fun h => na (mem_filter.mp (h he)).2⟩
    exact component_boundary a b U sub has closed
      (rotate (Equiv.swap a b) U sub (swap_discount U L a b lt imb))
  rw [norm] at hall
  apply bad
  by_cases h : q = k + 1
  · have number : k * (k + 1) ≤ S.card := by simpa [h] using count
    exact one V E ends loop S k q L three twice nine ⟨r, pr, exactK⟩ optimal size norm h number
      connected hall block core boundary rotate
  · exact many V E ends loop S k q L three twice nine ⟨r, pr, exactK⟩ optimal size norm (by omega) count
      connected hall block core boundary rotate

theorem main : H1 → H2 → OMA.R_wpc_list_edge_colouring_conjecture_R3.H2 := by
  classical
  intro one many V E _ ends loop S L size _ _ _
  obtain ⟨r, pr, lt⟩ := exists_optimal_coloring ends
  have sub : S.image r ⊆ range (chromaticIndex ends) := by
    intro i hi
    obtain ⟨e, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (lt e)
  exact reduce_on V E ends loop (fun _ => ⟨one, many⟩) S L _ size r
    ((card_le_card sub).trans (card_range _).le) (fun e _ f _ => pr e f)

/-- Combining the two open cases with the proved peeling lemma and
the parent reduction recovers the exact original statement. -/
theorem resolves_root : H1 → H2 → type_of% @OMA.S_wpc_list_edge_colouring_conjecture.main := by
  intro h₁ h₂
  exact OMA.R_wpc_list_edge_colouring_conjecture_R3.main peel (main h₁ h₂)

/-- Unconditional small-order consequence, including parallel edges. -/
theorem at_most_eight (V E : Type) [Fintype E] (ends : E → Sym2 V)
    (loop : ∀ e, ¬ (ends e).IsDiag) (small : Fintype.card E ≤ 8)
    (L : E → Finset ℕ) (size : ∀ e, (L e).card = chromaticIndex ends) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  classical
  obtain ⟨r, pr, lt⟩ := exists_optimal_coloring ends
  have sub : univ.image r ⊆ range (chromaticIndex ends) := by
    intro i hi
    obtain ⟨e, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (lt e)
  obtain ⟨c, hc, pc⟩ := reduce_on V E ends loop
    (fun h => (show False by omega).elim) univ L _ (fun e _ => size e) r
    ((card_le_card sub).trans (card_range _).le) (fun e _ f _ => pr e f)
  exact ⟨c, fun x y => pc x (mem_univ x) y (mem_univ y), fun e => hc e (mem_univ e)⟩

end OMA.R_wpc_list_edge_colouring_conjecture_R3_H2_R1
